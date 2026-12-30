"""Clean replay for Windows x64 and Linux x86-64."""
from contextlib import contextmanager
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as C, ctypes.wintypes as W, hashlib, json, os, re, subprocess, sys, time
GIB=1024**3
ALLOWED={'propext','Classical.choice','Quot.sound'}

def atomic_json(p,v):
    t=p.with_suffix(p.suffix+'.tmp'); t.write_bytes(json.dumps(v,indent=2).encode('utf-8'))
    for attempt in range(51):
        try:
            os.replace(t, p)
            return
        except PermissionError:
            if attempt == 50:
                raise
            time.sleep(0.1)
# Windows Job Object: enforce aggregate job commit limit, terminate entire job on close.
class BasicLimit(C.Structure):
    _fields_=[('PerProcessUserTimeLimit',C.c_longlong),('PerJobUserTimeLimit',C.c_longlong),('LimitFlags',W.DWORD),('MinimumWorkingSetSize',C.c_size_t),('MaximumWorkingSetSize',C.c_size_t),('ActiveProcessLimit',W.DWORD),('Affinity',C.c_size_t),('PriorityClass',W.DWORD),('SchedulingClass',W.DWORD)]
class IOCounters(C.Structure):
    _fields_=[(x,C.c_ulonglong) for x in ('ReadOperationCount','WriteOperationCount','OtherOperationCount','ReadTransferCount','WriteTransferCount','OtherTransferCount')]
class ExtendedLimit(C.Structure):
    _fields_=[('BasicLimitInformation',BasicLimit),('IoInfo',IOCounters),('ProcessMemoryLimit',C.c_size_t),('JobMemoryLimit',C.c_size_t),('PeakProcessMemoryUsed',C.c_size_t),('PeakJobMemoryUsed',C.c_size_t)]
class MemoryStatus(C.Structure):
    _fields_=[('dwLength',W.DWORD),('dwMemoryLoad',W.DWORD)]+[(x,C.c_ulonglong) for x in ('ullTotalPhys','ullAvailPhys','ullTotalPageFile','ullAvailPageFile','ullTotalVirtual','ullAvailVirtual','ullAvailExtendedVirtual')]
class WindowsJob:
    def __init__(self,limit):
        k=self.k=C.WinDLL('kernel32',use_last_error=True)
        k.CreateJobObjectW.argtypes=[C.c_void_p,W.LPCWSTR]; k.CreateJobObjectW.restype=W.HANDLE
        k.SetInformationJobObject.argtypes=[W.HANDLE,C.c_int,C.c_void_p,W.DWORD]; k.SetInformationJobObject.restype=W.BOOL
        k.QueryInformationJobObject.argtypes=[W.HANDLE,C.c_int,C.c_void_p,W.DWORD,C.c_void_p]; k.QueryInformationJobObject.restype=W.BOOL
        k.AssignProcessToJobObject.argtypes=[W.HANDLE,W.HANDLE]; k.AssignProcessToJobObject.restype=W.BOOL
        k.TerminateJobObject.argtypes=[W.HANDLE,W.UINT]; k.TerminateJobObject.restype=W.BOOL
        k.CloseHandle.argtypes=[W.HANDLE]; k.CloseHandle.restype=W.BOOL
        self.h=k.CreateJobObjectW(None,None)
        if not self.h: raise C.WinError(C.get_last_error())
        lim=ExtendedLimit(); lim.BasicLimitInformation.LimitFlags=0x2000|0x200 # KILL_ON_JOB_CLOSE | JOB_MEMORY
        lim.JobMemoryLimit=int(limit)
        try:
            if not k.SetInformationJobObject(self.h,9,C.byref(lim),C.sizeof(lim)): raise C.WinError(C.get_last_error())
        except BaseException: self.close(); raise
    def assign(self,p):
        if not self.k.AssignProcessToJobObject(self.h,int(p._handle)): raise C.WinError(C.get_last_error())
    def peak(self):
        info=ExtendedLimit()
        if not self.k.QueryInformationJobObject(self.h,9,C.byref(info),C.sizeof(info),None): raise C.WinError(C.get_last_error())
        return int(info.PeakJobMemoryUsed)
    def close(self):
        if self.h:
            self.k.CloseHandle(self.h); self.h=None
    def kill(self):
        if self.h: self.k.TerminateJobObject(self.h,1)

def windows_status():
    m=MemoryStatus(); m.dwLength=C.sizeof(m)
    k=C.WinDLL('kernel32',use_last_error=True); k.GlobalMemoryStatusEx.argtypes=[C.POINTER(MemoryStatus)]; k.GlobalMemoryStatusEx.restype=W.BOOL
    if not k.GlobalMemoryStatusEx(C.byref(m)): raise C.WinError(C.get_last_error())
    return m.ullAvailPhys,m.ullAvailPageFile

if sys.platform == 'win32':
    Job, mem_status = WindowsJob, windows_status
elif sys.platform == 'linux':
    import fcntl, signal, resource
    def mem_status():
        free = int(re.search(r'MemAvailable:\s+(\d+)', Path('/proc/meminfo').read_text())[1])*1024
        return free, free

    class Job:
        def __init__(self, limit):
            self.limit, self.maximum = limit, 0
        def setup(self):
            resource.setrlimit(resource.RLIMIT_AS, (self.limit,self.limit))
        def assign(self, proc):
            self.proc = proc
        def peak(self):
            try:
                status = Path(f'/proc/{self.proc.pid}/status').read_text()
                match = re.search(r'VmHWM:\s+(\d+)', status)
                if match:
                    self.maximum = max(self.maximum, int(match[1])*1024)
            except (FileNotFoundError, ProcessLookupError):
                pass
            return self.maximum
        def kill(self):
            try:
                os.killpg(self.proc.pid,signal.SIGKILL)
            except ProcessLookupError:
                pass
        def close(self):
            if hasattr(self, 'proc') and self.proc.poll() is None:
                self.kill()
                self.proc.wait()
else:
    raise SystemExit('Requires Windows or Linux')

def audit_text(s):
    if re.search(r'\bsorryAx\b|declaration uses [\x60\'\"]?sorry\b',s,re.I): raise ValueError('Unacceptable sorry dependency or declaration')
    results={}
    for m in re.finditer(r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s,re.S):
        ax=set(x.strip() for x in (m.group(3) or '').split(',') if x.strip()); bad=ax-ALLOWED
        if bad: raise ValueError(f'Unexpected axioms in {m.group(1)}: {bad}')
        if m[1] in results: raise ValueError("Duplicate axiom report")
        results[m.group(1)]=sorted(ax)
    return results

def invoke(work, name, command, seconds, records):
    if sys.platform == 'linux':
        # Lean's large default thread stacks can exhaust RLIMIT_AS before
        # resident usage reaches even a fraction of the guard.
        command = [command[0], '--tstack=65536', *command[1:]]
    lowest = min(mem_status())
    if lowest < 3 * GIB:
        raise RuntimeError(f"Insufficient physical memory or commit for {name}")
    stdout = work / f"{name}.stdout"
    stderr = work / f"{name}.stderr"
    job = Job(5 * GIB)
    start = time.monotonic()
    reason = None
    try:
        with stdout.open("xb") as out, stderr.open("xb") as err:
            proc = subprocess.Popen(command, cwd=ROOT, stdout=out, stderr=err,
                                    **({} if os.name=="nt" else dict(start_new_session=True,preexec_fn=job.setup)),
                                    env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
            try:
                job.assign(proc)
            except OSError:
                proc.kill()
                proc.wait()
                raise
            while proc.poll() is None:
                lowest = min(lowest, *mem_status())
                if lowest < 3 * GIB or job.peak() >= 0.97 * 5 * GIB:
                    reason = "memory"
                elif time.monotonic() - start >= seconds:
                    reason = "wall time"
                if reason:
                    job.kill()
                    proc.wait()
                    break
                time.sleep(0.2)
        records[name] = {"exit_code": proc.returncode, "stop_reason": reason,
                         "elapsed_seconds": round(time.monotonic() - start, 2),
                         ("peak_job_commit_gib" if os.name=="nt" else "sampled_peak_rss_gib"): round(job.peak() / GIB, 3),
                         "minimum_available_gib": round(lowest / GIB, 3)}
        atomic_json(work / "guards.json", records)
    finally:
        job.close()
    if proc.returncode or reason:
        raise RuntimeError(f"Replay {name} failed. See {stdout} and {stderr}")
    print(name, records[name], flush=True)
    return stdout



ROOT=Path(__file__).resolve().parent
@contextmanager
def exclusive_verification():
    if os.name=="nt": import msvcrt

    cache = ROOT / ".lake"
    cache.mkdir(exist_ok=True)
    with (cache / "verification.lock").open("a+b") as lock:
        lock.seek(0)
        try:
            if os.name=="nt": msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
            else: fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except OSError as error:
            raise SystemExit("Another unified verification job is running") from error
        try:
            yield
        finally:
            lock.seek(0)
            if os.name=="nt": msvcrt.locking(lock.fileno(), msvcrt.LK_UNLCK, 1)



def main():
    out=Path(sys.argv[1]).resolve()
    out.mkdir(parents=True,exist_ok=False)
    lean=Path(subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip())/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    if (ROOT/'lean-toolchain').read_text().strip()!='leanprover/lean4:v4.37.0-rc1':
        raise RuntimeError('Toolchain pin mismatch')
    if '4.37.0-rc1' not in version or '0b77e12952ad39077d80d8bd6b66d601f225c321' not in version:
        raise RuntimeError('Unexpected Lean compiler: ' + version)
    reference=json.loads((ROOT/'reference.json').read_bytes())
    if reference['sources']!={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in ROOT.glob('*.lean')}:
        raise RuntimeError('Source inventory or digest mismatch')
    if list(ROOT.glob('*.olean*')): raise RuntimeError('Unexpected local objects')
    records, audit, hashes = {},{},{}
    with TemporaryDirectory(dir=ROOT/'.lake') as tmp:
        os.environ['LEAN_PATH']=tmp
        for name in ('Support','Threshold','LiveResidual','Affine','Trace','Average','Budget','Hole','Allowance','Forest','Prices','Elim','Sites','Sensitivity','LocalCost','ReadTwice','Mask','Chain','Pack','Slots','System','Separate','Inverse','First','Multiplicity','Pins','Fiber','Substitute','Switch','Alternatives','Greedy','Prune','Proxy','Uniform','Rounds','LocalLaw','Edits','Bridge','Bank','Gap','Build','Hash','Collision','Omit','Lookup','Union','Sampler','Groups','Rules','Packing','Extract','Errors','Loose','Fees','Two','Limit','Single','Witness','Copies','Savings','StrongTwo','Stability','Neighborhood','PackingSwitch','BadCenters','BlindCount','Exterior','GlobalBlind','Resampling','Specialize','Assembly','TreeBound','Fold','Segment','Incidences','Recipe','Numbering','Registry','Expressions','NoHidden','Residual','Stage','Projection','Target','Endpoint','Routing','Tokens','Consumers','Classify','FinalTests','Entry','FirstStage','AreaBudget','Run','FromChain','Cascade','Ledger','Refund','Sweep','SweepCost','SweepBound','SweepRefund','Promotion','PromotionCost','Growth','Conflicts','GrowthBound','Combine','Conditional','Absent','Weights','LocalMatch','Income','ByWire','Disposition','Settlement','Rows','InitialSplit','Classified','VisibleRows','Overhead','Pricing','Tickets','PricedBound','Layout','SiteCost','CountSite','NamePool','LayoutBound','Extend','Search','Stopping','TestVolume','UniformBudget','Reduction','Tariff','PairOff','Keep','Representatives','Screen','Allocation','Pending','Filling','Promote','BlockEvent','Joint','SupplyFormula','Span','Sponsor','Reuse','Expansion','Influence','Reading','MaskError','Construction','Finite','Scaling','Absorb','Choices','Scaled','Surplus','Main','Envelope','Structural'):
            path=ROOT/(name+'.lean')
            for dep in re.findall(r'^import (.*)$',path.read_text(encoding='utf8'),re.M):
                if dep!='Init' and dep+'.lean' not in hashes:
                    raise RuntimeError('Unexpected or out of order import '+dep)
            hashes[path.name]=hashlib.sha256(path.read_bytes()).hexdigest()
            try:
                log=invoke(out,name,[str(lean),'--threads=1','-o',str(Path(tmp)/(name+'.olean')),str(path)],1800,records)
            finally:
                for ext in ('.stdout','.stderr'):
                    f=out/(name+ext)
                    if f.exists(): print(f.read_text(encoding='utf8'))
            report=audit_text(log.read_text(encoding='utf8'))
            src=path.read_text(encoding='utf8')
            requested=re.findall(r'^#print axioms (\S+)',src,re.M)
            # These modules use named namespaces and column-zero theorem declarations.
            stack, names = [], []
            for kind, ident in re.findall(r'^(namespace|end|theorem) (\S+)',src,re.M):
                if kind == 'namespace':
                    stack.append(ident)
                elif kind == 'end':
                    if not stack or stack.pop() != ident:
                        raise RuntimeError('Unexpected namespace boundary in '+name)
                else:
                    names.append('.'.join(stack+[ident]))
            if stack or not names or len(names)!=len(set(names)) or not set(names) <= set(report):
                raise RuntimeError('Theorem inventory mismatch in '+name)
            if sorted(report)!=sorted(requested) or audit.keys() & report.keys():
                raise RuntimeError('Missing, extra or duplicate reports in '+name)
            if re.search(r'\b(sorry|admit|axiom|native_decide)\b',src):
                raise RuntimeError('Unexpected proof shortcut in '+name)
            if (out/(name+'.stderr')).stat().st_size or 'warning:' in log.read_text(encoding='utf8'):
                raise RuntimeError('Lean warnings or stderr in '+name)
            audit.update(report)
    if hashes!={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in ROOT.glob('*.lean')}:
        raise RuntimeError('Lean source changed or was omitted')
    if (out/'audit.json').exists():
        raise RuntimeError('Unexpected preexisting audit')
    if audit!=reference['axioms']: raise RuntimeError('Axiom inventory mismatch')
    atomic_json(out/'compiler.json',dict(version=version,python=sys.version))
    data=dict(axioms=audit,sources=hashes)
    atomic_json(out/'audit.json',data)
    if (out/'audit.json').read_bytes()!=(ROOT/'reference.json').read_bytes():
        raise RuntimeError('Reference byte comparison failed')
    print('Audited',len(audit),'declarations across',len(hashes),'modules.')
if __name__=='__main__':
    if len(sys.argv)!=2: raise SystemExit('Usage: python -X utf8 replay.py NEW_DIRECTORY')
    with exclusive_verification(): main()


