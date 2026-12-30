"""Independent inventory, import closure and finite arithmetic checks. Python 3.10+."""
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checksums():
    rows = (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    names = set()
    for row in rows:
        checksum, name = row.split("  ", 1)
        require(re.fullmatch(r"[A-Za-z0-9_./-]+", name) and
                not name.startswith("/") and ".." not in name.split("/"), name)
        require(name not in names and digest(ROOT/name) == checksum, name)
        names.add(name)
    core = {"reference.json", "lean-toolchain", "check.py", "replay.py", "Sparse.pdf",
            "Appendix.tex", "Sparse.tex", "Reduction.tex", "ReadTwice.tex"}
    require(core <= names and all(p.name in names for p in ROOT.glob("*.lean")), "Manifest")
    print(len(names), "file checksums matched")

def inventory():
    expected = json.loads((ROOT / "reference.json").read_bytes())
    sources = {p.stem: p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts}
    require({p.name: digest(p) for p in sources.values()} == expected["sources"], "Source digest")
    pending, seen, declarations = ["Structural"], set(), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        s = sources[name].read_text(encoding="utf8")
        pending.extend(i for i in re.findall(r"^import (\w+)$", s, re.M) if i != "Init")
        # Check the declaration convention of these sources independently of replay.py.
        names = re.findall(r"^theorem\s+(\S+)", s, re.M)
        require(len(names) == len(re.findall(r"^\s*(?:\S+ )*(?:lemma|theorem|example)\s+", s, re.M)), name)
        reports = re.findall(r"^#print axioms (\S+)$", s, re.M)
        for ident in names:
            matches = [x for x in reports if x.endswith("." + ident)]
            require(len(matches) == 1, (name, ident, matches))
            require(matches[0] not in declarations, matches)
            declarations.add(matches[0])
            reports.remove(matches[0])
        require(reports == (["Sparse.Affine.add"] if name == "Affine" else []), reports)
    require(seen == sources.keys(), "Extra module")
    require(declarations | {"Sparse.Affine.add"} == expected["axioms"].keys(), "Coverage")
    for ident, deps in expected["axioms"].items():
        require(set(deps) <= {"Classical.choice", "propext", "Quot.sound"}, ident)
    print(len(seen), "modules,", len(declarations), "explicit theorems and one definition")

def arithmetic():
    require(101*16 + 52*3 + 66*6 == 2168 and 2*2168 == 4336, "rounding")
    bits = range(2)
    for a,b,z in itertools.product(bits, repeat=3):
        x = (a,b)[z]
        require(a == b or x ^ a == z, "unary inversion")
    count = 0
    for r in range(2,9):
        for u in range(r+1):
            for s,d,q,j,p in itertools.product(bits, repeat=5):
                if d+q+j != 1-s or p+q > 1:
                    continue
                for c in range(u-p+1):
                    a = u-p-c
                    charge = 40*a+6*d+27*c-12*j
                    cap = 80*(r-1)
                    require(60*(r-u)+26*s+charge+24*j <= cap+66, "exception")
                    if (p+q == 1 and c+j == 0) or (p+q == 0 and c+j >= 2):
                        require(charge+24*j <= cap, "available")
                        require(60*(r-u)+26*s+charge <= cap+6*p+40*q, "unavailable")
                        count += 1
    print(count, "eligible terminal cases checked")
    for D in range(1,21):
        for n in range(1,101):
            for g in (3*n,3*n+1,28*n):
                require(200*D*g-5*(83*D-1)*n-((185*D+1)*g+2*n-370*D*n)
                        == (15*D-1)*(g-3*n), "large-size slack")

def logs(result):
    """Reconcile each source request with the actual output, without the runner parser."""
    expected = json.loads((ROOT/"reference.json").read_bytes())["axioms"]
    observed = {}
    for source in ROOT.glob("*.lean"):
        name = source.stem
        require(not (result/(name+".stderr")).read_bytes(), name+" stderr")
        out = (result/(name+".stdout")).read_text(encoding="utf8")
        require(not re.search(r"warning:|error:|sorryAx",out), name+" diagnostics")
        rows = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",out,re.M)
        requested = re.findall(r"^#print axioms (\S+)$",source.read_text(encoding="utf8"),re.M)
        require(sorted(n for n,_ in rows)==sorted(requested),name+" reports")
        for n,deps in rows:
            require(n not in observed,n)
            observed[n] = sorted(x.strip() for x in deps.split(",") if x.strip())
    require(observed == expected, "Raw report mismatch")

if __name__ == "__main__":
    checksums()
    inventory()
    arithmetic()
    for arg in sys.argv[1:]:
        result = Path(arg)
        require((result/"audit.json").read_bytes() == (ROOT/"reference.json").read_bytes(), "Audit")
        guards = json.loads((result/"guards.json").read_bytes())
        require(set(guards) == {p.stem for p in ROOT.glob("*.lean")}, "Guards")
        require(all(g["exit_code"] == 0 and g["stop_reason"] is None for g in guards.values()), "Stop")
        logs(result)
        print("Verified", result, digest(result/"audit.json"))
