# Formal correspondence and trust boundary

Start with Structural.lean, Main.lean and Envelope.lean. Earlier conditional results are intermediate steps or separate routes. The application and structural statements have no frame, price, sampling or coverage premises.

## Reader map for Sparse.pdf

| Result | Status |
| --- | --- |
| Theorem 1 | Sparse.Surplus.leading and allSizes |
| Corollary 1 | Sparse.Surplus.jointBound, nearReads and family, as detailed below |
| Theorem 2 | General limiting reduction, mathematical exposition |
| Lemma 1 | Sparse.Split.residual for finite weighted laws after clearing denominators |
| Theorem 3 | Limiting characterization, mathematical exposition with finite ingredients in Threshold and Sampler |
| Theorem 4 | Sparse.Lower.leadingTwo and Sparse.Stability.stability |

### Corollary 1 in Structural.lean

In the namespace Sparse.Surplus, Joint takes N, normalized area G, raw excess Q, credit B, witness load W and precision D. It means max(83DN+37DQ, 40D(2N+Q+B)) ≤ 40DG+N and W ≤ 3B. Ceiling is the one-sided condition 40DG ≤ 83DN+N. ReadBounds means DQ ≤ N, 40DB ≤ 3DN+N and 40DW ≤ 9DN+N.

Theorem combineBounds uses the credit estimate at T = 40D(C+2) under G ≤ CN. Theorem jointBound first fixes C and D and then finds a cutoff valid for every normalized chain of the allowed size. Theorem readArithmetic uses Joint and Ceiling at 6D to obtain ReadBounds at D. Theorem nearReads proves the required size cap with C = 3 from the ceiling itself.

Theorem family takes the chain, ordering and witness length as functions of n. Validity need hold only eventually. Each implication has its own premise. For the maximum an eventual linear ceiling suffices. For the sharper read bounds assume Ceiling eventually at every positive precision. Each conclusion holds eventually for each positive precision, with a cutoff allowed to depend on it. Theorem normalizeFamily independently selects chains for a family of raw circuits with equality of the entire evaluated functions and no size increase. Substitution preserves Gap. Neither the choice nor the read counts depend on D.

## Source map

All modules import only local sources and the pinned Lean standard library. The declarations below name the strongest endpoints, not every helper. The complete module and axiom inventories are the sources and axioms fields in reference.json.

| File or files | Checked content |
| --- | --- |
| Support.lean | Circuit is a reusable-wire DAG built by adjoining a new wire per gate. Sparse.cube and Sparse.lower derive the projected subcube and N ≤ G+1+M from a successful word and explicit covering list. No hypothesis on witness reuse. |
| Mask.lean, Chain.lean, Pack.lean | Sparse.Pack.boundedForest compiles all binary masks and the output into an equivalent forest. Each formula has fewer than 2K binary nodes. The total is at most G. At most G/K single-use cuts remain. Free phases are excluded from area. |
| Slots.lean, System.lean | Sparse.Pack.firstForest proves both slot inequalities with M and 2M+1 losses. Q and S refer to the produced chain. No identification of Q with that of a separately simplified circuit is asserted. graph proves equivalence and unique trace at fixed input and witness. treeWeights and rootWeights give the two incidence counts. |
| Separate.lean, Inverse.lean, First.lean | Sparse.Cut.accounting partitions occurrences between private keys and external uses in tests and predictions. exactOn proves recovery for rigid samples. extend lifts solutions after simultaneous elimination of once-read raw inputs with all cut values and witness bits unchanged. |
| Multiplicity.lean | Sparse.Cut.exceptions bounds the number of nonunique first-stage demands by M at each successful assignment. The catalog covers raw words. The proof uses no restriction on how many successful witnesses they have. |
| Pins.lean | firstLoss gives a retained system passing at the sample and at most M(2K+1) pinned occurrences. protectedLift restores original acceptance at the fixed witness and preserves all retained predictions. |
| Fiber.lean, Substitute.lean | start constructs a catalog of raw and wire assignments at fixed witness. step and losses reuse that catalog when eliminated labels are free and distinct. substitute and overridePinned handle one acyclic substitution or a pinned constant. soleUse counts unchanged external occurrences and removal of one auxiliary comparison. |
| Switch.lean, Alternatives.lean, Greedy.lean | many and preserves combine changes that meet disjoint sets of tests. pattern produces a common local pattern admitting a change at either hole setting, even with a shared remote piece. extract and transfer give the finite packing argument under explicit incidence, realizability and probability hypotheses. |
| Prune.lean | pruned removes demands meeting earlier private pins. With P prior pins on selected labels, at most (P+M)d additional occurrences are fixed for demands of width d. unchangedTrees checks the same syntax on the unaffected demands. |
| Proxy.lean, Uniform.lean, Rounds.lean | fairUniform constructs a fair cube. independent preserves its joint law in batches with fresh offsets. bounded limits pullbacks of d sites to d(K+1)^r sites after r rounds. promote and pairedError bound the cost of inaccurate names and the mass of conflicting predictions with one unknown. These are conditional on the input locality and comparison hypotheses. |
| LocalLaw.lean, Edits.lean, Bridge.lean | fromLocal derives the finite read-twice inequality for a family with the indicated local representation and edit incidence. It needs the independent blindness cap and valid sample forests. For a Boolean residual list the construction below supplies these ingredients, with extraction handled by the later modules below. |
| Bank.lean, Gap.lean | exactCatalog characterizes unsigned inner complexity at most s, with both constants and all binary masks. gapLower proves N ≤ G+1+h+(4+2h)s for h bits per name and s=U−1. gapForest derives the packed first forest, slot inequalities and first loss control from the gap promise. The truth-table ordering is any supplied bijection. |
| Build.lean, Hash.lean | compile translates a proof of shared signal availability into an unsigned circuit. hashSize proves the inner budget for every concrete choice of retained coordinates, hash columns and lookup table. linear verifies the grouped parity identity. |
| Collision.lean, Omit.lean | Fair matrix flips control collisions for a retained differing coordinate. A cyclic shift omits any fixed coordinate for at most q of n shifts. collide bounds all pair collisions after averaging. |
| Lookup.lean, Union.lean, Sampler.lean | restricted proves matching local expectations for an injective hash on the requested sites. unionBound counts colliding pairs. yesLaw proves acceptance for all draws and bounds every local Boolean event, with denominators cleared and positive equal masses. No asymptotic convergence or rare-success sampler is inferred by Lean. |
| Groups.lean, Rules.lean, Packing.lean | Grow disjoint parameter components and bound their deficiency. Each fixed configuration matches fresh targets with exact probability 2 to the minus group size. packing accounts for arbitrary input-dependent configurations and local event error. |
| Extract.lean, Errors.lean, Loose.lean, Fees.lean | Extract one fresh bounded rule per once-read input. Bound errors by the protected pins. Absence from every test gives at most M unpinned root choices in log scale. Charge all parameters, saving one per reused witness source. |
| Two.lean, Limit.lean | gapTwo proves the finite inequality in Appendix A. leadingTwo proves the full asymptotic statement there for every positive integer D. indexing proves existence of the required truth-table orderings. |
| Threshold.lean | Sparse.threshold double counts sound tests for dependence on address coordinates in a finite bank. No asymptotic law construction. |
| Elim.lean | Active formulas have one independent private occurrence at each private leaf. Sparse.Elim.conserve counts all external uses under any nonnegative weights. restore, complete and recover prove the inverse and exactness under uniqueness. |
| Affine.lean, Trace.lean | Affine rows preserve ternary addition. A translate argument bounds dimension. Sparse.Affine.sound builds a residual for each ordinary formula and sample. counterexample checks the failed lock in the conjunction of live flags. |
| LiveResidual.lean, Average.lean, Budget.lean | The local recurrence was changed to OR of live flags on passing products. correspondence computes its lock counts from independent evaluations. expected bounds cost plus sensitivity by leaf count after clearing denominators. The old join inequalities remain for comparison only. |
| Hole.lean, Allowance.lean | pieceSound and keepPiece certify hole-adaptive formulas. adaptive proves the net and half-unit budgets. |
| Sites.lean, Sensitivity.lean, LocalCost.lean | Labels receive independent fair inputs when distinct. Toggle tests implement actual sensitivity for at least one of two hole settings. localCost compares the corresponding blindness and guard sums. |
| Forest.lean | cluster proves simultaneous detachment for arbitrary junctions. forestDimension bounds ordinary dimension from a catalog of solutions under pins, with no independence assumption. |
| ReadTwice.lean | readTwice combines the affine dimension and local sums for a weighted family of concrete simplified forests. Requires support, local comparison and the blindness cap explicitly. See the subsequent derivation from residual tests below. |
| Prices.lean | Universal pin, transfer and singleton inequalities. Sparse.Prices.total proves the 83/40 accounting conditional on five displayed finite hypotheses. It does not extract these hypotheses from a circuit. |

## Theorem 4 in Appendix A, first assertion

Sparse.Lower.leadingTwo quantifies over threshold functions L and s, where s+1 is the first NO size. Near means that for every natural C, eventually C times the truncated YES deficit is at most n. SparseCut means that for each C, eventually some integer h satisfies n+s+2 ≤ 2^h and C(s+1)h ≤ 2^n. Taking the least h gives exactly the paper sparsity condition up to constant factors. Eventually means all n beyond some finite index. The theorem concludes (2D−1)2^n ≤ DG for each fixed positive integer D, uniformly over truth-table orderings, gate counts and finite witness lengths. It uses no conditional structural estimates from the surplus route. The compiler and standard library remain trusted.

## Theorem 4 in Appendix A, second assertion

Single and Witness allow a simultaneous choice of once-read witness arguments on retained predictions. The lifting proof uses projected raw words and allows these witness bits to change. Copies proves the packing inequality at price ceil(k/2) by duplicating the parameter for disjoint pairs of predictions. The same sampled assignment works on every copy. Savings.third is W ≤ 3B for total witness reads W. StrongTwo proves the finite credit inequality (9) via Sparse.Strong.gapCredit. Stability proves the second assertion of Theorem 4 via Sparse.Stability.stability. It takes an arbitrary Clean, Small chain as input. Pack.normalize (in Chain.lean) supplies such a chain for every outer circuit. Pack.pack preserves every weighted source count when initialized with literals. Thus Q and B in this result belong to the normalized chain before packing.

## Finite read-twice lemma in Sparse.pdf

Sparse.Split.residual in Residual.lean proves the finite lemma at the end of the read-twice subsection. The input is an actual list of Boolean formulas and sample data. It does not assume the affine certificates, blindness bound, incidence graph, per-piece averages or the split into pieces. The argument takes the following steps.

| Modules | What the proofs construct |
| --- | --- |
| Neighborhood, PackingSwitch, BadCenters | A neighborhood contains the center and all pieces sharing an ordinary site with it. With width k a neighborhood has size at most r=2k+1, its site list has length at most rk and at most r² neighborhoods intersect it. A center violating the alternatives condition has a pattern working for both hole settings. Disjoint neighborhoods permit simultaneous switches. Edits at incidence D and pins of ordinary bits remove at most D times the edits plus twice the pins. The cover bounds remaining switches. |
| BlindCount, Exterior, GlobalBlind | Sum by centers and transpose to coordinates. A variable seen by just one piece pays one internal pin, including the case of a single occurrence. A variable seen twice in different pieces has each blind occurrence counted at the opposite center. independentBound proves the aggregate estimate. offset cancels the visible coordinates pinned in the affine dimension argument. |
| Resampling, Specialize, Assembly, TreeBound | Resampling a superset of the surviving external coordinates preserves normalized averages. A retained blind variable was blind before specialization. readTwiceTrees derives the estimate from a forest and a local layer construction. The inputs to the junctions may depend on the sample. |
| Fold, Segment, Incidences | Constant propagation in closed expressions and paths with one incoming bit. A gate is treated as XOR or AND with negations. The simplified layer uses a sublist of the original external occurrences. Global multiplicity at most two makes this list duplicate-free after internal variables are pinned. |
| Recipe, Numbering, Registry, Expressions | Split at gates with hidden leaves on both sides. Preserve every nonhidden coordinate count, retain enough data to reconstruct sample hole values, and enumerate pieces without collisions. exactSize counts 2p-1 pieces for p positive hidden occurrences and one piece otherwise. expressions retains the full deduction for every test with hidden leaves. |
| NoHidden, Residual | Untagged tautologies can be deleted. An untagged test with no hidden leaf that remains has a falsifying pattern of proxy probability at least 2^(-k-1). Editing changes at most D times the edit count in the number of failures. The resulting finite inequality is 6v + 12T' ≤ 27L' + 24Z + 6M + 30a. Z counts tags whose right hand side has no hidden slot. |

In this interface es is the list of untagged tests and tags is a list of formulas whose output must be preserved at the sample. The latter are right hand sides, without the hidden target itself. L counts hidden leaves of both lists. The theorem takes the visible and ordinary coordinates together as Fin n, with ord marking ordinary bits. Hidden data have a separate arbitrary type. The distributional assumptions use local event comparisons on the proxy vector. The mass is positive and common to the two finite laws. Divide the Lean inequalities by that mass to recover the displayed expected errors, with e divided by mass giving the local event tolerance. The quantity loss is the integer a of the lemma.

## From marked tests to the finite bound

Stage.pass propagates a certificate through one elimination with distinct prediction keys. A certificate supplies a sample-dependent sublist of true tests and a catalog covering all feasible changes away from pins. With at most E omissions, P prior pins, catalog size at most 2^M and local size d, at most (P+M)d pins are added. Each of the omission count and prediction error count is bounded by (E+P+M)d afterwards.

Routing, Tokens and Consumers track one distinguished exposed occurrence per marked input. Stage.charged separates the two conservation identities for targets and consumers. Target, Projection and Endpoint turn a relabeling and certificate into the residual hypotheses. Classify and FinalTests separate the hidden targets automatically. Sparse.Stage.finalTests gives the finite inequality with 27 per hidden consumer, plus 12 for a hidden target alone and minus 12 for one accompanied by a hidden consumer. Its inputs still include a valid marked system, width, ordinary incidence, proxy law, edits, catalog certificates and numerical error budgets. These results can be checked independently of the proposed gate charges.

## One auxiliary elimination

Entry.seed supplies initial certificates from circuit solutions and a catalog. Entry's advance theorem gives a fixed marked output with separate counts and sample-dependent certificates. FirstStage bounds outputs per test. AreaBudget proves that the binary gate count of a reduced test never exceeds that of its parent. Sparse.Stage.twice in Run constructs the first and auxiliary eliminations from a packed chain given any legal auxiliary selection with distinct keys. It retains a width bound of 2K+1. The Run predicate contains the universal implication on sample certificates.

## Circuit evaluations and the read-twice estimate

Sparse.Stage.fromChain in FromChain.lean uses the two marked elimination steps, actual accepting evaluations and one projected catalog. It derives the sample certificates and error counts and transports incidence bounds from the tests after the first step. It still needs the choice of ordinary and visible labels, proxy closeness, edit bounds and the two scalar error budgets. Sparse.Stage.sampleRun also bounds the mistakes among both lists of predictions on each accepting evaluation.

## Repeated elimination with exact prices

Sparse.Stage.prepare constructs the first elimination and finds a stopping point for every pool of legal candidates. The finite bound is pool length strictly below b(t+1), giving fewer than b passes and at most t remaining singletons. In Sweep.lean the predicate selects every candidate of occurrence count exactly one. The test system and the saved expressions are independent of the sample. SweepCost.lean bounds the aggregate losses by (M+2Md)(1+3d)^j after j auxiliary passes. Sparse.Stage.fromSweep applies the exact read-twice estimate with the sweep, a packed chain and accepting evaluations, including a proof of the final width. Its explicit hypotheses include the proxy law, edits, projection, initial incidences, projected word catalog and numerical error budgets.

Sparse.Stage.Chunks in Tokens.lean records which auxiliary predictions came from each parent. Refund.lean proves the local transfer inequality. For any nonnegative requested and hidden weights a,h, each auxiliary prediction must have at least a(key) units of h in its expression. For the intended zero-one predicates, a marks an unavailable solution, and h marks all hidden arguments, including candidates solved later. Sparse.Stage.cumulative proves that the weighted private occurrences (6 per consumer and 40 per target) cost at most the spent charge (40 per hidden consumer and 6 per hidden target). The theorem writes the private count as initial counts less both surviving occurrences and occurrences in saved expressions. No subtraction of truncated natural numbers is required.

Cascade.lean proves the gate cases using the actual price for a target with a hidden argument. Sparse.Cascade.audit in Ledger.lean gives 83m+37Q ≤ 40G+101e+extra from a list of legal source records and a list of covered predictions. Here extra sums 52 per artificial cut and 66 per exceptional eligible gate. The finite e controls the slot, input, partition and read-twice estimates, with 30e slack in the last one. The proof derives the aggregate price inequality from the records. It still requires incidence comparisons for the prediction counts and equality or domination for the transfer totals.

## Combined finite conditional bound

Promotion and PromotionCost handle the simultaneous unary masks of a batch. Sparse.Name.closeAfter in Growth.lean starts with raw words of the original law. It yields joint proxy comparisons on d coordinates from comparisons on d(H+1)^j raw positions. Here H bounds the sites read by one mask and j counts completed batches. Each new edit belongs to the list of fresh coordinates. With R bounding the mass-weighted true prediction errors per batch and B bounding incidence on old names, the allowance starts at zero and increases by the rule A' = (1+3B)A + 3R + 3ne. The variable n in this interface counts raw sites, so it is N in the manuscript. The tolerance e is multiplied by the common law mass. Divide through by that mass before comparing with the paper.

Conflicts.lean proves the half-mass test for no unknown and for two predictions sharing a single unknown. Sparse.Name.discarded bounds the size of a list of such local events by their total mass on true inputs and the propagated edits. This lemma is separate from the final accounting. One must construct the list and prove disjointness of the charged mistakes. Sparse.Stage.fromGrowth applies the proxy estimate to the actual circuit and its sweep.

Read Conditional.lean for the precise finite statement of Sparse.Cascade.conditional. Matching in Combine.lean requires classifications, incidence bounds, the partition of the original private predictions, the count of ordinary coordinates and matches for surviving, spent and private occurrences. The condition on private occurrences equates the requested refund plus weights of surviving and spent slots to the initial weights. The hypothesis on unavailable labels is local to each saved expression. The proof derives transfer coverage from this condition, derives the slot inequalities and the bound on unused raw inputs from the actual chain, and uses the read-twice inequality with the prices. Its conclusion is 83n+37Q ≤ 40G+101err+extra, with G the binary area of the packed chain. A large err or extra can make that statement vacuous. No bound on either is implicit.

## From occurrences to local prices

Read Disposition.lean and Settlement.lean before the abstract Matching statement. For a single label, Sparse.Stage.occurrence partitions its test uses before the sweep into saved uses, one possible private use and surviving uses. It does this separately for consumers and distinguished targets. The two private counts sum to at most one. When their sum is one the label is absent from the final tests and the remaining pool. The proof works even when a later private label already occurs in an earlier saved expression.

Sparse.Stage.account constructs the seven slot counts for a hidden label. A pool member is settled unless it remains in the pool with at most one occurrence. Sparse.Stage.exceptions bounds this exceptional population by M plus the pin bound and the waiting count, given a sample certificate. For a requested label, the difference of gross charges is exactly six times its private consumer count plus forty times its private target count. That equality alone does not imply an available source of funds. One still needs the hidden occurrence in the saved expression.

Rows.lean derives local Detail records given the initial incidence and availability conditions. A silent row accommodates unused external inputs or raw labels. Income.lean sums the circuit supply including the explicit constant slots. LocalMatch.lean and ByWire.lean sum over the list of all source and gate labels without repetitions. Sparse.Stage.matching reduces Matching to local rows, charges to predictions within each row budget, individual prediction coverage, the two counting conditions and the saved-expression condition. The per-wire sums count occurrences, including repetitions of a label inside one formula.

## Pricing the packed circuit

Sparse.Cascade.pricedBound in PricedBound.lean takes no Matching, aggregate transfer, row, or extra-cost hypothesis. The chain, two lists produced by the first elimination, sweep, view and policy determine the relevant counts. InitialSplit.lean derives the split between original predictions and tests for each gate and external source. Classified.lean and VisibleRows.lean handle hidden roots, artificial cuts, witness and constant slots, selected names and raw inputs. A once-read raw coordinate repurposed for a name must be hidden as an original label. It has no remaining occurrences and receives a silent row. A name with more than two test occurrences has fan-out at least three because it also occurs in an original prediction.

The policy in Pricing.lean allows requests only on hidden roots of degree two through eight, outside the exceptional set, and with no surviving lone target. All unnamed shared roots of degree at most eight belong to the pool here. Including zero-test roots makes no change to any elimination. An absent root stays absent by occurrence conservation. Such a root costs an exceptional row. Its original predictions remain in the allocation. Rows for exceptional roots can fund prediction slots even with zero transfer requests.

Tickets.lean charges each retained prediction using its actual occurrences. A regular source funds all its occurrences at full price and at most one bonus. A reduced-price gate funds consumers at full price and any distinguished target at the lower price. Sublist membership prevents overspending. PricedBound.lean requires pointwise coverage and the bonus limit, then derives all aggregate inequalities. Overhead.lean bounds the extra by 52 times the number of cuts plus 66 times the sum of the catalog exponent, pin bound and waiting count. The theorem uses an accepting input to instantiate the sample certificate. All these statements use the binary area of the packed chain.

## Reduction to coverage

Read Reduction.lean first for the intermediate reduction. In the code, n is the input length, K is the packing parameter and W bounds the size of the final tests. H bounds the sites of one new mask, B bounds how many masks use a previously chosen site and R bounds the mass-weighted total of errors for a proposed batch. These have different units from the unweighted counts m and limit. The parameter m limits the number of promotions in a terminal batch. The parameter limit bounds the number of waiting labels in the chosen sweep. The parameters rounds and passes are strict upper bounds on the two stopping indices.

Layout.lean assigns distinct labels to coordinates. Each coordinate is unchanged or is a once-read site representing a gate of degree two through eight with a slot in an original prediction. SiteCost.lean bounds test occurrences at ordinary sites by two and at edited sites by eight. CountSite.lean identifies both the total number of chosen sites and the ordinary count. NamePool.lean constructs the pool of unnamed shared gates of degree at most eight. It requests a transfer only outside the exceptional set, without a surviving lone target and with a hidden occurrence in every associated auxiliary prediction. This verifies the formal saved-expression condition by construction. It does not show how to predict a gate when its request is zero.

Extend.lean and Search.lean choose any sequence of sufficiently large legal extensions until no further such step exists. The true new vector overwrites precisely the designated sites with sampled gate values. Each batch can use arbitrary local masks obeying the simultaneous freshness, incidence and error tests. A terminal layout can be empty if no qualifying batch exists. In particular, a bound on the largest legal batch bounds the number of proposed promotions only after those promotions are shown to form a legal batch. Stopping.lean packages this terminal layout and the stopping test system into a Frame. The existence proof is independent of the coverage hypothesis.

TestVolume.lean bounds the number and weighted length of remaining tests uniformly in the chosen sweep. UniformBudget.lean gives a sufficient scalar budget using the full limits on naming rounds and sweep passes. Sparse.Cascade.reduction no longer takes an assignment of sites, a batch sequence, a view, a policy, a sweep or a gate ledger as input. Its Coverage premise is universal over the specified terminal frames. It asks for a sublist of original predictions with enough entries after counting chosen sites, plus bonuses at most once per regular source so that every retained entry is covered. This is a sufficient condition. The formal predicate need not force the particular sublist or allocation proposed in the manuscript.

## Constructing coverage

Finite.lean proves Sparse.Cascade.coverage for every terminal frame satisfying the numerical bounds. Sparse.Cascade.finite then applies the earlier reduction. Read the following modules in groups.

| Files | Invariant |
| --- | --- |
| Tariff, PairOff, Keep | Unpaid slots are counted with multiplicity. Each prediction has at most one discounted target. Two unknowns pay at least 60+26. Pair singletons sharing a regular source disjointly. Only the one remaining singleton per regular source can receive the 26 bonus. |
| Representatives, Screen, Allocation | Screen out occupied sites and at most two predictions per cut. From the eligible singletons choose one representative per gate. Each represents at most nine original occurrences. The partition proves X ≤ seen + kept + 2 cuts + 9 selected + 2 conflicts. |
| Pending, Filling, Promote, BlockEvent, Joint | A zero-unknown prediction or a pair using the same regular bit has infeasibility probability at least half on fair inputs. Disjoint groups force distinct mistakes. Fresh representatives form one simultaneous legal extension, so terminality bounds their number. |
| SupplyFormula, Span, Sponsor, Reuse | A needed value comes from a saved prediction without hidden arguments or a final test with a distinguished target as its only hidden occurrence. Peel removes the exposed target. Complementing the remaining expression recovers the bit on a passing test. The proof counts uses by their supplying occurrences. |
| Expansion, Influence, Reading, MaskError, Construction | Insert one layer. Support is bounded by (2K+1)². A name has at most nine direct prediction uses and eight test occurrences, each feeding at most nine predictions. This gives 81. No private target enters an offset. At a fixed sample charge M+M(2K+1) for variation and protection and at most nine uses each for auxiliary and final errors. |

With common mass μ, additive law error e, total weighted error R and incidence B, a sufficient reserve is

    (2 cuts + 9 m) μ + 8 (R + B allowance) ≤ err μ.

The factor eight pays at most two discarded predictions per conflict and a probability of at least one quarter after comparison. The recursive allowance starts at zero and each step maps a to 3R+(3B+1)a+3Ne. No estimate assumes independence after conditioning on a successful witness.

## Closing the inequalities

Scaling, Absorb, Choices and Scaled take equal cutoffs K. For Δ=floor(N/K)+1 the selection threshold is Δ, the waiting allowance is 4Δ and err=16Δ. For packed size at most 3N and K≤N, the scale conditions bound cuts by 3Δ, and M and the exception cap each by Δ. The loss is at most (101·16+52·3+66·6)Δ=2168Δ. Sparse.Scale.normalized multiplies through by K using KΔ≤2N.

Surplus.lean instantiates the catalog and the grouped hash. For fixed K take b=12 scale(K) binom(order(K),2) hash bits. The code uses integer masses, with the error multiplied by n times 2^b. The deficit and the fixed lookup overhead fit eventually. Main.lean uses h+(4+2h)s ≤ 7(s+1)h and K=4336D. Sparse.Surplus.leading quantifies over Circuit and Gap directly. Sparse.Surplus.stability assumes a Clean, Small chain of size at most 3N and Gap. Both use Near and SparseCut as above. Neither takes Coverage or an asymptotic error premise beyond the two threshold conditions.

Envelope.lean removes the ceiling in Sparse.Surplus.allSizes. For G≥3N use the earlier stability theorem with T=185D. The slack after multiplying the desired inequality by five is at least (15D−1)(G−3N). Sparse.Surplus.envelope starts at Circuit and Gap, normalizes once preserving the entire function, and returns both bounds on that same chain along with the witness-read comparison. Its two precision parameters may be chosen independently.

The formal scope excludes rare-success extensions and the general limiting statement for arbitrary laws.
