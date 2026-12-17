# W7 bridge plan: capped tour move = S2 cappedPos (machine-free first)

## Finding that shapes the plan
The in-tree of a target y cannot have the nodes (x, port) with step x |-> encodedPos x i:
the tour needs a bounded number of candidates per node (Tour.Hyp.nc_le, 2K+Nc+6 <= 2^s
locals). encodedPos of a correction row descends through
  group walk (nthPos/oldLen candidates of ClampedRowDigits.iterate, group by group)
  -> descriptor line (Desc.lineEndpoint: exact base port | product: left lookup, midpoint,
     right lookup | copy: lookup at x/(m+1), then childNat | first-row lookup)
and the lookups at non-correction child rows are uncapped positions, which have unbounded
in-degree. So, as in the pilot (WalkContour walkGraph over SourceMotionStack trail states),
the tour nodes must be configurations of the whole forward descent: cursor (the shared
part sigma) plus a record stack (one record per entered child descriptor, depth <= kind
depth 20 + 8k) plus the walk state (group lag, ordinal). Only correction-row lookups (left
factors of products) are single steps, through the lower capped move (token < K); every
other child is entered through its own retained descriptor. Inverse steps guess a bounded
index (K * walkBound) and accept if the forward step reproduces the node.
This is not a no-go: kappa sits in the globals with O(depth * record) size per level, and
the move frame keeps O(log(K * capacity)) locals. But it is the pilot's terminal contour
re-keyed to S2, not a thin wrapper.

## Components (estimates, lines)
B1 (S2 chain, on #17558) DescentGraph: nodes, step, pre, nc, idx, mark/start/sink, final,
   legality L; Tour.Sound. Re-keyed to (task, budget M, env sigma, cursor) and to
   ClampedRowDigits.iterate / Desc.encodedEndpoint / DescriptorRead.          1.8-2.5k
B2 (S2 chain) heights and ends: Below h, ends, Tour.Hyp fields.                  0.6-0.9k
B3 (S2 chain) forward runs = encodedPos: from (x, start i) the run ends at (y, sink) iff
   cut x i = some y (determinism and existence of the descent; analog of
   ResolvesOrigin.unique, exists_resolvesOrigin_of_candidatePos).                1.2-1.8k
B4 (S2 chain) marks at the sink of y are the exposed (x, i) with cut = some y (exposure
   tested at the root-port selection, analog of startExposed); their number is the
   inCount of cappedPos; capMove K lands at cappedPos (analog of
   mem_walkGraph_marks_iff, walkRecursivePairedRowMotion_left_eq_capPos), by strong
   induction on the budget for the lower capped moves.                           1.0-1.5k
B5 (integration) edge procedure E meeting EdgeHyp: step/pre/nc/idx/mark/final/port as
   WithCalls procedures; needs the retention bits (keep, = W7 candidate/keep),
   descriptor endpoints, lower moves and positions as hypotheses at indices.     2.0-3.0k
B6 (integration) MovedHyp from move_holdsAt/moveSpec + Triple.frame; inCount as the
   walk statement from the sink with cap K + 1 (thin, ~0.3k each).               0.5-0.8k
Total: about 7-10k lines (B1-B4 machine-free: 4.6-6.7k).

## PR split (each <= 1.5k)
S2 chain on #17558: B1a (nodes, step, pre), B1b (soundness), B2, B3, B4a (marks), B4b
(capPos, induction). Integration: B5a/B5b (edge), B6.

## Risks
- B1 may need "fresh" S2 facts the pilot got from ForwardTerminal (35k lines): Desc
  visit prelude and terminal tests as functions of the node, and injectivity of the
  group-walk step (pilot keptRouteAt_inj). Not yet checked in S2; if missing, +1-2k.
- Exposure at the root needs y, so the first step of a start computes the whole descent
  forward once (a nested forward call, fine with calls) or the test moves to the sink;
  must check that cappedPos's count ranges exactly over the marks either way.

## (0) Facts B1 needs that S2 lacks (checked against work/rl-w7-base, no code)
Present in S2 already: visit data are cursor-free (Desc.visitContext,
visitContext_eq_some_of_visitPrelude); base ports injective per source (basePort_inj,
basePort_cover); CandidateRow.pos_succ / iterate_position (positions = nthCand over
candPos with IsRep guard); RowKind.depth; nthCand_spec.
Missing:
G1 group-walk step of a candidate row (pilot keptRouteAt/_eq_old/_eq_new/_inj,
   resolveKept/keptOrdinal), restated on CandidateRow.pos/cand/repPos with the IsRep
   guard as a separate test; make nthCand_inj, exists_nthCand public.          0.4-0.6k
G2 reverse base port at S2 level (incoming port of basePort, from the paired ports of
   PairedTimeLayerFamily), so an exact step has <= N predecessors.            0.15-0.3k
G3 kind depth drops when a child descriptor is entered (record stack <= 20 + 8k).
                                                                             0.15-0.25k
G4 copy step inverse (x = u*(m+1)+i from childNat) and walk/candidate count bounds
   (descCount, oldLen, capacity) for Tour.Hyp.nc_le.                          0.2-0.35k
Sum: about 0.9-1.5k (< 3k): continue. New total about 8-11k. B1+B2 now 3.3-4.9k,
close to the 4k kill line; G1 goes first as its own PR so the count is visible early.

## (1) Exposure-test placement: at the first step from a start (decided)
At the sink the cursor is y and the source x is gone; recovering x needs either the tour
itself or storing x in the node (unbounded in-degree into the sink, and Theta(log P) per
level). So the test is a guard on the step out of (x, start i): the edge computes
y = cut x i forward (nested forward call) and Exposed x y (mask, entry/rank digits at x),
and steps only if it holds. A failed start has no step, so it is not in any target's
tree. Marks at (y, sink) = {(x, i) | cut x i = some y and Exposed x y}, whose number is
the count in cappedPos; the capped move with cap K lands exactly at cappedPos. Same as
the pilot's startExposed. Constraint: the tour's K is both the column cap and the start
port bound, so compatibleCapacity concreteParams.K 1 0 <= K is required (pilot hcapK).
Node shape (as pilot): start i | entered (record stack) | walk ready lag o | select |
exact records leaf | arrived records leaf incoming | complete records; cursor in sigma.

## Status 2026-12-16
G1+G2 done: draft PR #17659 (feat/rl-w7-group-walk, head e53daf6979, base
rl-s2-ideal-reader). Worktree: .worktrees/rl-w7-bridge (own; with-calls-tour was taken
over by another agent and is left clean at its detached HEAD).
G3 finding: copy children are at stage - 1 (RowTask.copy), so the record stack is bounded
by RowTask.rank of the root (stages x kind depth), not by kind depth alone; G3 moves into
B2 (the rank-decrease facts exist in Facts.lean as rank_lt_*).

## B1a design (node shape fixed by the exposure decision)
Generic layer first (cursor sigma, rows rho), then the S2 instance in B3:
 walk   : rho -> sigma -> group j -> ordinal o -> Option (old c | term e)
          (= CandidateRow.route of encodedCandidateRow with the keep bits at the cursor),
          plus the IsRep guard as a forward test (repPos_eq_some_iff).
 line   : rho -> group j -> term e -> one of
          exact p            (base port, exactTarget test; inverse baseIn, token < dIn)
          enter pre child q post
            product: pre = capped left move (token < K), filter acceptsMidpoint,
                     child = right row, post = id
            copy   : pre = x |-> x/(m+1) if x%(m+1) = i (inverse z*(m+1)+i, no token),
                     child = copy row (stage-1), post = childNat j (inverse by division)
            prep/direct/neg: pre = id, child = firstRowTask row, post = id
          source test (visitPrelude at x) before, terminalFits after (visit data are
          cursor-free: Desc.visitContext).
Nodes kappa (cursor in sigma): start q | walk recs lag o | chosen recs (lag,e) |
 arrived recs leaf inPort | complete recs | sink, with recs a list of
 records (lag, e, token?) whose rows are replayed from the root row (fixed per tour:
 task, budget M, env).
Step guards: exposure at start q (decided above); IsRep at each walk step.
Predecessor indices (Nc): walk back by counting (1); entered child <- parent's chosen
 node (token < K or none); start (1); arrived <- exact leaf (incoming port < dIn);
 complete <- arrived/complete with a guessed leaf/record (lag <= groups, e < descCount):
 this guess is the one large index, log Nc = O(walk * log N) bits per move frame, as in
 the pilot (TerminalFrame.candidates).
Next: B1a = generic layer definitions + step/pre (~0.8-1.2k), B1b = Tour.Sound.

## Size check requested before B1a (FAILS as stated; stopped before coding)
- walk (EstimatorParams.walk) and N are fixed parameters, not input-dependent. But the
  sizes in the tour depend on the slack d of the group, not only on walk and N:
  * descriptor index e < descCount m walk N d = 2*kindCount*(2d*(d*(N*(N*letterCount^(4*walk*d)))))
    -> about 80*walk*d + 2 log N + O(log d) bits (the word of 4*walk*d letters);
  * walk ordinal o < compatibleCapacity K (groups M) j = (K+1) * 2^(64*d) -> about 64 d bits;
  * d = dyadicSlack (groups M) j = 2^(groups M - j - 1), up to about M (groups M = log M + 1).
- Predecessor guess (locals of each move frame): the completion guess (lag, e) ranges over
  all groups, so Nc is about descCount at the largest slack: log Nc = Theta(walk * M), not
  O(1). Per capped level this is Theta(M_level), so the (3j+2)*c0 shape fails unless M is
  O(1) per level or the guess is restructured.
- Record stack (globals): a record holds (lag, e, token) = O(walk * d_i) bits, not O(1).
  Entered children read at clock + d_i <= M, so sum d_i <= M_root and the stack is
  O(walk * M_root) bits in globals per tour node (also per nested level).
- Possible repair (not checked): guess the leaf digit by digit through intermediate nodes,
  keeping partial guesses in the node (globals), so locals stay O(log K + log dIn) per move
  frame; globals then carry O(walk * M) per active tour, paid against the budget decrease
  d per entry (potential form b(M) >= c*d + b(M - d)). Whether Theta(M) globals per active
  level is within the R1 accounting depends on what M is per level.

## Telescoping check (coordinator's (1)): PASSES, with two design constraints
Notation: tour root row at budget M_0; record r_i enters a child row read at clock
M_i with M_i + d_i <= M_{i-1} (PositionReadAgrees M d: lookups at clock + d <= M); slacks of
the groups of a row at budget M: d_j = 2^(G-j-1), G = groups M, geometric in j.
Sizes: record r_i = (group code, e, token?) <= c1*d_i + c0 bits, provided the group is stored
as log2 d_i (= G-1-j, O(log d_i) bits), NOT as a lag from the producing group (log G bits,
not bounded by d_i when d_i = 1). With d_i >= 1: |r_i| <= (c1+c0)*d_i. Walk ordinal at
group j: < (K+1)*2^(64 d_j), so <= 64 d_j + c0. Chosen/guessed descriptor at group j:
<= c1*d_j + c0. Constants c0, c1 depend only on walk, N, K, m (all input-independent).
Cases where a deep call or nested tour starts while a tour node is live (stack r_1..r_t,
top row at budget M_t, so stack <= alpha*(M_0 - M_t)):
 1. product left move (nested capped tour) from a chosen descriptor at group j: starts at
    clock <= M_t - d_j; live extra = chosen descriptor alpha*d_j. Matched.
 2. entering a child (product right, copy, prep/direct/neg): no call, the descriptor becomes
    record r_{t+1}, child read at M_{t+1} <= M_t - d_j. Matched.
 3. keep bits of group j at a walk node (retains): increment digits read at clock + d_j <= M_t.
    Matched (walk ordinal 64 d_j vs drop d_j).
 4. IsRep / old-list positions at a walk node of group j: a forward call at the SAME budget
    M_t (positions of groups j-1..0 of the same row). Not a drop by itself, but inside it
    every deep call happens from some group j'' < j at clock <= M_t - d_j'', and the frames
    held meanwhile are ordinals of groups j''+1..j-1 (sum < d_j'' by geometry) plus the
    current one. So that call's real need is <= alpha*M_t - (alpha - c)*d_{j-1}, and
    d_{j-1} = 2 d_j covers the tour's walk ordinal (64 d_j) once alpha >= c + 32.
    Matched, but only via this refined need; it must be the stated need of the forward
    position procedure (need(M, top group j) = alpha*M - beta*d_j), not alpha*M.
 5. exposure test at a start node: stack empty, start node O(log K). Fine.
 6. predecessor checks (walk back by counting keep bits: as 3/4; leaf and record guesses
    digit by digit: checks are base move, baseIn, childNat inverse, visit/terminal tests,
    no deep call). The partial guess is a descriptor at group j, <= alpha*d_j, and the
    guessed record's child sits at <= M_t - d_j. Matched.
No case found of a live non-empty stack across a call that drops nothing, except 4, which
is matched by the geometric slacks. Move-frame locals: direction, phase, counters <= K+1,
candidate < max(K, dIn, digit radix, 2) = O(1).
B2 invariant to state: globals(node) <= alpha*(M_0 - M_top) + 64*d_(top walk group) + c0, and
every edge call from a node at top budget M_top and top group j has
need <= alpha*M_top - beta*d_j (beta >= 64 + c0). B6 uses both for the budget.

## Status 2026-12-16 (B1, B2 done; stopped for the 2-PR report)
Worktree .worktrees/rl-w7-bridge (own). .lake/build kept (446M) for continuation; delete when W7 work ends.
- #17663 feat/rl-w7-descent-nodes (head 41e8f81088, base feat/rl-w7-group-walk = #17659):
  Estimator/DescentTour.lean (492 lines) + #17509's four commits CHERRY-PICKED (a merge of
  proto/predecessor-tour pulled ~100 unrelated main files, since #17509 sits on a newer main).
  Generic PositionDescent ρ σ (groups, route, routeBack, line : ρ → code → term → Option DescentLine,
  admits, bounds ordinals/terms/tokens/ports). DescentLine = Move + port + child? + post/postBack + fits.
  Nodes: start i | walk recs code o | chosen recs code e | arrived recs leaf | done recs | pop recs code n.
  Records (code, term, token); the code is meant as log2 slack (instance: code ℓ = groups M - 1 - j).
  Digit-by-digit forgetting: close pushes pop (pair term token + 1), halves to 1, then code unary to 0,
  then done. nc ≤ 5, every candidate is one bit or computed (routeBack = G1 counting, token, postBack).
  tour.pre = candidate filtered by (step x = some y ∧ idx ∧ NodeLegal). Proved: PositionDescent.sound.
- #17664 feat/rl-w7-descent-bounds (head b78d5c4455, base #17663): DescentTourBounds.lean (430 lines).
  Bounded G T H (replayed rows) → below, ends, hyp : Tour.Hyp (Legal) Lb start (done []) port ports 5 height.
  Budgeted budget slack α → stack_bits_le, length_add_budget_le (G3 generic: depth ≤ root budget),
  bits_le = the B2 invariant (bits ≤ α(M0 − M_top) + α·slack(top code) + size ports).
  B1+B2 = 923 new lines (kill line 4k not near).
Next (B3, S2 instance; ~1.2-1.8k): ρ = (task, budget M, env), σ = ℕ.
- route c x ℓ o = (CandidateRow.route X n j o).filter (IsRep (X.cand n j) ∘ unroute), j = groups M - 1 - ℓ,
  X = ClampedRowDigits.candidateRow (encodedCandidateRow read p N τ M σ x) ...; routeBack from
  route_eq_some_iff (count of kept below). Valid.route_* from route_eq_some_iff / count bounds.
- line c ℓ e with D := Desc.ofNat m N (2^ℓ) e and visitContext = some visit (cursor-free, CallData.lean:358):
  up folds sourceFits at x (visitPrelude) and the kind: exact = leaf, baseOut + exactTarget filter,
  down = baseIn (G2, token < dIn); product = capMove of the left row (lower tour, token < K) filtered by
  acceptsMidpoint and the right row's cut guard, enter right row at D.right % N; copy = guard x%(m+1)=i,
  x/(m+1), enter copy row (stage-1), post childNat j, postBack division; prep/neg/direct: child of
  correction kind (neg, prep of a correction row) = leaf through its capMove, else enter with id move.
  fits = terminalFits at the endpoint. admits x i = X x ∧ i < cap ∧ exposed (needs the nested forward run).
- Forward semantics: child lookups are read.position = cappedPositionRead; show by strong induction on the
  budget that the run from walk/chosen computes encodedPos/cappedPositionRead when reads = cappedReads
  (cappedReads_position). Then B4 (marks = exposed (x,i) with cut = some y; capMove = cappedPos).
- Bounded/Budgeted for S2 (G4): budgets drop by clock + d ≤ M; Nat.size of descCount (2^ℓ),
  compatibleCapacity, Nat.pair ≤ α·2^ℓ; groups monotone in M.

## Status update (B3 done)
- #17665 feat/rl-w7-descent-runs (head 9135f2ad74, base #17664): DescentTourRuns.lean (245 lines).
  termVal = (line).bind (DescentLine.endpoint val x); Solves; reaches_done_iff (rank induction).
- #17668 feat/rl-w7-capped-descent (head 50331d86ca, base #17665): CappedDescent.lean (939 lines).
  DescentRow (task, budget, env); cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits.
  Lines: exact = guardMove base; product = guardMove (low left) + enter right (enters = cut test);
  copy = copyLine; prep/direct/neg = lowLine (correction child) or enterLine. descentLine_rec = shapes.
  cappedDescent_valid (base, low R Move.Valid tokens (·<P); N ≤ tokens; admits → i < cap K 1 0),
  cappedDescent_budgeted (α = descentDigits p.walk N tokens), cappedDescent_solves (hfix + hbase +
  hlow (clock < M₀ ∧ correction → read.position = (low r).up r.port map snd) + root budget ≤ M₀),
  cappedDescent_reaches_iff: run to done [] at y ↔ admits x i ∧ x < P ∧ (encodedPos … x i).map val = some y.
  B1..B3 total ≈ 2.1k lines.
Next B4: Bounded for S2 (groups ≤ groups M₀, terms ≤ descCount (2^log M₀), length ≤ M₀) to get hyp;
  marks = exposed (x, i) with cut = some y; count = inCount; capMove of the tour lands at cappedPos;
  induction on the budget instantiating low R := capMove of the tour of R (and hlow from capMove_valid +
  the reaches iff at lower budget); base = base-port move (G2).

## Status update (B4 done; namespaces moved)
Heads: feat/rl-w7-descent-nodes 445683d24b;feat/rl-w7-descent-bounds b4035a186c;feat/rl-w7-descent-runs a141464c64;feat/rl-w7-capped-descent 93a1bc06cb;feat/rl-w7-capped-move 3e9e6120fa;
- All bridge files #17663-#17681 now in namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
  (ratchet #14831), with open Matrix.HierarchyParams.H4RankEnvironment for S2 names. Check:
  python3 -B scripts/check_root_namespaces.py --base <parent> (needs main's scripts/ dir).
- #17668 amended: hlow only for x < P.
- #17681 feat/rl-w7-capped-move: CappedDescentTour.lean (572). capDescent (ports := K), capDescent_hyp,
  capCut/capExposed/capAdmits, mem_expTour_marks_iff, expTour_marks_length, capMove_up_iff_cappedPos
  (needs compatibleCapacity K 1 0 <= K), expTour_capMove_valid (K <= K'), capLow (WF recursion on clock,
  lower rows via capLow), capLow_spec: capLow R Valid tokens (<P) and read.position R x =
  ((capLow R).up R.port x).map snd for correction rows, x < P (needs hfix, base valid + read.basePort
  follows base, N <= tokens, C <= K <= tokens).
- B5/B6 constraints from W8 (position need form α·M − β·d_j): β >= ~256 + c (lookup searches ordinals
  below oldLen j ≈ 128·d_j bits, then calls position at group j−1); β must dominate the stream place
  slope D; α >= β + c·D + 160·walk + C_row. Our descentDigits = 4A + 2 size tokens + size(K+1) + 66,
  A = 80 walk + 2N + kindCount + 2 (per unit slack); stack_bits_le gives α(M_root − M_c).
- W8 note: DescriptorRead.incrementDigits (#17517) changes to sumDigits count (Nat.log2 count); B3/B4
  only use it opaquely inside descentCandidates, so at most a mechanical rebase.
- work/rl-w7-base restacked to 5fa8e1d0c3 (after #17408): fetch before B5/B6.
Next: B5 (edge procedure meeting EdgeHyp), B6 (MovedHyp, inCount walk statement).

## Handoff for B5/B6 (written at a clean stop; all work pushed)
Worktree: /home/user/agents/cslib-frontier/.worktrees/rl-w7-bridge (branch feat/rl-w7-capped-move, clean).
Its .lake/build (~450M) is kept for the continuation; delete when W7 ends.
work/rl-w7-base fetched: origin/work/rl-w7-base = 5fa8e1d0c3. The bridge stack (#17659 -> #17663 ->
#17664 -> #17665 -> #17668 -> #17681) sits on rl-s2-ideal-reader / the older base; B5 needs
WithCallsTour.lean (EdgeHyp, EdgeOK, moveBody, moveSpec, move_holdsAt) from work/rl-w7-base, so first
merge or restack the stack onto 5fa8e1d0c3 (cherry-pick, not merge: an earlier merge pulled ~100 files).
Targets (WithCallsTour.lean on work/rl-w7-base):
- EdgeHyp S P w W G t L Lb R Rb start sink port K E nE: holds/pre/pre_base/need/post(EdgeOK)/fits.
  EdgeOK kinds: 0 step, 1 pre i, 2 code (0 at start, else nc+1), 3 idx, 4 final, 5 port,
  6 add start i, 7 add sink, 8 remove node. t := (expDescent root).tour root (CappedDescentTour.lean),
  L := Legal root (· < P), Lb := (· < P), start := .start, sink := .done [], port := PositionDescent.port,
  Nc = 5 (capDescent_hyp / expTour_hyp give Tour.Hyp with h = expHeight root).
- move_holdsAt hT hE hW hs hRb hb: procedure M with body moveBody E K meets moveSpec (capMove of t)
  with need 16(2s+1)+1+nE; 2K+Nc+6 <= 2^s.
B5 = the edge procedure E as WithCalls Stmt code for PositionDescent.step/pre/nc/idx/mark/final
(DescentTour.lean: step, back, cand, nc, idx, close, unclose; candidates computed: routeBack =
G1 counting, token, postBack). Pieces it calls:
  * route/routeBack of a group: CandidateRow.route over ClampedRowDigits.candidateRow, whose keep bits
    are the W7 retention bits. Decision needed: implement keep (ClampedRowDigits.keep, private in
    ClampedRowDigits.lean, via iterate/representatives/input/retains) as a procedure, or assume its
    spec at an index (recommended first: assume `keep j c` at a procedure index, like EdgeHyp assumes E).
  * the line of a term: Desc.ofNat decoding, visit prelude (sourceFits/terminalFits/exactTarget,
    acceptsMidpoint, enters = cut test with X and port bound), base move (G2 reverse base ports,
    #17659) and lower moves = moveSpec procedures of lower rows (capLow; capLow_spec gives
    read.position = capLow up for correction rows, Valid tokens (< P)).
  * IsRep test of X.cand at a candidate, encodedEndpoint values (read.position / basePort).
- Need form for the position procedure (W8 relies on it): need = α·M − β·d_j at group j, with
  β >= ~256 + c (lookup searches ordinals below oldLen j ≈ 128·d_j bits, then calls position at
  group j−1), β dominating the stream place slope D, α >= β + c·D + 160·walk + C_row.
  Available bounds: DescentTourBounds.bits_le (node bits <= α(M_root − M_c) + α·slack + size ports)
  with cappedDescent_budgeted α = descentDigits p.walk N tokens; stack_bits_le.
B6 = MovedHyp from move_holdsAt + Triple.frame; inCount as the tour walk from the sink with cap K+1
(the walk statement of WithCallsTour; expTour_marks_length gives marks length = cappedPos count).
Namespace rule: new declarations under Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
(open Matrix.HierarchyParams.H4RankEnvironment); check with main's scripts/check_root_namespaces.py.

## Status (B6 done, B5 started)
- Base for B5/B6: origin/work/rl-w7-bridge-base (1f66008fc5) = work/rl-w7-base 5fa8e1d0c3 + the 11 bridge
  commits cherry-picked (#17659..#17681; the four #17509 commits are already in the base, identical file)
  + #17559 (product port, 9e0b0eb2f8) cherry-picked. Local branch feat/rl-w7-edge-base = same minus #17559.
- B6: draft PR #17686 feat/rl-w7-tour-moved (head 371ca11ff5, base work/rl-w7-bridge-base), 493 lines:
  WithCallsDigits/TourMove.lean (Spec.keeping + HoldsAt.keeping = frame rule as a spec; Tour.movedHyp;
  countBody/count_triple/countSpec/count_holdsAt = capped in-count as the walk from the sink, value
  min (marks true h (y,sink)).length (K+1)); Estimator/Program/ProductPortTour.lean (ProperRow, capRoot,
  capLowBelow, capTour, capTourHeight, capTourLegal, capLow_eq, capLowBelow_valid/_position, capTour_hyp,
  capTour_marks_length, capTour_position, productPort_digitProc_of_tour: product port with EdgeHyp + layout
  instead of MovedHyp).
- Layout finding for B5: MovedHyp needs EXACT global registers after the move (g' = write (set g z) pl j), so
  Rb must determine g from the cursor and the registers outside St: fix the global length (allocate every
  global register up front; writes then keep the length) and make Rb demand all node registers = 0.
  B6 hypotheses hRb/hdet/hsetSt/hD are then provable for the concrete layout.
- B5a: draft PR #17691 feat/rl-w7-edge-dispatch (head 0067c45208, base work/rl-w7-base), 388 lines:
  CounterProgram/WithCallsTourEdge.lean, generic over Tour σ κ. Node packed in ONE global register a.node:
  pack t port enc B k = code + B*(idx + B*(final + 2*(port + B*enc k))), fields < B (B > Nc+1, port < B).
  EdgeR Rb' node pk g z := Rb' g z.1 ∧ g[node] = pk z.2; EdgeRb := Rb' g x ∧ g[node] = 0.
  edgeBody: kinds 0/1 call a.step [] / a.pre [i]; 2-5 load node, div/mod; 6/7 store eStart (Expr on [6,i]) /
  sinkVal; else store 0. StepHyp = specs of step/pre at indices with post EdgeOK 0 0 / EdgeOK 1 i.
  edgeHyp: EdgeHyp (edgeSpec ...) with nE = width [B+K+8, B+K+8] + 1 + nS. Needs W ≥ width [V,V,pk z.2].
- Next (B5b, S2): enc for PositionDescent.Node with enc (start i) an Expr in i; step procedure (dispatch on
  tag; row procedures assumed at indices: route/routeBack (keep bits), line up/down (lower moves, base ports),
  post/postBack/fits, admits); predecessor procedure = cand + filter (step reproduces, idx, NodeLegal) with
  the cursor saved in a scratch global; need form alpha*M - beta*d_j via DescentTourBounds.bits_le; then the
  concrete layout (fixed global length Lg; Rb' g x := length = Lg ∧ g[cur] = x ∧ scratch = 0) discharging
  B6's hRb/hdet/hsetSt and B5a's hRbw/hRu/hRbu.
- Layout done on #17691 (head 7a27ec4dfb, file 470 lines): LayoutRb Lg cur Z; lemmas LayoutRb.write_node (hRbw),
  EdgeRb.unique (hRbu, B6 hRb), EdgeR.unique (hRu, needs Function.Injective pk), EdgeRb.eq_of_agree (B6 hdet,
  needs St ⊆ {cur, node} ∪ Z), getD_write_cur (B6 hsetSt, set := write g cur), EdgeRb.write_cur.
  Open in layout: pack injectivity for PositionDescent nodes (port field unbounded for illegal starts -> either
  restrict R to small fields or choose enc so pack is injective), pl outside cur/node/Z.
- B5b NOT started (context ran out). Need-form analysis on paper (not proved): EdgeHyp.need is uniform per tour,
  so nE ~ max over nodes = alpha*M_root - beta*1 + c; move need = 16(2s+1)+1+nE <= alpha*M_root + c_move.
  Callers enter a lower tour from group j at root budget <= M - d_j (product left move, plan case 1), giving
  alpha*(M - d_j) + c_move <= alpha*M - beta*d_j iff (alpha - beta)*d_j >= c_move: holds for d_j >= 1 once
  alpha >= beta + c_move. Same-budget calls (IsRep positions, plan case 4) are inside E at a walk node of group
  j: callee need alpha*M - beta*d_(j-1) plus constant frames (move Small s, E [k,i], step locals) -> fine for
  beta >= const. No failing call found; the uniform nE loses nothing because every deep call of a tour sits
  below its root budget. To prove in B5b: per-node need of step/pre <= alpha*M_top - beta*d_j + c.

## Status (B5b first half done; stopped for the 2-PR report)
- Worktree /home/user/agents/cslib-frontier/.worktrees/rl-w7-bridge. Stack:
  work/rl-w7-bridge-base <- #17698 feat/rl-w7-nums (a194457c67, 257 lines, WithCallsNums.lean: base-4 digit
  list encoding Nums.cons/enc/nth/drop + prims cons/nth/drop/pair/unpair; cons_lt: linear size)
  work/rl-w7-step-base (7d24e5dd50) = bridge-base + merge #17691 + merge #17698 (pushed, no other changes)
  <- #17700 feat/rl-w7-descent-step (5fd6430c4a, 1320 lines, Estimator/Program/DescentStep.lean).
- DescentStep: Node.enc (start -> 0, else Nums.enc k.nums), pk := pack (D.tour root) port Node.enc B,
  pk_start = B*(B*(2i)), pk_eq, pk_mod_div, pk_injective (7 <= B), enc_le_pk; DescentIdx (EdgeIdx + admits,
  route, child, up, close, nth, drop, cons, pair); RowHyp (row procs as specs, records as one arg recEnc rs,
  run from EdgeRb, need nRow rs l); stepBody; step_triple (hyps hW: 16(2 sz+1) <= W, hn: 16(2 sz+1)+1+stepNeed
  <= nS per legal node; sz = len pk + 16 len bnd + 4 len B + 64); StepPost.edgeOK (needs unique cursor).
- Design decision: NO cursor save in pre. Node-only checks first (legal, idx, child/route recomputation), moving
  candidates (back, unclose) via row procs whose specs include the forward check (down then up reproduces;
  postBack then filtered post reproduces) -> a failed check never moves the cursor.
- Next: PR "pre procedure": PreRowHyp (routeBack filtered < ordinals c l, back, unclose, legal; unpair prim),
  pre_triple, StepHyp assembly for D.tour; then need form: frame ~32 size(pk) <= 64 alpha (M_root - M_c) +
  O(alpha slack + log ports + log B) by bits_le (check: Nums len counts +1 per number, so the number of
  records must be covered by Node.bits / budget drop per level; bnd (tokens, rowBnd at row c) must be
  <= poly in M_c), plus nRow at row c; conclude EdgeHyp.need.

## Status (item 4 done: need of the step; coordinator approved no-cursor-save design)
- #17698 nums head b40187755c (+len_enc_le, len_eq_size, le_cons_left/right). work/rl-w7-step-base a7de51497f
  (re-merged nums). #17700 head 8ea10eecca (1430 lines): calls charged with
  sCall k = len pk + 16 len tokens + 4 len B + 64 (tCallC charges s, continues at s' >= s, small_mono);
  hn now uses sCall; sz/bnd only in hW (width). pk_lt: pk < 2B^3 (enc nums + 1).
- #17714 feat/rl-w7-step-need head 14f6d61863 (170 lines, base feat/rl-w7-descent-step): DescentStepNeed.lean:
  len_pk_le, len_enc_nums_le, need_data, step_need_le: with hnRow: nRow rs l + beta*slack c l <=
  A*M_c + gamma*(M_root - M_c) + cR, 64 alpha <= beta, 64 alpha + 288 + gamma <= A:
  16(2 sCall+1)+1+stepNeed <= A*M_root + cR + 64 size ports + 512 len tokens + 224 len B + 3000.
  => nE = A*M_root + O(1). bnd finding: bnd had groups (log log M digits, unpaid) and the child's first
  ordinal (O(M_c') digits): fatal in the frame, harmless after the last call -> fixed by sCall.
- Next: (2) PR 3 predecessor procedure (frame = sCall + candidate index; same need lemma shape), StepHyp/EdgeHyp
  assembly for D.tour; (3) Prim.InSpace for Nums. Budgeted for capDescent not built yet (alpha, B from it).
  No rebase onto renamed S2 chain until W7 PRs complete (one restack later).

## Handoff (stopped: context low). Coordinator's order: (1) Budgeted for capDescent, (2) PR 3 pre + StepHyp/EdgeHyp
## assembly + lemma "capped move entered at budget <= M - d_j fits alpha*M - beta*d_j", (3) Prim.InSpace for Nums.
- (1) is almost there: CappedDescent.lean:608 `cappedDescent_budgeted` proves
  (cappedDescent ...).Budgeted DescentRow.budget DescentRow.slack (descentDigits p.walk N tokens), and
  CappedDescentTour.lean:106 (inside capDescent_bounded) transfers it to capDescent as a local `have hB`
  (⟨h.child_le, h.slack_pos, h.record_le, h.walk_le, h.term_le, h.pop_le⟩). Expose that as a theorem
  `capDescent_budgeted` (alpha = descentDigits p.walk N tokens, input-independent). B = 7 suffices
  (pk_injective needs 7 <= B; start's port i sits in the top field, unbounded is fine since enc start = 0).
  Slacks: slack r l = 2^l for l < groups (DescentRow.slack_eq), group code l = groups - 1 - j.
  ports = compatibleCapacity K 1 0, tokens a parameter (>= N): constants -> step_need_le's constant is O(1).
- (2) pre procedure: worktree branch feat/rl-w7-step-need (#17714) is the top of the stack; base PR 3 on it.
  Design (approved): no cursor save. cand y i (DescentTour.lean:183): node-only checks (NodeLegal via a
  `legal` row proc or prims, idx, recomputed route/child) before moves; moving candidates `back` (down then
  up reproduces) and `unclose` (postBack then filtered post reproduces) as row procs whose specs include the
  forward check. Frame at calls = sCall + candidate index (< 6) -> reuse step_need_le's proof shape
  (need_data, len_pk_le, len_enc_nums_le in DescentStepNeed.lean). Then StepHyp (WithCallsTourEdge.lean:107)
  from step_triple + StepPost.edgeOK (needs unique cursor: EdgeRb.unique for LayoutRb) and edgeHyp of #17691:
  nE = width [B+K+8, B+K+8] + 1 + nS = A*M_root + O(1). Fit lemma: M_root <= M - d_j and
  alpha_pos >= A + c_move, (alpha_pos - beta) d_j >= c_move (plan "Need-form analysis" above).
- (3) Prim.InSpace (WithCalls.lean:124, helper Prim.inSpace_ofEnc :144) for consPrim/nthPrim/dropPrim/
  pairPrim/unpairPrim in WithCallsNums.lean (#17698).

## Status (pre procedure done)
- #17721 feat/rl-w7-descent-pre head 835a1d6d82 (base feat/rl-w7-step-need, 1243 lines): capDescent_budgeted
  (CappedDescentTour), DescentPre.lean: backAt/routeBackAt/popOk/uncloseAt, PreIdx, PreRowHyp, pre_* math lemmas,
  preBody, pre_triple (from EdgeR, Legal, i < nc; hn per z), PrePost.edgeOK, pre_data, pre_need_le (hyps
  hs0: slack c 0 <= 1, hs1: monotone, hs2: slack (l+1) <= 2 slack l; 128 alpha <= beta). globals/store_next public.
- Next: PR assembly (StepHyp/EdgeHyp for D.tour, DescentRow slack facts, fit lemma) + Prim.InSpace for Nums.

## Status (assembly done; stopped for the 2-PR report)
- #17729 feat/rl-w7-descent-edge head bd8ed5a7a0 (base feat/rl-w7-descent-pre #17721, 247 lines):
  DescentEdge.lean: descSpec, descent_stepHyp, descent_edgeHyp (needs t.Hyp K 5 h, B > ports of legal states,
  hb : body E = edgeBody a B (2BB*reg1) (pk (done [])), hWe), descent_need, capDescent_need, need_fits
  (A*M' + c <= alpha*M - beta*d from M'+d <= M, A <= alpha, c + beta*d <= alpha*d);
  CappedDescent.lean: DescentRow.slack_zero/slack_le_succ/slack_succ_le.
- Remaining: (3) Prim.InSpace for Nums prims (InSpaceLib has budget_natAdd/Mul/Div/Mod/Pow/getD/iterate;
  unpair needs sqrt, nth/drop recursion on base-4 digits); capDescent instance of descent_edgeHyp with
  B := max 7 (ports+1) + capDescent_hyp; row procedures (RowHyp/PreRowHyp/hnRow); layout discharge via LayoutRb.
- Worktree branch: feat/rl-w7-descent-edge (clean).

## Status (capDescent instance done)
- #17734 feat/rl-w7-capdescent-edge head 9e8191d686 (base feat/rl-w7-descent-edge #17729, +351 lines):
  Program/CappedDescentEdge.lean: generic bnd_lt/szPre_le (szBound α M ports tokens B, linear in M_root),
  capZ (scratch = all but cur/node), capLayout_width, capDescent_rep, capDescent_szPre_le, capDescent_edgeHyp
  (all of descent_edgeHyp discharged except RowHyp/PreRowHyp/hnRow, prims, bodies; B ≥ 7, K < B; a.step ≠ a.pre
  from stepBody ≠ preBody). CappedDescentTour: capDescent_valid exposed.
- Next: Prim.InSpace for Nums prims; row procedures (item 2) / candidate+keep (item 3).
- #17742 feat/rl-w7-nums-space head ca1dc5c7f1 (base feat/rl-w7-nums #17698, +337): WithCallsNumsSpace.lean:
  inSpace_of_args/inSpace_of_two (Prim of its args, linear space -> InSpace for every encA, via comp_logSpace),
  pair/unpair (natSqrt), codeStep/code/cons, hdStep (one pass, stop flag) -> hd/tl, drop = tl^[j], nth.
  All five *Prim_inSpace proved, axioms clean. Item (4) DONE.
- Remaining: item 2 (row procedures: RowHyp admits/route/child/up/close, PreRowHyp back/routeBack/popOk/unclose,
  hnRow) and item 3 (candidate/keep). Worktree back on feat/rl-w7-capdescent-edge (clean).

## Status (row procedures, part 1: lower move; stopped at a clean point)
- #17753 feat/rl-w7-ctx-layout head fd2bdbf539 (base feat/rl-w7-capdescent-edge #17734, +507/-34):
  CtxRb layout (context register `ctx` with value v; capDescent_edgeHyp now on CtxRb, G gets size v);
  Program/LowerMove.lean: pushCtx/pushBody/popBody (+triples), LowerHyp, lowUpBody/lowUp_triple
  (guardMove up with move-back on failed target test), lowBackBody/lowBack_triple, guardMove_back
  (= backAt filter for guarded valid moves). Axioms clean.
- FINDINGS (design):
  1. Root of a tour: procedures are shared by all tours, so the root row must be data in globals
     (old layout forbade it). Fixed by CtxRb; under the coordinator's row-call interface the pushed
     frame should be (task, M) of the lower row (+ env moved in globals) instead of [ℓ, e, R].
  2. Row data (env, suffixes) is Θ(log P) bits: must never sit in a frame across a nested tour call.
     Row procedures must recompute after nested calls (lowUp re-tests the guard after the move).
  3. admits (capAdmits) runs the forward descent from (x, walk [] 0 i) and then needs x AND y for the
     exposure test: x (log P) is held across nested tours. Depth of nesting is bounded by the task
     rank (lower rows have smaller rank), so the need form must become A*M + L*rank + c|ctx| (cR
     per root, rank-dependent), not a uniform cR.
  4. IsRep inside route (comparing positions of earlier candidates) holds a log P value across the
     position call of group j-1 (same row, same budget): depth = #groups = log M -> O(log M log P)
     unless W8's retention spec avoids holding a position (assume `isRep j c` as a retention spec).
- Next: (a) move instance: LowerHyp.move from move_holdsAt + capDescent_edgeHyp at the lower root
  (induction on budget; single Spec over ctx); (b) dispatch `up`/`back` by line shape (exact: base
  move via W6 inPort/outPort prims; low/product: LowerMove; enter/copy: arithmetic); (c) child, close,
  unclose, popOk, route/routeBack over line-data + retention specs, all following RowCall.ofArgs;
  (d) hnRow with the rank-dependent cR.

## Status (space fixes: leaf equality + start test by port; stopped for the 2-PR report)
- #17767 feat/with-calls-vertex-eq-leaf (head b1d04412ca, base feat/with-calls-vertex-equality = #17510):
  VertexEqualityWithCalls: vertexPhaseRest (split out of vertexEqPhase, old body unchanged), vertexPhaseSwitch,
  vertexPhaseBody (+ vertexPhaseBody_triple: [p, v] -> bit of phase p, block(step_p(T,v))), vertexEqLeafPhase,
  vertexEqLeafBody (+ vertexEqLeafBody_triple: visit on [u, p%2, p] runs phase p AT the endpoint, returns only
  the bit; holds for any catalytic T). Same commit as local branch feat/rl-w7-cand-eq (f04740d9eb, on #17753) for
  the W7 stack (cherry-pick it into the visit PR).
- #17976 feat/rl-w7-admits (head f4115e9901, base feat/rl-w7-ctx-layout #17753): cherry-picks of W8 RowCall
  (6946149b44) + RowReads (7297bd989f) + adaptation commit (RowCall at #17765 head for RowArgIdx; open
  Matrix.HierarchyParams.H4RankEnvironment). Program/StartTest.lean: capAdmits_eq_read, entry/rank_admits_iff
  (θ = 1/2048, Horner of codes), startTestBody/startTest_triple, startTest_capAdmits (EntryOperandProc/
  FinalRankProc; need D(prec+1) + αM + c₀ + O(1), no rank term). Open: hcall (A.task/A.budget hold the root's
  (taskCode, M) when step calls admits) -> item 3 (context = (task, M) frames); src test as hypothesis.
- DESIGN FINDING for the restoring visit (fix B step 2): the analysis' "run step to arrived, act, run pre back"
  does NOT act at the endpoint of the position when the line enters child rows: the position is reached only
  after the closes (post maps + pops). Pops FORGET the record digits (Node.pop), so pre from `done rs` is a tree
  search, not a path. Restoring design: forward with `step` until the first `arrived` (all nodes on that path
  have nc = 1, so `pre` with i = 0 undoes it deterministically); then apply the post maps of the stacked records
  top-down WITHOUT popping (row proc `close`-without-pop, i.e. RowHyp.close's Moved spec, keeping the node, plus
  a counter of closed records, O(log depth) = O(1) bits); act (vertexPhaseBody at the cursor); apply postBack
  bottom-up (PreRowHyp.unclose's inverse map); then pre(0) back to `walk rs ℓ c` (stop test: depth |rs| and code
  ℓ, both O(1)/O(log d_j)); finally restore the node register to the caller's `walk rs ℓ o`. Locals: ℓ, c, o,
  action/phase, bit, counter = O(d_j) + O(1). Recursion: step -> route -> isRep -> visit -> step; prove by
  induction on (budget, group) with need α·M − β·d_j (case 4 of the telescoping list).
- Next order: (B2) restoring visit as above (generic over PositionDescent with row procs at indices),
  (B3) candEq = vertexEqLeafBody with visit, isRep scan, (B4) need lemma; then item 3 (pushCtx as (task, M)
  frames, task code as a paid difference), then remaining row procs + hnRow.

## BLOCKER found before coding the restoring visit (2026-12-17): records copied into frames
- stepBody (#17700, DescentStep.lean:443) loads the node register (pk = tag + ALL records rs + ℓ, o/e) into
  locals 1..4 and keeps them across the row calls; the calls are charged sCall = len pk + ... (DescentStep:335).
  The row procedures also take the records as an argument: route/child/up/close on [ℓ, o|e, recEnc rs]
  (DescentIdx docs), so the route frame holds another copy.
- With isRep implemented by restoring visits (fix B), route at group j -> isRep -> visit of an old candidate ->
  step at walk rs (ℓ+1) c' -> route at group j-1 -> ... nests G = groups(M_c) levels INSIDE ONE ROW, each level
  holding a step frame with pk and a route frame with recEnc rs: G·Θ(|rs|) bits. |rs| ≤ α(M_root − M_c) can be
  Θ(L) (few records with large drops), G ≈ log L -> Θ(L log L). Formally: step_need_le's hypothesis hnRow
  (nRow rs ℓ + β·slack ≤ A·M_c + γ(M_root − M_c) + cR) becomes unprovable, since nRow(rs, ℓ) ≥ nested step
  need ≥ 32·len pk at each of the G levels, i.e. ≥ G·32·α'(M_root − M_c).
- The telescoping list (case 4) assumed the records live only in globals; the step/row-call frames break that.
- Proposed fix (needs coordinator OK, touches #17700/#17714/#17721/#17729/#17734): row procedures are called
  with the node register HOLDING the current node (EdgeR, not EdgeRb with node = 0) and must restore it; they
  read the records from the node register (or get (task, M) of the current row as args per the row-call
  interface) and take only O(d_j) args (ℓ, o|e). The step/pre frames keep only the tag and the small fields
  (ℓ, o|e, token) and RELOAD the node register after each row call to build the successor. The restoring visit
  then shares the records in the node register (it starts at walk rs ℓ' c with the SAME rs and pushes above
  them). sCall becomes O(slack of the top group) instead of len pk; step_need_le's frame term changes from
  16(2 sCall+1) to O(d_j) + const, and hnRow becomes provable with the telescoping (β ≥ γ + c, α ≥ β + γ + c').

## Frame redesign (in progress)
- De-risk lemma need_le_of_calls closes (scratchpad NeedTel.lean): β ≥ 2a+b, α ≥ β+a+b, C ≥ b.
- #17700 plan: RowHyp gets B; preconditions EdgeR (node register holds pk k) + Legal (x,k); args [ℓ,o|e] (close: [code, term]); Moved: some(u,y) → Rb' g' y ∧ g'.getD node = g.getD node ∧ v=u+1.
  stepBody: rowCall = clearNode(assign 1,2,4 := 0); call; reloadNode(load 1; assign 2 div; prim 4 drop 1). failRestore → assign 0 0.
  sCall k := callBits k + Nums.len tokens + 4 (callBits = own, done(r::_) => r.bits). Lemma tRowCall.
- W8 update: task as separate fields RowTaskArgs + RowArgIdx.call_of_stores, commit bb839d5388 (#17975); cherry-pick with 6946149b44/7297bd989f into the #17976 restack; (task,M) frames store these fields. isRep/candEq specs compatible with #17977 GroupArgIdx layouts.
- #17976 restack: cherry-pick 6946149b44, bb839d5388, 0709f817ae (suffix stacks in own registers), 7297bd989f.

## Paused state (2026-12-17, pause request: land lower PRs)

Frame discipline (records only in the node register; row procedures get
(task, M) + O(d_j) args and restore the node register) is implemented, strictly
green, committed and force-pushed on:

- #17700 feat/rl-w7-descent-step    bfa76fb114 (RowHyp/PreRowHyp take B; rowCall/clearNode/reloadNode; NodeRegs; tRowCall)
- #17714 feat/rl-w7-step-need       03c18daa68 (step_need_le; need_le_of_calls telescoping lemma lives here)
- #17721 feat/rl-w7-descent-pre     1090bbccd3 (O(1) stack-suffix args; sPre; pre_need_le with 128α ≤ β)
- #17729 feat/rl-w7-descent-edge    14d8172c68 (descent_need/capDescent_need without γ/hA/hlen)
- #17734 feat/rl-w7-capdescent-edge bebfd6d5fe (node_data, callBits_preBits_le, szBound 34→40)

NeedTel.lean (standalone de-risk of need_le_of_calls) is on wip/rl-w7-frames
under scratch/; it is subsumed by DescentStepNeed.need_le_of_calls.

Next steps (not started):
1. #17753 feat/rl-w7-ctx-layout: `git rebase --onto feat/rl-w7-capdescent-edge 9e8191d686`,
   adapt LowerMove.lean / CappedDescentEdge edits to B-carrying RowHyp, no γ/hA/hlen.
2. #17742 nums-space (base #17698): check whether a restack is needed.
3. #17976 feat/rl-w7-admits (old base fd2bdbf539): restack onto capdescent-edge, cherry-pick
   6946149b44 + bb839d5388 + 0709f817ae together, plus 7297bd989f; StartTest/hcall use separate
   task fields (RowTaskArgs, RowArgIdx.call_of_stores); admits precondition now `Rb' g x → Lb x`.
4. cand-eq (local feat/rl-w7-cand-eq f04740d9eb on fd2bdbf539): restack likewise; keep isRep/candEq
   specs compatible with #17977 GroupArgIdx layouts.
5. Update PR bodies of #17700/#17714/#17721/#17729/#17734 to describe the frame discipline.
6. Then: restoring visit, candEq/isRep, need lemma instantiation, remaining row procedures, hnRow.
No new PRs (3-open-layer cap).
