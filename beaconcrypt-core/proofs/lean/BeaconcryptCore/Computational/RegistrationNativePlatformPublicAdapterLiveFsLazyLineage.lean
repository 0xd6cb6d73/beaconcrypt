-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore

/-! Generic lineage hop of the live forward-secrecy proof, for an arbitrary client `work` over the handle-based cell interface `CellSpec` and any other oracles `Other`. One ratchet lineage starts at the chain `start`; chain `i + 1` is the next chain of cell `i`. The client never holds a lineage chain: `known address` asks for the production KDF at a client-known input, `step i` returns only the material (message key and nonce) of lineage cell `i`, and `reveal i` reads lineage chain `i`, which is stopped below the threshold `stop`. World `k` (`game … k …`) uses eagerly sampled independent uniform cells for cells `0 … k-1` and production cells afterwards. Its event is the client's own decision `ok` together with the world-side freshness check that no lineage chain below `span` is among the client's candidate values `cands`.

`actual_endpoint` and `random_endpoint` show that worlds `j + 1` and `j + 2` are exactly the real-child and independent-child games of the generic hop of `LiveFsLazyLineageCore`, with cell `j` as parent and its hidden next chain as the coordinate. Both are derived from per-query laws of `lineageImpl` (`impl_swap`, `impl_extend`). `hop_bound` then charges `hopLoss`: the Extract and HMAC advantages of the existing constructed reductions for the decision observer and for the alias tester, `2^-352` and `qCand/2^256`. The premises are the functional HKDF contract, the structural stop condition `j + 1 < stop` and a candidate-count bound. The resource bills of all reductions and challenger worlds follow. Earlier designs with byte-keyed full cells are not sound for this hop, because a client holding a full cell can compute the next production cell itself. -/

open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open PqxdhOrderedChainHybrids RawCtxSelectedParentEntry
open RawCtxFullPreimageTester (production)
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore

/-- Cell requests: a KDF at a client-known address, the material of hidden lineage cell `index`, or a live read of lineage chain `index`. -/
inductive Query where
  | known (address : JointKdfAddress)
  | step (index : Nat)
  | reveal (index : Nat)

/-- A read of a lineage chain below the stop threshold is answered by an explicit stop marker; other reads return the chain bytes. -/
inductive Reply where
  | stopped
  | value (chain : RootOutput)

/-- The handle-based cell interface. -/
def CellSpec : OracleSpec Query
  | .known _ => FullOutput
  | .step _ => Material
  | .reveal _ => Reply

/-- Lineage chain `i`: chain 0 is the start; chain `i + 1` is the next chain of cell `i`, which is the eager cell when present and the production cell of chain `i` otherwise. -/
noncomputable def chainAt (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) : Nat → RootOutput
  | 0 => start
  | i + 1 => nextChain (cells.getD i (production source (chainAt source start cells i)))

/-- Lineage cell `i`. -/
noncomputable def cellAt (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (cells : List FullOutput)
    (i : Nat) : FullOutput :=
  cells.getD i (production source (chainAt source start cells i))

/-- The cell service of one world: production at known inputs, material only for lineage cells, stopped reads below `stop`. -/
noncomputable def lineageImpl (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (cells : List FullOutput) (stop : Nat) : QueryImpl CellSpec ProbComp
  | .known address => pure (productionStream source.crypto address)
  | .step i => pure (material (cellAt source start cells i))
  | .reveal i => pure (if i < stop then .stopped else .value (chainAt source start cells i))

/-- Exactly `k` eager cells. -/
abbrev Cells (k : Nat) := {cells : List FullOutput // cells.length = k}

/-- Cells `0 … k-1`, sampled in order as independent uniform full outputs. -/
noncomputable def sampleCells : (k : Nat) → ProbComp (Cells k)
  | 0 => pure ⟨[], rfl⟩
  | k + 1 => do
      let prior ← sampleCells k
      let last ← $ᵗ FullOutput
      pure ⟨prior.1 ++ [last], by simp [prior.2]⟩

variable {ι : Type} {Other : OracleSpec ι} {Result : Type}

/-- The world event: the client's own decision and no lineage chain below `span` among the candidates. -/
def event (chains : Nat → RootOutput) (ok : Result → Bool) (span : Result → Nat)
    (cands : Result → List RootOutput) (result : Result) : Bool :=
  ok result && !decide (∃ i < span result, chains i ∈ cands result)

/-- World `k`: cells `0 … k-1` uniform, every later cell production. -/
noncomputable def game (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (other : QueryImpl Other ProbComp) (work : OracleComp (CellSpec + Other) Result) (k stop : Nat)
    (ok : Result → Bool) (span : Result → Nat) (cands : Result → List RootOutput) : ProbComp Bool := do
  let cells ← sampleCells k
  event (chainAt source start cells.1) ok span cands <$>
    simulateQ (lineageImpl source start cells.1 stop + other) work

/-- The target-free continuation of hop `j`: the parent cell is rebuilt from its retained material with a fixed placeholder chain, followed by the supplied child cell. -/
noncomputable def observed (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)
    (other : QueryImpl Other ProbComp) (work : OracleComp (CellSpec + Other) Result) (j stop : Nat)
    (context : Cells j × Entry) (child : FullOutput) : ProbComp (Result × (Nat → RootOutput)) :=
  (fun result => (result, chainAt source start (context.1.1 ++ [realize context.2 default, child]))) <$>
    simulateQ (lineageImpl source start (context.1.1 ++ [realize context.2 default, child]) stop + other) work

/-- The observer-computable part of the event: every lineage chain except the hidden chain `j + 1`. -/
def okOf (j : Nat) (ok : Result → Bool) (span : Result → Nat) (cands : Result → List RootOutput)
    (value : Result × (Nat → RootOutput)) : Bool :=
  ok value.1 && !decide (∃ i < span value.1, i ≠ j + 1 ∧ value.2 i ∈ cands value.1)

/-- The candidates checked against the hidden chain `j + 1` (none when it is not below `span`). -/
def candsOf (j : Nat) (span : Result → Nat) (cands : Result → List RootOutput)
    (value : Result × (Nat → RootOutput)) : List RootOutput :=
  if j + 1 < span value.1 then cands value.1 else []

/-- The ratchet address of the parent cell `j`. -/
noncomputable def address (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (j : Nat)
    (prior : Cells j) : JointKdfAddress :=
  FixedHkdfDomain.ratchet.address (chainAt source start prior.1 j).toList

/-- The loss of hop `j`: both Extract/HMAC pairs of the generic hop, the finite-image term and the delayed-guess term. -/
noncomputable def hopLoss (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512) (start : RootOutput)
    (other : QueryImpl Other ProbComp) (work : OracleComp (CellSpec + Other) Result) (ok : Result → Bool)
    (span : Result → Nat) (cands : Result → List RootOutput) (j stop qCand : Nat) : ℝ :=
  extractLoss hmac (sampleCells j) (address source start j)
      (observer (observed source start other work j stop) (okOf j ok span cands)) +
    hmacLoss hmac (sampleCells j) (address source start j)
      (observer (observed source start other work j stop) (okOf j ok span cands)) +
    extractLoss hmac (sampleCells j) (address source start j)
      (tester source (observed source start other work j stop) (candsOf j span cands)) +
    hmacLoss hmac (sampleCells j) (address source start j)
      (tester source (observed source start other work j stop) (candsOf j span cands)) +
    (2 ^ 352 : ℝ)⁻¹ + (qCand : ℝ) / (2 ^ 256 : ℝ)

section laws
variable (source : FixedHkdfSha512NoSaltSource) (start : RootOutput)

private theorem getD_prefix (prior rest : List FullOutput) (i : Nat) (fallback : FullOutput)
    (small : i < prior.length) : (prior ++ rest).getD i fallback = prior.getD i fallback := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left small]

private theorem getD_at (prior rest : List FullOutput) (x : FullOutput) (fallback : FullOutput) :
    (prior ++ x :: rest).getD prior.length fallback = x := by
  simp [List.getD_eq_getElem?_getD]

private theorem getD_beyond (cells : List FullOutput) (i : Nat) (fallback : FullOutput)
    (large : cells.length ≤ i) : cells.getD i fallback = fallback := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none large]

private theorem getD_second (prior : List FullOutput) (p c fallback : FullOutput) :
    (prior ++ [p, c]).getD (prior.length + 1) fallback = c := by
  simp [List.getD_eq_getElem?_getD]

/-- Chains up to the parent index depend only on the prior cells. -/
private theorem chain_prefix (prior rest rest' : List FullOutput) (i : Nat) (small : i ≤ prior.length) :
    chainAt source start (prior ++ rest) i = chainAt source start (prior ++ rest') i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have lt : i < prior.length := small
      simp only [chainAt]
      rw [getD_prefix _ _ _ _ lt, getD_prefix _ _ _ _ lt, ih (Nat.le_of_lt lt)]

/-- Swapping the parent cell changes no chain except the parent's next chain. -/
private theorem chain_swap (prior : List FullOutput) (p p' c : FullOutput) (i : Nat)
    (ne : i ≠ prior.length + 1) :
    chainAt source start (prior ++ [p, c]) i = chainAt source start (prior ++ [p', c]) i := by
  rcases Nat.lt_or_ge i (prior.length + 1) with small | large
  · exact chain_prefix source start prior _ _ i (Nat.lt_succ_iff.mp small)
  · obtain ⟨t, rfl⟩ : ∃ t, i = prior.length + 2 + t := ⟨i - (prior.length + 2), by omega⟩
    clear ne large
    induction t with
    | zero => simp only [chainAt, getD_second]
    | succ t ih =>
        have lenX : (prior ++ [p, c]).length ≤ prior.length + 2 + t := by simp
        have lenY : (prior ++ [p', c]).length ≤ prior.length + 2 + t := by simp
        rw [show prior.length + 2 + (t + 1) = (prior.length + 2 + t) + 1 from by omega]
        simp only [chainAt]
        rw [getD_beyond _ _ _ lenX, getD_beyond _ _ _ lenY, ih]

/-- Every lineage cell has the same material after a material-preserving parent swap. -/
private theorem material_swap (prior : List FullOutput) (p p' c : FullOutput) (same : material p = material p')
    (i : Nat) :
    material (cellAt source start (prior ++ [p, c]) i) = material (cellAt source start (prior ++ [p', c]) i) := by
  unfold cellAt
  rcases Nat.lt_trichotomy i prior.length with small | rfl | large
  · rw [getD_prefix _ _ _ _ small, getD_prefix _ _ _ _ small, chain_swap source start prior p p' c i (by omega)]
  · rw [getD_at, getD_at]; exact same
  · rcases Nat.lt_or_ge i (prior.length + 2) with mid | far
    · obtain rfl : i = prior.length + 1 := by omega
      rw [getD_second, getD_second]
    · have lenX : (prior ++ [p, c]).length ≤ i := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have lenY : (prior ++ [p', c]).length ≤ i := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [getD_beyond _ _ _ lenX, getD_beyond _ _ _ lenY, chain_swap source start prior p p' c i (by omega)]

/-- Per-query law: when the parent's next chain is below the stop threshold, the cell service does not depend on the parent's chain coordinate. -/
theorem impl_swap (prior : List FullOutput) (p p' c : FullOutput) (same : material p = material p')
    (stop : Nat) (stopped : prior.length + 1 < stop) :
    lineageImpl source start (prior ++ [p, c]) stop = lineageImpl source start (prior ++ [p', c]) stop := by
  funext query
  cases query with
  | known address => rfl
  | step i => simp only [lineageImpl, material_swap source start prior p p' c same i]
  | reveal i =>
      show (pure (if i < stop then Reply.stopped else Reply.value (chainAt source start (prior ++ [p, c]) i)) :
          ProbComp Reply) = pure (if i < stop then Reply.stopped else Reply.value (chainAt source start (prior ++ [p', c]) i))
      by_cases below : i < stop
      · simp only [below, ite_true]
      · simp only [below, ite_false, chain_swap source start prior p p' c i (by omega)]

/-- Appending the production cell of the next chain changes no chain. -/
private theorem chain_extend (cells : List FullOutput) (i : Nat) :
    chainAt source start cells i =
      chainAt source start (cells ++ [production source (chainAt source start cells cells.length)]) i := by
  rcases Nat.lt_or_ge i (cells.length + 1) with small | large
  · simpa using chain_prefix source start cells [] [production source (chainAt source start cells cells.length)] i
      (Nat.lt_succ_iff.mp small)
  · obtain ⟨t, rfl⟩ : ∃ t, i = cells.length + 1 + t := ⟨i - (cells.length + 1), by omega⟩
    clear large
    induction t with
    | zero =>
        have pre := chain_prefix source start cells [] [production source (chainAt source start cells cells.length)]
          cells.length le_rfl
        simp only [List.append_nil] at pre
        simp only [chainAt]
        rw [getD_beyond _ _ _ le_rfl, getD_at cells [] _ _]
    | succ t ih =>
        have lenX : cells.length ≤ cells.length + 1 + t := by omega
        have lenY : (cells ++ [production source (chainAt source start cells cells.length)]).length ≤
            cells.length + 1 + t := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
        rw [show cells.length + 1 + (t + 1) = (cells.length + 1 + t) + 1 from by omega]
        simp only [chainAt]
        rw [getD_beyond _ _ _ lenX, getD_beyond _ _ _ lenY, ← ih]

/-- Per-query law: appending the production cell of the next chain does not change the cell service. -/
theorem impl_extend (cells : List FullOutput) (stop : Nat) :
    lineageImpl source start cells stop =
      lineageImpl source start (cells ++ [production source (chainAt source start cells cells.length)]) stop := by
  funext query
  cases query with
  | known address => rfl
  | step i =>
      simp only [lineageImpl, cellAt]
      rcases Nat.lt_trichotomy i cells.length with small | rfl | large
      · rw [getD_prefix _ _ _ _ small, ← chain_extend source start cells i]
      · rw [getD_beyond _ _ _ le_rfl, getD_at cells [] _ _]
      · have lenY : (cells ++ [production source (chainAt source start cells cells.length)]).length ≤ i := by
          simp; omega
        rw [getD_beyond _ _ _ (Nat.le_of_lt large), getD_beyond _ _ _ lenY, ← chain_extend source start cells i]
  | reveal i => simp only [lineageImpl, ← chain_extend source start cells i]

private theorem chain_parent (prior : List FullOutput) (p : FullOutput) (rest : List FullOutput) :
    chainAt source start (prior ++ p :: rest) (prior.length + 1) = nextChain p := by
  simp only [chainAt, getD_at]

omit source start in
/-- The world event splits into the observer-computable part and the hidden-chain membership. -/
private theorem event_split (f g : Nat → RootOutput) (j : Nat) (target : RootOutput)
    (hf : ∀ i, i ≠ j + 1 → f i = g i) (ht : f (j + 1) = target) (ok : Result → Bool) (span : Result → Nat)
    (cands : Result → List RootOutput) (result : Result) :
    event f ok span cands result = privateDecision (okOf j ok span cands) (candsOf j span cands) target (result, g) := by
  have key : (∃ i < span result, f i ∈ cands result) ↔
      ((∃ i < span result, i ≠ j + 1 ∧ g i ∈ cands result) ∨
        target ∈ (if j + 1 < span result then cands result else [])) := by
    constructor
    · rintro ⟨i, hi, hm⟩
      by_cases h : i = j + 1
      · subst h
        right
        simp only [hi, ite_true, ← ht]
        exact hm
      · exact Or.inl ⟨i, hi, h, by rw [← hf i h]; exact hm⟩
    · rintro (⟨i, hi, hne, hm⟩ | hm)
      · exact ⟨i, hi, by rw [hf i hne]; exact hm⟩
      · by_cases hs : j + 1 < span result
        · simp only [hs, ite_true] at hm
          exact ⟨j + 1, hs, by rw [ht]; exact hm⟩
        · simp [hs] at hm
  have hk : decide (∃ i < span result, f i ∈ cands result) =
      decide ((∃ i < span result, i ≠ j + 1 ∧ g i ∈ cands result) ∨
        target ∈ (if j + 1 < span result then cands result else [])) := decide_eq_decide.mpr key
  unfold event privateDecision okOf candsOf
  dsimp only
  rw [hk, Bool.decide_or, Bool.not_or, Bool.and_assoc]

end laws

section endpoints
variable (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (other : QueryImpl Other ProbComp)
  (work : OracleComp (CellSpec + Other) Result) (ok : Result → Bool) (span : Result → Nat)
  (cands : Result → List RootOutput)

/-- Actual endpoint: world `j + 1` (cells `0 … j` uniform) is the real-child game of the generic hop, with parent cell `j` drawn after the prior cells and the child the production cell of its hidden next chain. -/
theorem actual_endpoint (j stop : Nat) (stopped : j + 1 < stop) :
    game source start other work (j + 1) stop ok span cands =
      privateActual source (sampleCells j) (address source start j)
        (observed source start other work j stop) (okOf j ok span cands) (candsOf j span cands) := by
  simp only [game, sampleCells, privateActual, RawCtxSelectedParentCandidates.sample, bind_assoc, pure_bind]
  refine bind_congr fun prior => bind_congr fun parent => ?_
  have len : prior.1.length = j := prior.2
  have same : material parent = material (realize (fromOutput (address source start j prior) parent) default) :=
    (congrArg Prod.fst (parts (fromOutput (address source start j prior) parent) default)).symm
  have lenX : (prior.1 ++ [parent]).length = prior.1.length + 1 := by simp
  have shape : prior.1 ++ [parent] ++ [production source (nextChain parent)] =
      prior.1 ++ [parent, production source (nextChain parent)] := by simp
  have parentChain : chainAt source start (prior.1 ++ [parent]) (prior.1.length + 1) = nextChain parent :=
    chain_parent source start prior.1 parent []
  have implEq : lineageImpl source start (prior.1 ++ [parent]) stop =
      lineageImpl source start (prior.1 ++ [realize (fromOutput (address source start j prior) parent) default,
        production source (nextChain parent)]) stop := by
    rw [impl_extend source start (prior.1 ++ [parent]) stop, lenX, parentChain, shape]
    exact impl_swap source start prior.1 parent _ _ same stop (by omega)
  have chainsEq : ∀ i, i ≠ j + 1 → chainAt source start (prior.1 ++ [parent]) i =
      chainAt source start (prior.1 ++ [realize (fromOutput (address source start j prior) parent) default,
        production source (nextChain parent)]) i := by
    intro i hi
    refine (chain_extend source start (prior.1 ++ [parent]) i).trans ?_
    rw [lenX, parentChain, shape]
    exact chain_swap source start prior.1 parent _ _ i (by omega)
  rw [implEq]
  simp only [observed, Functor.map_map]
  congr 1
  funext result
  exact event_split _ _ j _ chainsEq (by rw [len] at parentChain; exact parentChain) ok span cands result

/-- Random endpoint: world `j + 2` (cells `0 … j + 1` uniform) is the independent-child game of the same hop. -/
theorem random_endpoint (j stop : Nat) (stopped : j + 1 < stop) :
    game source start other work (j + 2) stop ok span cands =
      privateRandom (sampleCells j) (address source start j)
        (observed source start other work j stop) (okOf j ok span cands) (candsOf j span cands) := by
  simp only [game, sampleCells, privateRandom, RawCtxSelectedParentCandidates.sample, bind_assoc, pure_bind]
  refine bind_congr fun prior => bind_congr fun parent => bind_congr fun child => ?_
  have len : prior.1.length = j := prior.2
  have same : material parent = material (realize (fromOutput (address source start j prior) parent) default) :=
    (congrArg Prod.fst (parts (fromOutput (address source start j prior) parent) default)).symm
  have shape : prior.1 ++ [parent] ++ [child] = prior.1 ++ [parent, child] := by simp
  have parentChain : chainAt source start (prior.1 ++ [parent, child]) (prior.1.length + 1) = nextChain parent :=
    chain_parent source start prior.1 parent [child]
  rw [shape, impl_swap source start prior.1 parent _ child same stop (by omega)]
  simp only [observed, Functor.map_map]
  congr 1
  funext result
  exact event_split _ _ j _ (fun i hi => chain_swap source start prior.1 parent _ child i (by omega))
    (by rw [len] at parentChain; exact parentChain) ok span cands result

omit ok span in
private theorem observed_cands (j stop qCand : Nat)
    (bounded : ∀ cells result, result ∈ support (simulateQ (lineageImpl source start cells stop + other) work) →
      (cands result).length ≤ qCand) (span : Result → Nat) :
    ∀ context output value, value ∈ support (observed source start other work j stop context output) →
      (candsOf j span cands value).length ≤ qCand := by
  intro context output value supported
  simp only [observed, support_map, Set.mem_image] at supported
  obtain ⟨result, member, rfl⟩ := supported
  unfold candsOf
  split_ifs
  · exact bounded _ result member
  · exact Nat.zero_le _

/-- The generic lineage hop over an abstract client: replacing cell `j + 1` (the child of the uniform cell `j`) by an independent uniform cell costs `hopLoss`. -/
theorem hop_bound (hmac : HmacSha512) (correct : SourceFullCorrect source hmac) (j stop : Nat)
    (stopped : j + 1 < stop) (qCand : Nat)
    (bounded : ∀ cells result, result ∈ support (simulateQ (lineageImpl source start cells stop + other) work) →
      (cands result).length ≤ qCand) :
    (game source start other work (j + 1) stop ok span cands).boolDistance
        (game source start other work (j + 2) stop ok span cands) ≤
      hopLoss source hmac start other work ok span cands j stop qCand := by
  rw [actual_endpoint source start other work ok span cands j stop stopped,
    random_endpoint source start other work ok span cands j stop stopped]
  exact core_bound source hmac correct _ _ _ _ _ qCand (observed_cands source start other work cands j stop qCand bounded span)

set_option maxRecDepth 2048 in
/-- Sampling `k` eager cells costs `76 k` uniform byte queries. -/
theorem sampleCells_queries : (k : Nat) → (sampleCells k).IsTotalQueryBound (76 * k)
  | 0 => trivial
  | k + 1 => by
      rw [show 76 * (k + 1) = 76 * k + (76 + 0) by ring]
      exact isTotalQueryBound_bind (sampleCells_queries k) fun prior =>
        isTotalQueryBound_bind (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 76) fun last =>
          show (pure ⟨prior.1 ++ [last], by simp [prior.2]⟩ : ProbComp (Cells (k + 1))).IsTotalQueryBound 0 from trivial

omit ok span cands in
/-- The continuation of hop `j` keeps the client's uniform-call budget for every cell list. -/
theorem observed_queries (j stop qWork : Nat)
    (workBound : ∀ cells, (simulateQ (lineageImpl source start cells stop + other) work).IsTotalQueryBound qWork) :
    ∀ context child, (observed source start other work j stop context child).IsTotalQueryBound qWork :=
  fun _ _ => (isQueryBound_map_iff _ _ _ _ _).mpr (workBound _)

/-- Resource bill of both reductions of hop `j`: two HMAC challenge queries, the uniform calls of the `j + 1` cells and of the client, and at most `qCand` tester evaluations. -/
theorem reduction_resources (j stop qWork qCand : Nat)
    (workBound : ∀ cells, (simulateQ (lineageImpl source start cells stop + other) work).IsTotalQueryBound qWork)
    (bounded : ∀ cells result, result ∈ support (simulateQ (lineageImpl source start cells stop + other) work) →
      (cands result).length ≤ qCand) :
    (∀ forTester,
      let observe := reductionObserver source (observed source start other work j stop)
        (okOf j ok span cands) (candsOf j span cands) forTester
      (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleCells j) (address source start j))
          observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleCells j) (address source start j))
          observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery ((76 * j + 76) + qWork)) ∧
      (∀ context output value, value ∈ support (observed source start other work j stop context output) →
        (RawCtxFullPreimageTester.evaluate output (candsOf j span cands value)).IsTotalQueryBound qCand) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reduction_queries source _ _ _ _ _ (76 * j)
    qWork qCand (sampleCells_queries j) (observed_queries source start other work j stop qWork workBound)
    (observed_cands source start other work cands j stop qCand bounded span)

/-- Resource bill of every challenger world of both reductions of hop `j`. -/
theorem challenger_resources (hmac : HmacSha512) (j stop qWork : Nat)
    (workBound : ∀ cells, (simulateQ (lineageImpl source start cells stop + other) work).IsTotalQueryBound qWork)
    (forTester : Bool) :
    let observe := reductionObserver source (observed source start other work j stop)
      (okOf j ok span cands) (candsOf j span cands) forTester
    let joint := RawCtxSelectedParentSecrecy.joint (sampleCells j) (address source start j)
    (extractRealGame hmac joint (fullExtractReduction hmac .ratchet observe)).IsTotalQueryBound
        ((76 * j + 76) + qWork) ∧
      (extractUniformGame joint (fullExtractReduction hmac .ratchet observe)).IsTotalQueryBound
        ((76 * j + 76) + (64 + qWork)) ∧
      (hmacPrfRealGame hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (64 + ((76 * j + 76) + qWork)) ∧
      (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        ((76 * j + 76) + (64 + (64 + qWork))) ∧
      (RawCtxSelectedParentSecrecy.random (sampleCells j) (address source start j) observe).IsTotalQueryBound
        ((76 * j + 76) + (76 + qWork)) :=
  RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.challenger_queries source hmac _ _ _ _ _ (76 * j)
    qWork (sampleCells_queries j) (observed_queries source start other work j stop qWork workBound) forTester

end endpoints

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Reply' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Reply
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.CellSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.CellSpec
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.cellAt
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Cells' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.Cells
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.event' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.event
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.game
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.observed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.okOf' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.okOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.candsOf' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.candsOf
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.address
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hopLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hopLoss
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_swap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.impl_extend
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.actual_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.actual_endpoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.random_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.random_endpoint
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hop_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hop_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.sampleCells_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.observed_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.observed_queries
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.reduction_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.reduction_resources
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.challenger_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.challenger_resources
