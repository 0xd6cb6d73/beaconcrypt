-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
/-! The exact whole ordinal-indexed archival source reaches a consistent private root table using the existing correlated Extract and ordinary HMAC Expand reductions. Full KEM preparation, current native callbacks, normalized reveal and adaptive post services remain in the constructed client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (checks : Checks)
abbrev Client := RegistrationNativeKemServerState.State n source
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (Client (n := n) (source := source) × P) ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (book : Book) (past : Archive)


open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
open PqxdhCorrelatedExpand (RootSpec rootCoins)

noncomputable def service (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat) :
    QueryImpl (Spec (n := n) (source := source)) (StateT (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) (OracleComp RootSpec)) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family setup ordinary selected pairs publicKey challenge (exposed selectedAccept query))
    (word setup checks query)

/-- The full indexed source operation factors exactly to the existing Extract family without changing its operational/private state. -/
theorem query_compile (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (query : (Spec (n := n) (source := source)).Domain) (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      ((service setup checks ordinary selected pairs publicKey challenge selectedAccept query).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.family setup checks ordinary selected pairs publicKey challenge selectedAccept query).run before :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_compile setup ordinary selected pairs publicKey challenge (exposed selectedAccept query) _ before

/-- Every adaptive indexed archival continuation and the same full private root history are retained before ordinary Expand interpretation. -/
theorem program_compile (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (work : OracleComp (Spec (n := n) (source := source)) Value) (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      ((simulateQ (service setup checks ordinary selected pairs publicKey challenge selectedAccept) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.family setup checks ordinary selected pairs publicKey challenge selectedAccept) work).run before :=
  simulateQ_StateT_compose (service setup checks ordinary selected pairs publicKey challenge selectedAccept) (PqxdhCorrelatedExpand.compile setup.hmac)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.family setup checks ordinary selected pairs publicKey challenge selectedAccept)
    (query_compile setup checks ordinary selected pairs publicKey challenge selectedAccept) work before

noncomputable def client (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : OracleComp RootSpec Bool := do
  let prepared ← rootCoins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create selected)
  let before ← rootCoins (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
    (RegistrationNativeKemServerState.project initial.state, previous)))
  Prod.fst <$> (simulateQ (service setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created before.1.1 past
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public))).run before

/-- The whole actual KEM-preparing archival reduction is exactly the root-valued client compiled to the existing correlated Extract family. -/
theorem client_compile (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) =
      RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected := by
  simp only [client, RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client,
    RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client, simulateQ_bind, PqxdhCorrelatedExpand.compile_coins,
    simulateQ_map, program_compile]


/-- The complete indexed root service derives its zero/one honest-root allowance from the actual source callback AST. -/
theorem query_roots (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (query : (Spec (n := n) (source := source)).Domain) (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((service setup checks ordinary selected pairs publicKey challenge selectedAccept query).run before).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot
      (if RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.Counted (n := n) (source := source) query then 1 else 0) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_roots setup ordinary selected pairs publicKey challenge (exposed selectedAccept query) _ _
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.word_roots (n := n) (source := source) (E := E) setup checks query) before

/-- The actual indexed root client keeps its source call allowance through arbitrary adaptive continuations and mutable private state. -/
theorem program_roots (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (selectedAccept : Nat)
    (work : OracleComp (Spec (n := n) (source := source)) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.Counted (n := n) (source := source)) cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((simulateQ (service setup checks ordinary selected pairs publicKey challenge selectedAccept) work).run before).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_roots setup checks ordinary selected pairs publicKey challenge selectedAccept query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_roots setup checks ordinary selected pairs publicKey challenge selectedAccept query state) before

/-- Full actual KEM preparation, original capture, normalized reveal and adaptive post service add no private root beyond the first source phase. -/
theorem client_roots (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) (cap : Nat)
    (bounded : (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial).IsTotalQueryBound cap) :
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _)
  intro prepared _
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _)
  intro before _
  apply (isQueryBoundP_map_iff _ _ _).2
  exact program_roots setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val _ cap
    (RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.program_counted initial.created before.1.1 past
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public) cap bounded) before

/-- The actual consistent random Extract-family observation is exactly the root-valued source with real cached Expand; private PRKs are projected without an injectivity assumption. -/
theorem expanded_source (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    PqxdhCorrelatedExtractFamily.randomGame
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) =
      PqxdhCorrelatedExpand.expandedGame setup.hmac (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) := by
  rw [← client_compile setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected,
    PqxdhCorrelatedExpand.expandedGame_eq]


/-- The exact actual-source archival observation reaches one consistent private uniform-root table through explicit ordinary KEM, unconditional correctness, correlated Extract and ordered ordinary HMAC Expand terms. All original Accept/private-creation coordinates and complete later observation remain in the constructed clients. -/
theorem source_uniform_bound (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) (cap : Nat)
    (roots : (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial).IsTotalQueryBound cap) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after previous book past initial).boolDistance
      (PqxdhCorrelatedExpandHybrid.uniformGame (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected)) ≤
      RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.loss setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
        bounds mode first after budget previous book past initial selectedAccept selected +
      PqxdhCorrelatedExtractFamily.advantage setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) +
      ∑ index ∈ Finset.range cap,
        (PqxdhSecretInputKdf.hmacPrfRealGame setup.hmac (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) index)).boolDistance
        (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) index)) := by
  have initialHop := RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.source_bound setup checks ordinary bounds mode first after budget previous book past
    functional correct initial bounded selectedAccept selected
  rw [expanded_source setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected] at initialHop
  have expandHop := PqxdhCorrelatedExpandHybrid.expanded_uniform_bound setup.hmac
    (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) cap
    (client_roots setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected cap roots)
  exact (ProbComp.boolDistance_triangle _ _ _).trans (add_le_add initialHop expandHop)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.query_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.query_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.program_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.program_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.query_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.query_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.program_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.program_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.expanded_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.expanded_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.source_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.source_uniform_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand
