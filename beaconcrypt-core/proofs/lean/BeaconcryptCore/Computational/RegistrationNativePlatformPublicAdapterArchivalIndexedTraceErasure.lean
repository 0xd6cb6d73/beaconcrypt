-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds
/-! The complete actual ordinal-indexed archival client omits its private historical root snapshots. Each callback retains its original selected/ordinary encapsulation mode, full Native/platform/Early state and arbitrary root interpreter. This projection does not erase current native kernels or establish earlier-parent secrecy. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure
open PqxdhKemIndCca
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure (State project)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
open PqxdhCorrelatedExpand (RootSpec rootCoins)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (checks : Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
  (challenge : MlKem768Ciphertext) (selectedAccept : Nat)

noncomputable def service : QueryImpl (Spec (n := n) (source := source))
    (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) (OracleComp RootSpec)) := fun query =>
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.family setup ambient selected pairs publicKey challenge
    (exposed selectedAccept query)) (word setup checks query)

/-- Each actual ordinal-indexed callback preserves its literal source mode and complete state while erasing only historical snapshots. -/
theorem query (query : (Spec (n := n) (source := source)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept query).run before =
      (service setup checks ambient selected pairs publicKey challenge selectedAccept query).run (project before) :=
  RegistrationNativePlatformPublicAdapterArchivalWordTraceErasure.program setup ambient selected pairs publicKey challenge
    (exposed selectedAccept query) (word setup checks query) before

/-- The complete adaptive indexed source retains every current Native/platform/Early result and all original Accept coordinates without historical root snapshots. -/
theorem program (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before =
      (simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project
    (query setup checks ambient selected pairs publicKey challenge selectedAccept) work before

/-- Every lawful real or stateful uniform-root implementation preserves the same full indexed source projection. -/
theorem interpreted {m : Type → Type} [Monad m] [LawfulMonad m] (rootImpl : QueryImpl RootSpec m)
    (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$> simulateQ rootImpl
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before) =
      simulateQ rootImpl ((simulateQ (service setup checks ambient selected pairs publicKey challenge selectedAccept) work).run (project before)) := by
  rw [← simulateQ_map, program]

def cold (native : Native (n := n) (source := source) (P := P)) : State (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (native, (RegistrationNativeSecretWordKemPool.empty, none))

variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (past : Archive)

noncomputable def client (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : OracleComp RootSpec Bool := do
  let prepared ← rootCoins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create selected)
  let before ← rootCoins (pure (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project initial.state, previous)))
  Prod.fst <$> (simulateQ (service setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created before.1.1 past
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public))).run before

/-- The literal entire prepared archival root client, including every original ordinal, normalized reveal and post continuation, has an exactly equal executable client with no historical snapshot coordinate. -/
theorem client_eq (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected =
      client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected := by
  simp only [client, RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.client,
    rootCoins, OracleComp.liftComp_pure, pure_bind]
  apply bind_congr
  intro prepared
  have same := congrArg (Functor.map Prod.fst)
    (program setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
        (RegistrationNativeKemServerState.project initial.state) past
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public))
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
        (RegistrationNativeKemServerState.project initial.state, previous)))
  simpa only [Functor.map_map, Prod.map_def, id_eq, project, cold,
    RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold] using same

/-- Exact free-program equality retains the original source-derived Accept-plus-Finish root allowance for the actual trace-free archival client. -/
theorem public_roots (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot (budget.accept + budget.finish) := by
  rw [← client_eq]
  exact RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.public_client_roots setup checks ambient bounds mode first after budget previous past
    initial bounded selectedAccept selected

/-- The actual initialized archival source reaches the trace-free consistent uniform-root client with the same ordinary-KEM, correctness, correlated Extract and source-budgeted ordinary HMAC terms. Current Native values remain private operational data, so this is not yet a safe earlier-parent FullObserver. -/
theorem source_uniform_bound
    (book : RegistrationNativePlatformPublicAdapterArchivalRootService.State)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after previous book past initial).boolDistance
      (PqxdhCorrelatedExpandHybrid.uniformGame (client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected)) ≤
      RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.loss setup checks ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
        bounds mode first after budget previous book past initial selectedAccept selected +
      PqxdhCorrelatedExtractFamily.advantage setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected) +
      ∑ index ∈ Finset.range (budget.accept + budget.finish),
        (PqxdhSecretInputKdf.hmacPrfRealGame setup.hmac (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected) index)).boolDistance
        (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
          (client setup checks ambient bounds mode first after budget previous past initial selectedAccept selected) index)) := by
  simpa only [client_eq] using
    RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.source_uniform_bound setup checks ambient bounds mode first after budget previous book past
      functional correct initial bounded selectedAccept selected

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.interpreted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.client_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.client_eq

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.public_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.public_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.source_uniform_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedTraceErasure.source_uniform_bound
