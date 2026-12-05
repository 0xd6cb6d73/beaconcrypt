-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad
/-! The stopped and ghost record handlers of the live forward-secrecy stop normalisation for session coordinate `σ`, on the root/test-instrumented ordinary record model `LiveDisclosureRootRecordModel`.

A read is flagged (`triggered`) when its address is stopped for `σ` (`LiveFsStopRule.stopRequest`, on the current ledger transcript and the KEM roster of the current native state `nativeOf`) and the actual read would return a value. The stopped handler `stopped` answers a flagged read with `none`, leaves the record state unchanged and raises a sticky flag; every other query, including every lower source query, is the original record-model query. The ghost handler `ghost` answers every query exactly as the original handler and raises the same flag. Live reads of the record model are deterministic native-field reads that change only the read history (`read_support`). While the flag is down the two handlers have the same masked result law (`agreement`), both keep a raised flag (`ghost_absorbing`, `stopped_absorbing`, and `violation_persists` for whole programs), the stopped handler never returns a value at a stopped address (`stopped_no_selected_reply`), and erasing the ghost flag gives exactly the original record run (`ghost_erase`). -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler
open PqxdhDeploymentInterface (Budget Entry)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopRule

/-! ### Stopped record model -/

section Record
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec Trace)
variable {budget : Budget}

/-- The native experiment state currently maintained by a record trace (the state read by live reads). -/
noncomputable def nativeOf (trace : Trace (n := n) configuration created credential) : RegistrationNativeExperiment.State n KemSK source :=
  trace.1.1.1.1.1.1.1

/-- A read is flagged when its address is stopped for `σ` in the current state and the actual read would return a value. -/
noncomputable def triggered (σ : Session budget) (before : State (n := n) configuration created credential) (request : Request) : Bool :=
  stopRequest σ before.1.ledger.transcript (roster (nativeOf (n := n) configuration created credential before.2)) request &&
    (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
      (nativeOf (n := n) configuration created credential before.2)).isSome

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

/-- The original record handler with a ghost flag raised at every flagged read; all replies and states are the original ones. -/
noncomputable def ghost (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode) (StateT (State (n := n) configuration created credential × Bool) ProbComp)
  | .inl query => fun before => (fun result => (result.1, result.2, before.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds
        mode (.inl query)).run before.1
  | .inr request => fun before => (fun result => (result.1, result.2, before.2 || triggered (n := n) configuration created credential σ before.1 request)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds
        mode (.inr request)).run before.1

/-- The stopped record handler: a flagged read returns `none`, keeps the state and raises the sticky flag; every other query is the original one. -/
noncomputable def stopped (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode) (StateT (State (n := n) configuration created credential × Bool) ProbComp)
  | .inl query => fun before => (fun result => (result.1, result.2, before.2)) <$>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds
        mode (.inl query)).run before.1
  | .inr request => fun before =>
      if triggered (n := n) configuration created credential σ before.1 request then pure (none, before.1, true)
      else (fun result => (result.1, result.2, before.2)) <$>
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct serverKid bounds
          mode (.inr request)).run before.1


/-- A live read of the record model answers from the current native state and changes only the read history, by one chronological entry. -/
theorem read_support (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (request : Request) (before : State (n := n) configuration created credential)
    (result : Option (Secret source KemSK) × State (n := n) configuration created credential)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created
      credential correct serverKid bounds mode (.inr request)).run before)) :
    result.1 = RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        (nativeOf (n := n) configuration created credential before.2) ∧
      result.2.1 = before.1 ∧ nativeOf (n := n) configuration created credential result.2.2 = nativeOf (n := n) configuration created credential before.2 ∧
      result.2.2.2 = before.2.2 ∧
      (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential result.2.2).observations =
        (RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential before.2).observations ++
          [((RegistrationNativePlatformPublicAdapterLiveFsWitness.history configuration created credential before.2).position, request,
            RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
              (nativeOf (n := n) configuration created credential before.2))] := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation, StateT.run, map_pure, support_pure,
    Set.mem_singleton_iff] at supported
  subst supported
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- While the flag is down, the ghost and the stopped handler have the same masked result law on every query. -/
theorem agreement (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Agreement
      (ghost (n := n) configuration created credential correct σ serverKid bounds mode)
      (stopped (n := n) configuration created credential correct σ serverKid bounds mode) := by
  intro query before down
  cases query with
  | inl query => intro event; rfl
  | inr request =>
    by_cases flagged : triggered (n := n) configuration created credential σ before.1 request = true
    · simp only [ghost, stopped, flagged, ite_true, down, Bool.false_or,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.read,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate,
        RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.readOperation, StateT.run, map_pure,
        RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.mask, ite_true]
      intro event; rfl
    · have quiet : triggered (n := n) configuration created credential σ before.1 request = false := by simpa using flagged
      simp only [ghost, stopped, quiet, Bool.false_eq_true, ite_false, Bool.or_false, StateT.run]
      intro event; rfl

/-- The ghost flag is sticky. -/
theorem ghost_absorbing (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Absorbing (ghost (n := n) configuration created credential correct σ serverKid bounds mode) := by
  intro query before up result supported
  cases query with
  | inl query =>
    simp only [ghost, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, _, rfl⟩ := supported
    exact up
  | inr request =>
    simp only [ghost, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, _, rfl⟩ := supported
    simp [up]

/-- The stop flag is sticky. -/
theorem stopped_absorbing (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) :
    RegistrationNativePlatformPublicAdapterInitialPayloadUntilBad.Absorbing (stopped (n := n) configuration created credential correct σ serverKid bounds mode) := by
  intro query before up result supported
  cases query with
  | inl query =>
    simp only [stopped, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, _, rfl⟩ := supported
    exact up
  | inr request =>
    by_cases flagged : triggered (n := n) configuration created credential σ before.1 request = true
    · simp only [stopped, StateT.run, flagged, ite_true, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      rfl
    · simp only [stopped, StateT.run, flagged, Bool.false_eq_true, ite_false, support_map, Set.mem_image] at supported
      obtain ⟨inner, _, rfl⟩ := supported
      exact up

/-- Once a selected read has been stopped, every later state of the stopped run keeps the flag. -/
theorem violation_persists (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) {A : Type} (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential × Bool) (up : before.2 = true) :
    ∀ result ∈ support ((simulateQ (stopped (n := n) configuration created credential correct σ serverKid bounds mode) work).run before),
      result.2.2 = true :=
  OracleComp.simulateQ_run_preserves_inv_of_query (stopped (n := n) configuration created credential correct σ serverKid bounds mode)
    (fun state : State (n := n) configuration created credential × Bool => state.2 = true)
    (fun query current flagged => stopped_absorbing configuration created credential correct σ serverKid bounds mode query current flagged)
    work before up

/-- The stopped handler never returns a value at an address stopped for `σ`, whether or not the flag is already raised: such a read neither discloses the `σ` KEM secret nor a `σ` token field. -/
theorem stopped_no_selected_reply (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (request : Request) (before : State (n := n) configuration created credential × Bool)
    (selected : stopRequest σ before.1.1.ledger.transcript (roster (nativeOf (n := n) configuration created credential before.1.2)) request = true) :
    ∀ result ∈ support ((stopped (n := n) configuration created credential correct σ serverKid bounds mode (.inr request)).run before),
      result.1 = none := by
  intro result supported
  by_cases flagged : triggered (n := n) configuration created credential σ before.1 request = true
  · simp only [stopped, StateT.run, flagged, ite_true, support_pure, Set.mem_singleton_iff] at supported
    subst supported
    rfl
  · simp only [stopped, StateT.run, flagged, Bool.false_eq_true, ite_false, support_map, Set.mem_image] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    have reply := (read_support configuration created credential correct serverKid bounds mode request before.1 inner reached).1
    simp only [triggered, selected, Bool.true_and] at flagged
    exact reply.trans (Option.not_isSome_iff_eq_none.mp flagged)

/-- Erasing the ghost flag gives exactly the original record run. -/
theorem ghost_erase (σ : Session budget) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) {A : Type} (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (before : State (n := n) configuration created credential × Bool) :
    Prod.map id Prod.fst <$> (simulateQ (ghost (n := n) configuration created credential correct σ serverKid bounds mode) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration created credential correct
        serverKid bounds mode) work).run before.1 := by
  refine OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun query current => ?_) work before
  cases query <;> simp only [ghost, StateT.run, Functor.map_map, Prod.map_apply, id_eq, Prod.mk.eta, id_map']


end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.nativeOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.triggered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.triggered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.ghost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.ghost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.read_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.read_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.ghost_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.ghost_absorbing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped_absorbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped_absorbing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.violation_persists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.violation_persists

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped_no_selected_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.stopped_no_selected_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.ghost_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStopHandler.ghost_erase
