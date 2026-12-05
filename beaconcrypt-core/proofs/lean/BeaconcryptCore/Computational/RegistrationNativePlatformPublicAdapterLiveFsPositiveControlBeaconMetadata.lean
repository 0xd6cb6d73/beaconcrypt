-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBeaconStoreFinish
/-! Actual Beacon local phase/history changes preserve immutable Owner fields. The helper interfaces retain the same full BM results and concrete frontend/driver callbacks discharge their local invariants internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativeOwnerFields (metadata)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK Value : Type}

private def NativeMetadataFrame
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value) : Prop :=
  ∀ owners environment result, result ∈ support ((work.run owners).run environment) →
    result.1.2.map metadata = owners.map metadata

private theorem nativeMetadata_pure (value : Value) :
    NativeMetadataFrame (pure value : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value) := by
  intro owners environment result supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

private theorem nativeMetadata_bind {Next : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (next : Value → RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Next)
    (first : NativeMetadataFrame work) (rest : ∀ value, NativeMetadataFrame (next value)) :
    NativeMetadataFrame (work >>= next) := by
  intro owners environment result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, continued⟩ := supported
  exact (rest actual.1.1 actual.1.2 actual.2 result continued).trans (first owners environment actual called)

private theorem nativeMetadata_lift
    (work : StateT EnvH (OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)) Value) :
    NativeMetadataFrame (StateT.lift work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value) := by
  intro owners environment result supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨actual, _called, same⟩ := supported
  cases same
  rfl

private theorem nativeMetadata_simulate {Query : Type} {spec : OracleSpec Query}
    (implementation : QueryImpl spec (RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State))
    (framed : ∀ query, NativeMetadataFrame (implementation query)) (work : OracleComp spec Value) :
    NativeMetadataFrame (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact nativeMetadata_pure value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact nativeMetadata_bind _ _ (framed query) ih

private theorem nativeMetadata_sample (work : ProbComp Value) :
    NativeMetadataFrame (RegistrationNativeBeaconFrontend.sample
      (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State) work) :=
  nativeMetadata_simulate (fun (query : unifSpec.Domain) => RegistrationNativeBeaconFrontend.effect (.inl query))
    (fun _ => nativeMetadata_lift _) work

private theorem nativeMetadata_phase (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    NativeMetadataFrame (RegistrationNativeBeaconFrontend.updatePhase
      (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := RegistrationServerRoleBackend.State) index phase) := by
  intro owners environment result supported
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure,
    mem_support_pure_iff] at supported
  cases supported
  cases found : owners[index]? with
  | none => rfl
  | some owner =>
    simp only [List.map_set]
    have same : metadata {owner with phase := phase} = metadata owner := rfl
    rw [same]
    have mapped : (owners.map metadata)[index]? = some (metadata owner) := by simp [found]
    obtain ⟨below, selected⟩ := List.getElem?_eq_some_iff.mp mapped
    rw [← selected]
    exact List.set_getElem_self below

private theorem nativeMetadata_authentication {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    NativeMetadataFrame (RegistrationNativeBeaconFrontend.authentication (n := n)
      (Auxiliary := RegistrationServerRoleBackend.State) setup source query) := by
  cases query with
  | hash request => exact nativeMetadata_bind _ _ (nativeMetadata_lift _) (fun _ => nativeMetadata_pure _)
  | mldsa request | ed25519 request => exact nativeMetadata_pure _

private theorem nativeMetadata_record {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    NativeMetadataFrame (RegistrationNativeBeaconFrontend.record (n := n) (mldsaSource := source)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query) := by
  unfold RegistrationNativeBeaconFrontend.record
  apply nativeMetadata_bind _ _ (nativeMetadata_lift _)
  intro _
  cases query
  all_goals first
    | exact nativeMetadata_sample _
    | exact nativeMetadata_bind _ _ (nativeMetadata_lift _) (fun _ => nativeMetadata_pure _)

/-- A local adaptive invariant keeps every immutable Owner coordinate at the same actual BM result; local phases and signing history may change. -/
def OwnerMetadataFrame (cells : QueryImpl CellSpec ProbComp)
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) : Prop :=
  ∀ owners environment before result,
    result ∈ support (simulateQ cells ((((work.run owners).run environment).run before))) →
      result.1.1.2.map metadata = owners.map metadata

/-- Pure local continuations retain the entire ordered metadata list. -/
theorem metadata_pure (cells : QueryImpl CellSpec ProbComp) (value : Value) :
    OwnerMetadataFrame cells (pure value : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) := by
  intro owners environment before result supported
  simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

/-- Adaptive bind composes the same full intermediate tuple, with both metadata laws local to the helper. -/
theorem metadata_bind {Next : Type} (cells : QueryImpl CellSpec ProbComp)
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (next : Value → BM (n := n) (source := source) (P := P) (KemSK := KemSK) Next)
    (first : OwnerMetadataFrame cells work) (rest : ∀ value, OwnerMetadataFrame cells (next value)) :
    OwnerMetadataFrame cells (work >>= next) := by
  intro owners environment before result supported
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨actual, called, continued⟩ := supported
  exact (rest actual.1.1.1 actual.1.1.2 actual.1.2 actual.2 result continued).trans
    (first owners environment before actual called)

/-- Adaptive interpretation preserves the ordered metadata when its actual local callbacks do. -/
theorem metadata_simulate {Query : Type} {spec : OracleSpec Query} (cells : QueryImpl CellSpec ProbComp)
    (implementation : QueryImpl spec (BM (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (framed : ∀ query, OwnerMetadataFrame cells (implementation query)) (work : OracleComp spec Value) :
    OwnerMetadataFrame cells (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact metadata_pure cells value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact metadata_bind cells _ _ (framed query) ih

/-- Arbitrary actual work lifted across the local Owner layer retains that ordered list while changing its own reached environment and persistent state. -/
theorem metadata_lift (cells : QueryImpl CellSpec ProbComp)
    (work : StateT EnvH (OM (n := n) (source := source) (P := P) (KemSK := KemSK)) Value) :
    OwnerMetadataFrame cells (StateT.lift work) := by
  intro owners environment before result supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, simulateQ_map] at supported
  obtain ⟨actual, _called, same⟩ := OracleComp.mem_support_map_peel _ _ supported
  cases same
  rfl

/-- Persistent observed work retains the local immutable Owner fields through both local lifts. -/
theorem metadata_base (cells : QueryImpl CellSpec ProbComp)
    (work : OM (n := n) (source := source) (P := P) (KemSK := KemSK) Value) :
    OwnerMetadataFrame cells (beaconBaseH work) := metadata_lift cells _

private theorem metadata_frontend (cells : QueryImpl CellSpec ProbComp)
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (framed : NativeMetadataFrame work) : OwnerMetadataFrame cells (frontendObservedH (P := P) work quiet) := by
  intro owners environment before result supported
  exact framed owners environment result.1 (frontend_free_supported work quiet owners environment before result cells supported)

/-- Actual current-owner phase publication preserves every saved immutable coordinate. -/
theorem metadata_phase (cells : QueryImpl CellSpec ProbComp) (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    OwnerMetadataFrame cells (beaconPhaseH (n := n) (source := source) (P := P) (KemSK := KemSK) index phase) :=
  metadata_frontend cells _ _ (nativeMetadata_phase index phase)

/-- Every actual Beacon record callback preserves ordered Owner metadata, retaining its actual journal/cache/hash/AEAD effects. -/
theorem metadata_record {I : Type} {base : OracleSpec I} (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRecordPrimitives.Spec.Domain) :
    OwnerMetadataFrame cells (beaconRecordsH (n := n) (source := source) (P := P) setup wire query) :=
  metadata_frontend cells _ _ (nativeMetadata_record setup wire query)

/-- The actual early phase move and all response-authentication callbacks preserve the same ordered immutable metadata. -/
theorem metadata_prepare_prefix {I : Type} {base : OracleSpec I} (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    OwnerMetadataFrame cells (frontendObservedH (n := n) (source := source) (P := P)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted packet)
      (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted packet)) := by
  apply metadata_frontend cells
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
  exact nativeMetadata_bind _ _ (nativeMetadata_phase index (.aborted aborted))
    (fun _ => nativeMetadata_simulate _ (nativeMetadata_authentication setup) _)

/-- Actual rejection keeps every immutable local owner field while retaining the real physical abort effect. -/
theorem metadata_rejected (cells : QueryImpl CellSpec ProbComp)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (reply : Value) :
    OwnerMetadataFrame cells (beaconRejectedH (n := n) (P := P) (KemSK := KemSK) owner reply) := by
  apply metadata_frontend cells
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected RegistrationNativeBeaconFrontend.abort
  exact nativeMetadata_bind _ _
    (nativeMetadata_bind _ _ (nativeMetadata_lift _) (fun _ => nativeMetadata_pure _))
    (fun _ => nativeMetadata_pure _)

/-- Reading the local owner list leaves every stored metadata coordinate unchanged. -/
theorem metadata_get (cells : QueryImpl CellSpec ProbComp) :
    OwnerMetadataFrame cells (get : BM (n := n) (source := source) (P := P) (KemSK := KemSK)
      (RegistrationNativeBeaconFrontend.State source)) := by
  intro owners environment before result supported
  simp only [StateT.run_get, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

/-- Reply maps retain the exact reached local metadata, changing only their reply value. -/
theorem metadata_map {Next : Type} (cells : QueryImpl CellSpec ProbComp) (mapReply : Value → Next)
    (work : BM (n := n) (source := source) (P := P) (KemSK := KemSK) Value)
    (framed : OwnerMetadataFrame cells work) : OwnerMetadataFrame cells (mapReply <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact metadata_bind cells _ _ framed (fun _ => metadata_pure cells _)

/-- Every actual saved-owner driver query retains immutable local metadata while its journal/provider/root and persistent effects remain genuine. -/
theorem metadata_driver {I : Type} {base : OracleSpec I} (cells : QueryImpl CellSpec ProbComp)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain) :
    OwnerMetadataFrame cells (beaconDriverH (n := n) (P := P)
      setup selected pairs publicKey challenge exposed owner oneTime rootIndex query) := by
  cases query with
  | inl query => exact metadata_base cells _
  | inr query =>
    unfold beaconDriverH beaconOldH
    apply metadata_bind cells _ _ (metadata_lift cells _)
    intro _
    exact metadata_base cells _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.OwnerMetadataFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.OwnerMetadataFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_prepare_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_rejected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_driver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.metadata_driver
