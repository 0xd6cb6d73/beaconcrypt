-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersFront

/-! Every concrete source frontend phase used by archival Finish preserves the immutable World owner indices and emits no owner-append request, including authentication, record opening, abort and installation failures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativeBeaconFrontend (M Owner Trusted)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (Frontend)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK Auxiliary α ι : Type} {base : OracleSpec ι}

private theorem frozen_simulate {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (OracleComp (PqxdhRecordLiftInterface.EnvEffects n)))
    (steps : ∀ query, (impl query).AllQueriesSatisfy Frozen) (work : OracleComp spec α) :
    (simulateQ impl work).AllQueriesSatisfy Frozen := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind (steps query) ih

private theorem primFwd_frozen (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : RawCtxSourceOpen.NativeSpec.Domain) :
    (PqxdhDeploymentEnvironment.primFwd (n := n) source.crypto source query).AllQueriesSatisfy Frozen := by
  rcases query with request | (bytes | input)
  · exact allQueriesSatisfy_pure _ _
  · exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr rfl)
  · exact allQueriesSatisfy_pure _ _

private theorem sharedCompiler_frozen (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : MldsaSharedNative.Spec.Domain) :
    (RegistrationBoundSourceCompiler.sharedCompiler (n := n) source writer query).AllQueriesSatisfy Frozen := by
  rcases query with bytes | request
  · exact (allQueriesSatisfy_query_iff _ _).mpr rfl
  · rw [RegistrationBoundSourceCompiler.sharedCompiler, PqxdhDeploymentEnvironment.sharedFwd, QueryImpl.apply_compose]
    exact frozen_simulate _ (primFwd_frozen source) _

private theorem rawCompiler_frozen (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawSealBridge.Spec.Domain) :
    (RegistrationBoundSourceCompiler.rawCompiler (n := n) source writer query).AllQueriesSatisfy Frozen := by
  rw [RegistrationBoundSourceCompiler.rawCompiler, QueryImpl.apply_compose]
  exact frozen_simulate _ (sharedCompiler_frozen source writer) _

private theorem record_read_frozen (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    (RegistrationBeaconRecordSourceProgram.read (n := n) source writer query).AllQueriesSatisfy Frozen := by
  rw [RegistrationBeaconRecordSourceProgram.read, QueryImpl.apply_compose]
  exact frozen_simulate _ (rawCompiler_frozen source writer) _

/-- Lifting actual nonallocating World effects into the source frontend preserves owner indices. -/
theorem front_worldLift (work : OracleComp (PqxdhRecordLiftInterface.EnvEffects n) α) (frozen : work.AllQueriesSatisfy Frozen) :
    FrontKeeps (RegistrationBeaconChargedNative.lift work : M n KemSK mlSource Auxiliary α) := by
  apply front_lift
  intro env
  simp only [StateT.run_lift, bind_pure_comp]
  apply RegistrationNativeHiddenAllocationCore.mapped
  exact RegistrationNativeHiddenAllocationCore.simulation
    RegistrationBeaconReferenceNativeRecord.environment Frozen SourceFrozen
    (fun query allowed => (allQueriesSatisfy_query_iff _ _).mpr allowed) work frozen

/-- The source abort advances an existing owner's phase and never changes the owner roster. -/
theorem front_abort (owner : Owner mlSource) :
    FrontKeeps (RegistrationNativeBeaconFrontend.abort owner : M n KemSK mlSource Auxiliary Unit) := by
  unfold RegistrationNativeBeaconFrontend.abort
  exact front_bind _ _ (front_effect _ rfl) (fun _ => front_pure _)

/-- Every source response-authentication leaf preserves the owner roster and uses only a nonallocating hash effect. -/
theorem front_authentication (setup : PqxdhServerAuthExperiment.Setup base KemSK) (query : RegistrationAuthenticationExecutor.Spec.Domain) :
    FrontKeeps (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup mlSource query) := by
  cases query with
  | hash request =>
    exact front_bind _ _ (front_effect _ rfl) (fun _ => front_pure _)
  | mldsa request | ed25519 request => exact front_pure _

/-- The actual moved-InitSent authentication prefix preserves every immutable World index. -/
theorem front_prepare (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    FrontKeeps (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
      (n := n) (source := mlSource) (Auxiliary := Auxiliary) setup index pending aborted packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare
  exact front_bind _ _ (front_phase index _) (fun _ => front_simulate _ (front_authentication setup) _)

/-- Every literal rejected-prefix result retains source owner indices. -/
theorem front_rejected (owner : Owner mlSource) (reply : α) :
    FrontKeeps (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner reply : M n KemSK mlSource Auxiliary α) :=
  front_bind _ _ (front_abort owner) (fun _ => front_pure _)

/-- Each actual charged record read preserves owners and emits only its original nonallocating effects. -/
theorem front_record_read (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    FrontKeeps (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := Auxiliary) setup wire query) := by
  unfold RegistrationBeaconChargedNative.read RegistrationBeaconChargedNative.charge
  exact front_bind _ _ (front_env _) (fun _ => front_worldLift _ (record_read_frozen setup.source wire.frameWrite query))

/-- The complete output-fed first-record controller preserves the source owner-index roster on every opening result. -/
theorem front_opening (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output) :
    FrontKeeps (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
      (n := n) (mlSource := mlSource) setup wire agreed output) := by
  have opened : FrontKeeps (simulateQ (RegistrationBeaconChargedSource.primitive
      (RegistrationBeaconChargedNative.read (n := n) (source := mlSource) (Auxiliary := RegistrationServerRoleBackend.State) setup wire))
      (RegistrationBeaconSeed.program setup.source agreed output)) := by
    apply front_simulate
    intro query
    rw [RegistrationBeaconChargedSource.primitive, QueryImpl.apply_compose]
    exact front_simulate _ (front_record_read setup wire) _
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
  apply front_bind _ _ (front_env _)
  intro first
  dsimp only
  split
  · exact front_bind _ _ (front_env _) (fun _ => opened)
  · exact opened

/-- Actual installation updates only an existing source phase; refusal aborts without an append request. -/
theorem front_install (index : Nat) (owner : Owner mlSource) (completed : registration.CompletedBeacon) :
    FrontKeeps (RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index owner completed) := by
  rw [RegistrationNativePlatformBeaconFinish.install_exact]
  let shell : PqxdhRecordLiftInterface.BeaconShell :=
    ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
  apply front_bind _ _ (front_effect (.inr (.installBeacon owner.worldOwner shell (.known completed.kernel))) rfl)
  intro installed
  split
  · exact front_bind _ _ (front_phase index _) (fun _ => front_pure _)
  · exact front_bind _ _ (front_abort owner) (fun _ => front_pure _)

/-- All source settlement outcomes preserve immutable World owner indices. -/
theorem front_settle (index : Nat) (owner : Owner mlSource) (opened : RustM RegistrationBeaconRecordExecutor.Result) :
    FrontKeeps (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle (n := n) (KemSK := KemSK) index owner opened) := by
  cases opened with
  | fail error | div => exact front_bind _ _ (front_abort owner) (fun _ => front_pure _)
  | ok result =>
    cases result with
    | Err error => exact front_bind _ _ (front_abort owner) (fun _ => front_pure _)
    | Ok established => exact front_install index owner established

/-- Every actual Finish post branch preserves source owner indices and has zero World-owner allocation footprint. -/
theorem front_entryAfter (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (output : Option PqxdhServerAuthKeySchedule.Output) :
    FrontKeeps (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.entryAfter
      (n := n) (KemSK := KemSK) setup wire index owner ready output) := by
  cases ready with
  | fail error | div => exact front_bind _ _ (front_abort owner) (fun _ => front_pure _)
  | ok value =>
    cases value with
    | none => cases output <;> exact front_bind _ _ (front_abort owner) (fun _ => front_pure _)
    | some ready =>
      cases output with
      | none => exact front_bind _ _ (front_abort owner) (fun _ => front_pure _)
      | some output => exact front_bind _ _ (front_opening setup wire _ output) (front_settle index owner)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_worldLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_worldLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_abort' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_abort

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_prepare' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_prepare

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_rejected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_record_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_record_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_settle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_settle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_entryAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_entryAfter
