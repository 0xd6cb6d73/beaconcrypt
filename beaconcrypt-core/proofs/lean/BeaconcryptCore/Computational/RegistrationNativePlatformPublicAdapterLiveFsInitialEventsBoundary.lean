-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.FullOutputValidationValueGuards

/-! Initial receive kernels have no retained sequence-one slot, and disposed handshake fields refuse direct source reads. These local source boundaries do not assert absence of byte aliases or an invariant for an entire adaptive run. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput)

/-- The concrete constructor initializes an empty guarded receive cache for every counter and chain input. -/
theorem from_counters_no_skipped (sent received : U64) (send receive : ratchet.RatchetChain)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (created : ratchet.concrete.ConcreteRatchetKernel.from_counters sent received send receive = .ok current)
    (sequence : U64) : RawCtxProtocolReveals.skippedKey current sequence = .None := by
  obtain ⟨control, formed, valid, _, _, empty⟩ := ratchet.control.from_counters_valid sent received
  simp only [ratchet.concrete.ConcreteRatchetKernel.from_counters, ratchet.refined.RefinedRatchet.from_counters,
    formed, bind_tc_ok, ratchet.refined.empty_material_slots] at created
  have missing : ratchet.control.lookup_receive_key control sequence = .ok .None :=
    ratchet.control.lookup_receive_key_of_not_mem control sequence valid.capacity
      (by simp [ratchet.control.cacheSeqs, empty])
  have direct : ratchet.refined.refined_receive_key current.refined sequence = .ok .None := by
    rw [← RustM.ok.inj created]
    simp only [ratchet.refined.refined_receive_key, missing, lift, bind_tc_ok]
  exact RustM.ok.inj ((RawCtxProtocolReveals.skipped_exact current sequence).symm.trans direct)

/-- The exact completed source initializer has no skipped slot for sequence one. -/
theorem source_initial_no_seq1 {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I}
    (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased : Std.Array U8 227#usize) (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (began : registration.begin_beacon_completion agreed = .ok initial)
    (completed : registration.CompletedBeacon) (before after : RegistrationNativePlatformSdkReification.Backend n KemSK × P)
    (supported : (.ok (.Ok completed), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
        (RegistrationBeaconRecordExecutor.fromInitial initial)).run before)) :
    RawCtxProtocolReveals.skippedKey completed.kernel 1#u64 = .None := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial
    coins setup codec erased agreed initial began completed before after supported
  have constructed := (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_native setup.source agreed.root).trans actual
  exact from_counters_no_skipped _ _ _ _ completed.kernel constructed 1#u64

section Fields
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type} {source : RegistrationNativeMldsa.Source}

/-- The actual source handshake phase has disposed of its pending private operands. -/
def Closed : beaconcrypt_public_wrapper.beacon.BeaconState → Prop
  | .Established _ _ _ | .Aborted _ => True
  | _ => False

omit platform in
/-- Every disposed Beacon handshake field rejects its source projection. -/
theorem closed_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (state : beaconcrypt_public_wrapper.beacon.BeaconState) (closed : Closed state)
    (field : RegistrationNativePlatformPublicAdapterLiveDisclosure.BeaconField) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.beaconSecret view field state = none := by
  cases state <;> first | exact False.elim closed | (cases field <;> rfl)

/-- Moving the token and reaching a terminal Beacon phase removes precisely the direct handshake read addresses. -/
theorem completion_boundary_fields (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (views : AdapterPublicWrapperStorage.Views) (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P)
    (session owner : Nat) (beacon : beaconcrypt_public_wrapper.beacon.Beacon)
    (found : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects before).beacons owner = some beacon)
    (closed : Closed beacon.state) :
    let objects := RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterStore.move before session)
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.tokenRoot session) objects = none ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.tokenInput session) objects = none ∧
      ∀ field, RegistrationNativePlatformPublicAdapterLiveDisclosure.read view views (.beacon owner field) objects = none := by
  have moved := RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token view views before session
  refine ⟨moved.1, moved.2, ?_⟩
  intro field
  have afterFound : (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
      (RegistrationNativePlatformPublicAdapterStore.move before session)).beacons owner = some beacon := found
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.read, afterFound, Option.bind_some]
  exact closed_fields view beacon.state closed field

end Fields

#guard_full_output_values source_initial_no_seq1 includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial, from_counters_no_skipped]
#guard_full_output_values completion_boundary_fields includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosure.consumed_token, closed_fields]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.from_counters_no_skipped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms from_counters_no_skipped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.source_initial_no_seq1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_initial_no_seq1
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.Closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Closed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.closed_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms closed_fields
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.completion_boundary_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms completion_boundary_fields
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEvents
