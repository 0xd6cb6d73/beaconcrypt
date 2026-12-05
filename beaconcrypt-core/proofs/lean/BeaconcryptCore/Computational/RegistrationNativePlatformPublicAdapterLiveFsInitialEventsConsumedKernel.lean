-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxReceiveConsumption
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsBoundary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
/-! A consumed abstract receive index is absent from the actual retained material lookup. The concrete Beacon birth already consumed index zero, which corresponds to wire sequence one. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed
open RawCtxReceiveConsumption
open RawCtxSourceChainHandles RawCtxChainInterpretation

/-- Restrict a consumed history to index zero without changing the represented kernel or its origins. -/
theorem consumed_zero_of_mem (c : Pqxdh.Crypto) (sendOrigin receiveOrigin : RatchetChain)
    (kernel : ConcreteRatchetKernel) (spent : List Nat)
    (invariant : ConsumedRefines c sendOrigin receiveOrigin kernel spent) (present : 0 ∈ spent) :
    ConsumedRefines c sendOrigin receiveOrigin kernel [0] := by
  obtain ⟨send, receive, refined, aligned, consumed, _⟩ := invariant
  refine ⟨send, receive, refined, aligned, ?_, by simp⟩
  intro index member
  have equal : index = 0 := by simpa only [List.mem_singleton] using member
  subst index
  exact consumed 0 present

/-- Absence in the abstract consumed store transfers to the actual total material lookup. -/
theorem consumed_no_seq1 (c : Pqxdh.Crypto) (sendOrigin receiveOrigin : RatchetChain)
    (kernel : ConcreteRatchetKernel)
    (invariant : ConsumedRefines c sendOrigin receiveOrigin kernel [0]) :
    RawCtxProtocolReveals.skippedKey kernel 1#u64 = .None := by
  obtain ⟨send, receive, refined, _, consumed, _⟩ := invariant
  have absent := (consumed 0 (by simp)).2
  have noSequence : (1#u64).val ∉ ratchet.control.cacheSeqs kernel.refined.control.receive_cache := by
    intro member
    have mapped := refined.receiveControl.cache.mem_iff.mp member
    obtain ⟨pair, contained, equal⟩ := List.mem_map.mp mapped
    have zero : pair.1 = 0 := by change pair.1 + 1 = 1 at equal; omega
    have missing := List.lookup_eq_none_iff.mp absent pair contained
    simp only [zero, bne_self_eq_false, Bool.false_eq_true] at missing
  have missing := ratchet.control.lookup_receive_key_of_not_mem kernel.refined.control 1#u64
    refined.receiveControl.wf noSequence
  have actual : refined_receive_key kernel.refined 1#u64 = .ok .None := by
    simp only [refined_receive_key, missing, lift, bind_tc_ok]
  exact RustM.ok.inj ((RawCtxProtocolReveals.skipped_exact kernel 1#u64).symm.trans actual)

/-- The actual post-Finish Beacon constructor has consumed the first Server-to-Beacon message. -/
theorem beacon_birth_consumed (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : RatchetChain) (current : ConcreteRatchetKernel)
    (actual : nativeKernel source id <$>
      RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon root = .ok current) :
    ConsumedRefines source.crypto
      (chainOf source id (.initialSecond (.root root)))
      (chainOf source id (.initialFirst (.root root))) current [0] := by
  rw [← RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_native source root] at actual
  obtain ⟨kernel, constructed, refined, _⟩ := from_counters_reachable
    (RawCtxPositionedOwner.crypto source.crypto)
    (chainOf source id (.initialSecond (.root root)))
    (chainOf source id (.initialFirst (.root root))) 0#u64 1#u64
    (chainOf source id (.initialSecond (.root root)))
    (chainOf source id (.next (.initialFirst (.root root)))) (by rfl) (by rfl)
  have same : kernel = current := RustM.ok.inj (constructed.symm.trans actual)
  subst kernel
  refine ⟨_, _, refined, rfl, ?_, by simp⟩
  intro index member
  have zero : index = 0 := by simpa only [List.mem_singleton] using member
  subst index
  exact ⟨by change 0 < 1; decide, rfl⟩

/-- The completed production fromInitial branch establishes consumed index zero at its actual agreed root. -/
theorem source_birth_consumed {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I}
    (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased : Std.Array U8 227#usize) (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (began : registration.begin_beacon_completion agreed = .ok initial)
    (completed : registration.CompletedBeacon) (before after : RegistrationNativePlatformSdkReification.Backend n KemSK × P)
    (supported : (.ok (.Ok completed), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
        (RegistrationBeaconRecordExecutor.fromInitial initial)).run before)) :
    ConsumedRefines setup.source.crypto
      (chainOf setup.source id (.initialSecond (.root agreed.root)))
      (chainOf setup.source id (.initialFirst (.root agreed.root))) completed.kernel [0] :=
  beacon_birth_consumed setup.source agreed.root completed.kernel
    (RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial
      coins setup codec erased agreed initial began completed before after supported)

#guard_full_output_values source_birth_consumed includes [RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial, beacon_birth_consumed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.consumed_zero_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.consumed_zero_of_mem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.consumed_no_seq1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.consumed_no_seq1

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.beacon_birth_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.beacon_birth_consumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.source_birth_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialEventsConsumed.source_birth_consumed
