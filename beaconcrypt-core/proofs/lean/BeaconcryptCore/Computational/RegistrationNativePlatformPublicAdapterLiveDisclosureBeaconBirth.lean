-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishSourceLogProgram
import BeaconcryptCore.Computational.RawCtxChainInitialization
import BeaconcryptCore.Computational.PqxdhBeaconPhase2Publication
/-! The actual Beacon source first-record boundary retains its same agreement root. Its initial64 callback constructs the complete zero-counter handle kernel at that root, before the implicit sequence-one receive. No independent root is chosen, and no successful Finish or publication is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth
open BeaconcryptCore.Refinement

/-- The actual constructor retains the same agreement and the canonical Beacon initializer at its actual root. -/
theorem pending (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (actual : registration.begin_beacon_completion agreed = .ok initial) :
    initial.agreement = agreed ∧
      initial.pending = PqxdhInitialRatchetComplementarity.beaconPending agreed.root.bytes := by
  have started := (PqxdhBeaconPhase2Publication.initial_request agreed.candidate agreed.root.bytes).1
  have expected : registration.begin_beacon_completion agreed =
      .ok ⟨agreed, PqxdhInitialRatchetComplementarity.beaconPending agreed.root.bytes⟩ := by
    simp only [registration.begin_beacon_completion, RatchetChain.as_bytes, started, bind_tc_ok]
  have same := RustM.ok.inj (expected.symm.trans actual)
  cases same
  exact ⟨rfl, rfl⟩

/-- Before the actual first receive, the source initial64 result is precisely the complete private root/first/next kernel, including zero counters and empty skipped slots. -/
theorem initial_handles (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (actual : registration.begin_beacon_completion agreed = .ok initial) :
    pqxdh.concrete.resume_initial_ratchet_kdf initial.pending
      (RawCtxSourceHkdf.initialResponse source.crypto initial.pending.request) =
      RawCtxSourceChainHandles.nativeKernel source id <$>
        RawCtxChainInitialization.initialHandles true
          (RawCtxSourceChainHandles.Chain.root agreed.root) := by
  rw [(pending agreed initial actual).2]
  simpa only [RawCtxInitializedKdfFamily.initialReply, ite_true,
    PqxdhConcreteSession.initializeBeacon_eq, RawCtxSourceChainHandles.chainOf, id_eq,
    PqxdhInitialRatchetComplementarity.beaconPending] using
    RawCtxChainInitialization.initial_source source id true
      (RawCtxSourceChainHandles.Chain.root agreed.root)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.pending

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.initial_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.initial_handles
