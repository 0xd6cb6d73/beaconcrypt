-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth
/-! Reached first-record source receipts establish actual root-relative birth positions. The initializer's own reached root becomes the private origin; the actual physical record trace derives its post-sequence-one kernel without an inverse key, a caller-supplied KDF reply, or a static writer. The complete callback installation invariant is composed separately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth
open BeaconcryptCore.Refinement
open RawCtxSourceChainHandles RawCtxChainInterpretation
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth)

noncomputable def origins (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) : RatchetChain × RatchetChain :=
  match birth with
  | .server _ _ => (chainOf source id (.initialFirst (.root birth.root)), chainOf source id (.initialSecond (.root birth.root)))
  | .beacon _ _ => (chainOf source id (.initialSecond (.root birth.root)), chainOf source id (.initialFirst (.root birth.root)))

def Positioned (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) : Prop :=
  RawCtxPositionedOwner.Positioned source.crypto (origins source birth).1 (origins source birth).2 birth.kernel

variable {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I}

/-- The actual physical Server first-record source trace establishes both source positions at its own reached registration-root birth. -/
theorem physical_server (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    {sealing : RegistrationNativePlatformRecordTrace.Seal (RegistrationNativePlatformSdkReification.Backend n KemSK × P)}
    {hash : RegistrationNativePlatformRecordTrace.Hash (RegistrationNativePlatformSdkReification.Backend n KemSK × P)}
    {write : RegistrationNativePlatformRecordTrace.Write (RegistrationNativePlatformSdkReification.Backend n KemSK × P)}
    {initial : registration.ServerInitialKdf} {completed : registration.ServerResponseHash}
    {before after : RegistrationNativePlatformSdkReification.Backend n KemSK × P}
    (trace : RegistrationNativePlatformRecordTrace.Trace
      (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
      sealing hash write initial completed before after)
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreement : agreement.ServerAgreement) (application : Slice U8)
    (began : RegistrationAd.ServerAdmission control pin availability agreement application initial) :
    Positioned setup.source (.server initial completed) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadRootBirth.physical_trace
    coins setup codec trace control pin availability agreement application began
  have root : (Birth.server initial completed).root = agreement.root := by
    change (⟨initial.pending.request.input⟩ : RatchetChain) = agreement.root
    rw [RegistrationAd.server_admission_pending control pin availability agreement application initial began]
    rfl
  simpa only [Positioned, origins, Birth.kernel, root] using
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_positioned setup.source
      agreement.root completed.kernel actual

/-- Actual current Beacon source first-record support establishes the complementary root-relative position-one birth, with its completed kernel retained exactly. -/
theorem physical_beacon (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (erased : Std.Array U8 227#usize) (agreed : agreement.BeaconAgreement) (initial : registration.BeaconInitialKdf)
    (began : registration.begin_beacon_completion agreed = .ok initial)
    (completed : registration.CompletedBeacon) (before after : RegistrationNativePlatformSdkReification.Backend n KemSK × P)
    (supported : (.ok (.Ok completed), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKdfSource.records coins setup codec)
        (RegistrationBeaconRecordExecutor.fromInitial initial)).run before)) :
    Positioned setup.source (.beacon initial completed) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadBeaconRootBirth.physical_initial
    coins setup codec erased agreed initial began completed before after supported
  have root : (Birth.beacon initial completed).root = agreed.root :=
    congrArg agreement.BeaconAgreement.root
      (RegistrationNativePlatformPublicAdapterLiveDisclosureBeaconBirth.pending agreed initial began).1
  simpa only [Positioned, origins, Birth.kernel, root] using
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_positioned setup.source
      agreed.root completed.kernel actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.physical_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.physical_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.physical_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.physical_beacon
