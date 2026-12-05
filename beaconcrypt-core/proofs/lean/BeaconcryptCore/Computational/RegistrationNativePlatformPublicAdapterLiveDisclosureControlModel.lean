-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers
/-! The complete concrete primitive agreement model for the initialized eligibility control is assembled exclusively from its individually checked primitive leaves. Native entropy and ambient KEM distributions are unchanged. This insecure fixture supplies no cryptographic security hypothesis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup

noncomputable def agreement (hmac : HmacSha512) :
    letI := originalCrypto hmac
    AdapterPublicAgreementPrimitiveModel.Model (m := ProbComp) generator (setup hmac) checks view := by
  letI := originalCrypto hmac
  exact {
  representation := representation hmac
  scalar := scalar hmac
  getters := getters hmac
  identity := identity hmac
  conversion := conversion hmac
  hkdf := hkdf hmac
  sample := PqxdhJointGapDh.sampleScalar
  generation := RegistrationNativePlatformPublicAdapterLiveDisclosureControlGeneration.ephemeral hmac
  encapsulate := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapsulate hmac
  encapView := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapView
  encapGetters := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapGetters hmac
  publicParsing := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.publicParsing hmac
  encap := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encap hmac
  decapsulate := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decapsulate
  decapView := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decapView
  cipherParsing := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.cipherParsing hmac
  shared := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.sharedView hmac
  decap := RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decap hmac
  }

/-- Native scalar draws and the ambient KEM law are the original configured source distributions. -/
theorem entropy (hmac : HmacSha512) :
    letI := originalCrypto hmac
    AdapterPublicAgreementServerNative.Entropy (agreement hmac) := by
  let := originalCrypto hmac
  exact ⟨rfl, fun _ => rfl⟩

@[instance_reducible] def fallback : FrameDispatchFallback.Operations := ⟨fun _ _ _ _ => .fail .panic⟩

attribute [local instance] fallback

def keyView : RegistrationNativePlatformSourceSeal.KeyView := ⟨id, id⟩

/-- The exact source key and nonce conversion succeeds without altering a byte. -/
theorem converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView :=
  ⟨fun bytes => ⟨bytes, rfl, rfl⟩, fun bytes => ⟨bytes, rfl, rfl⟩⟩

/-- The source's primitive sealing preserves its input length. -/
theorem sealLength (hmac : HmacSha512) : RegistrationNativePlatformOrdinarySourceWorld.AeadLength (crypto hmac) := fun _ _ _ _ => Nat.le_refl _

/-- Successful source opening returns exactly the received body. -/
theorem openLength (hmac : HmacSha512) : RegistrationNativeExtractedReceive.AeadLength (crypto hmac) := by
  intro key nonce ad ciphertext tag plaintext opened
  exact (Option.some.inj opened).symm ▸ Nat.le_refl _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.entropy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.converted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.converted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.sealLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.sealLength

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.openLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.openLength
