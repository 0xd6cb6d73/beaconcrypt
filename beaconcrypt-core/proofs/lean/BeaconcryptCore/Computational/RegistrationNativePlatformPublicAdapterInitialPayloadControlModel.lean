-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlCollections
/-! The complete concrete primitive agreement model for the initialized eligibility control is assembled exclusively from its individually checked primitive leaves. Native entropy and ambient KEM distributions are unchanged. This insecure fixture supplies no cryptographic security hypothesis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto originalGenerators originalLocal originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup

noncomputable def agreement : AdapterPublicAgreementPrimitiveModel.Model (m := ProbComp) generator setup checks view where
  representation := representation
  scalar := scalar
  getters := getters
  identity := identity
  conversion := conversion
  hkdf := hkdf
  sample := PqxdhJointGapDh.sampleScalar
  generation := RegistrationNativePlatformPublicAdapterInitialPayloadControlGeneration.ephemeral
  encapsulate := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapsulate
  encapView := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapView
  encapGetters := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapGetters
  publicParsing := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.publicParsing
  encap := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encap
  decapsulate := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decapsulate
  decapView := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decapView
  cipherParsing := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.cipherParsing
  shared := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.sharedView
  decap := RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decap

/-- Native scalar draws and the ambient KEM law are the original configured source distributions. -/
theorem entropy : AdapterPublicAgreementServerNative.Entropy agreement := ⟨rfl, fun _ => rfl⟩

@[instance_reducible] def fallback : FrameDispatchFallback.Operations := ⟨fun _ _ _ _ => .fail .panic⟩

attribute [local instance] fallback

def keyView : RegistrationNativePlatformSourceSeal.KeyView := ⟨id, id⟩

/-- The exact source key and nonce conversion succeeds without altering a byte. -/
theorem converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView :=
  ⟨fun bytes => ⟨bytes, rfl, rfl⟩, fun bytes => ⟨bytes, rfl, rfl⟩⟩

/-- The source's primitive sealing preserves its input length. -/
theorem sealLength : RegistrationNativePlatformOrdinarySourceWorld.AeadLength crypto := fun _ _ _ _ => Nat.le_refl _

/-- Successful source opening returns exactly the received body. -/
theorem openLength : RegistrationNativeExtractedReceive.AeadLength crypto := by
  intro key nonce ad ciphertext tag plaintext opened
  exact (Option.some.inj opened).symm ▸ Nat.le_refl _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.entropy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.converted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.converted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.sealLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.sealLength

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.openLength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlModel.openLength
