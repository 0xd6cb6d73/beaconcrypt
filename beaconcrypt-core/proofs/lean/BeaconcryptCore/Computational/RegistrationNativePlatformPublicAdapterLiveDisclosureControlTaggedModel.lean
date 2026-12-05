-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem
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
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedModel
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator sealing)
attribute [local instance] material platform allocator ed sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup

noncomputable def agreement (sharedTag : RootOutput) (hmac : HmacSha512) :
    letI := originalCrypto sharedTag hmac
    AdapterPublicAgreementPrimitiveModel.Model (m := ProbComp) generator (setup sharedTag hmac) checks view := by
  letI := originalCrypto sharedTag hmac
  exact {
  representation := representation sharedTag hmac
  scalar := scalar sharedTag hmac
  getters := getters sharedTag hmac
  identity := identity sharedTag hmac
  conversion := conversion sharedTag hmac
  hkdf := hkdf sharedTag hmac
  sample := PqxdhJointGapDh.sampleScalar
  generation := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedGeneration.ephemeral sharedTag hmac
  encapsulate := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapsulate sharedTag hmac
  encapView := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapView
  encapGetters := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapGetters sharedTag hmac
  publicParsing := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.publicParsing sharedTag hmac
  encap := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encap sharedTag hmac
  decapsulate := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decapsulate sharedTag
  decapView := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decapView
  cipherParsing := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.cipherParsing sharedTag hmac
  shared := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.sharedView sharedTag hmac
  decap := RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decap sharedTag hmac
  }

/-- Native scalar draws and the ambient KEM law are exactly the additive tagged source. -/
theorem entropy (sharedTag : RootOutput) (hmac : HmacSha512) :
    letI := originalCrypto sharedTag hmac
    AdapterPublicAgreementServerNative.Entropy (agreement sharedTag hmac) := by
  let := originalCrypto sharedTag hmac
  exact ⟨rfl, fun _ => rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedModel.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedModel.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedModel.entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedModel.entropy
