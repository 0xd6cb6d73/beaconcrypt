-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication
/-! Checked Ed parsing and attached opening retain their exact source behavior in the variable-DH control family. The deliberately insecure checked verifier is unchanged; no authentication-security hypothesis is asserted. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
attribute [local instance] material platform allocator ed

noncomputable def functional (hmac : PqxdhSecretInputKdf.HmacSha512) :
    RegistrationNativePlatformAuthentication.EdFunctional
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac) where
  parse := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.parsed
  publicKey := id
  parseRun := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional.parseRun
  parseKey := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional.parseKey
  parseError := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional.parseError
  verifyRun := RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.functional.verifyRun

def pins : RegistrationNativePlatformPublicAdapterPinParsing.EdContract view :=
  RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication.pins

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.functional
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.pins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAuthentication.pins
