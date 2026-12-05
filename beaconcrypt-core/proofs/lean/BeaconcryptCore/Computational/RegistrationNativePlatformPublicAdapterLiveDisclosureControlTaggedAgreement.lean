-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
/-! Unchanged native conversion, DH and HKDF contracts are reconstructed under the additive tagged-KEM dictionary. Only the two KEM operation fields differ; no old complete-source or security result is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (originalCrypto representation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (crypto checks parsed scalar_reply)
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open PqxdhServerAuthWitnessDh
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed

variable (sharedTag : RootOutput) (hmac : HmacSha512)

theorem getters : AdapterPublicAgreementFunctional.KeyGetters (m := ProbComp) (crypto := originalCrypto sharedTag hmac) view := by
  let := originalCrypto sharedTag hmac
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem identity : AdapterPublicAgreementFunctional.IdentityConversion (m := ProbComp) (crypto := originalCrypto sharedTag hmac) view
    (representation sharedTag hmac).converted := by
  let := originalCrypto sharedTag hmac
  exact ⟨fun _ => rfl⟩

noncomputable def scalar : AdapterPublicAgreementFunctional.Scalar (m := ProbComp) (crypto := originalCrypto sharedTag hmac) (crypto hmac) := by
  letI := originalCrypto sharedTag hmac
  refine ⟨fun _ _ => (), ?_⟩
  intro secret publicKey
  rw [scalar_reply hmac]
  rfl

noncomputable def conversion : AdapterPublicAgreementPublicConversion.Contract (m := ProbComp) (crypto := originalCrypto sharedTag hmac) (crypto hmac) view := by
  letI := originalCrypto sharedTag hmac
  exact {
  parse input := .Ok input
  conversion input := .Ok input
  parseNormal input := by
    change (match PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes input) with
      | none => RustM.ok (core.result.Result.Err ())
      | some key => RustM.ok (core.result.Result.Ok key)) = .ok (.Ok input)
    rw [parsed]
  parseView _ _ found := by cases found; rfl
  parseRejected _ _ rejected := by cases rejected
  operation _ := rfl
  value input := by
    change .ok (.Some input) = RustM.ok (RegistrationPublicConversion.convert (crypto hmac) input)
    congr 1
    unfold RegistrationPublicConversion.convert
    change core.option.Option.Some input = (match PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes input) with
      | none => core.option.Option.None
      | some key => core.option.Option.Some key)
    rw [parsed]
  }

noncomputable def hkdf : AdapterPublicAgreementHkdf.Contract (m := ProbComp) (crypto := originalCrypto sharedTag hmac) (crypto hmac) := by
  letI := originalCrypto sharedTag hmac
  exact {
  prk input := PqxdhSecretInputKdf.extract hmac (PqxdhRefinement.absBytes input)
  extract _ := rfl
  expand input info := by
    apply AdapterPublicWrapperRustT.RustT.ext
    apply congrArg pure
    congr 2
  }

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.getters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.getters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.scalar

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.conversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.conversion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.hkdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement.hkdf
