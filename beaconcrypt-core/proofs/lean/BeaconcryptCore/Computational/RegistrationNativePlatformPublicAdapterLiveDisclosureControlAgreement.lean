-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
/-! Literal conversion, DH and HKDF source contracts for the variable-DH live-disclosure control. Native objects retain their sampled seed/scalar; the source and native leaves agree for arbitrary supplied HMAC. No complete method-success or security premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhServerAuthWitnessDh
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed

variable (hmac : HmacSha512)

noncomputable abbrev crypto := RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto hmac
noncomputable abbrev setup := RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup hmac

def checks : PqxdhServerAuthExperiment.Checks := RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.checks

noncomputable def representation : RegistrationServerRoleBackend.ConvertedIdentity (setup hmac) where
  converted seed := array 32#usize seed
  bytes seed := by
    rw [array_bytes]
    change seed.toList = (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.converted
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret seed).toList).toList
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.secret_converted]

theorem getters : AdapterPublicAgreementFunctional.KeyGetters (m := ProbComp) (crypto := originalCrypto hmac) view := by
  let := originalCrypto hmac
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem identity : AdapterPublicAgreementFunctional.IdentityConversion (m := ProbComp) (crypto := originalCrypto hmac) view
    (representation hmac).converted := by
  let := originalCrypto hmac
  exact ⟨fun _ => rfl⟩

/-- Every native scalar request returns its actual nonconstant source DH word. -/
theorem scalar_reply (secret publicKey : Std.Array U8 32#usize) :
    AdapterPublicAgreementFunctional.scalarReply (crypto hmac) secret publicKey =
      .Some (scalarValue secret.to_slice publicKey.to_slice) := by
  unfold AdapterPublicAgreementFunctional.scalarReply PqxdhJointGapDh.sourceScalarDh
  change RegistrationAgreementRoot.nativeOption (Option.map PqxdhRootTableInitialization.rootArray
    (if rawAgreement (PqxdhRefinement.absBytes secret) (PqxdhRefinement.absBytes publicKey) = Pqxdh.zero32
      then none else some _)) = _
  rw [ite_eq_right (raw_nonzero _ _)]
  rfl

noncomputable def scalar : AdapterPublicAgreementFunctional.Scalar (m := ProbComp) (crypto := originalCrypto hmac) (crypto hmac) := by
  letI := originalCrypto hmac
  refine ⟨fun _ _ => (), ?_⟩
  intro secret publicKey
  rw [scalar_reply]
  rfl

theorem parsed (input : Std.Array U8 32#usize) :
    PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes input) = some input :=
  RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.parsed input

noncomputable def conversion : AdapterPublicAgreementPublicConversion.Contract (m := ProbComp) (crypto := originalCrypto hmac) (crypto hmac) view := by
  letI := originalCrypto hmac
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

noncomputable def hkdf : AdapterPublicAgreementHkdf.Contract (m := ProbComp) (crypto := originalCrypto hmac) (crypto hmac) := by
  letI := originalCrypto hmac
  exact {
  prk input := PqxdhSecretInputKdf.extract hmac (PqxdhRefinement.absBytes input)
  extract _ := rfl
  expand input info := by
    apply AdapterPublicWrapperRustT.RustT.ext
    apply congrArg pure
    congr 2
  }

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.representation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.getters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.getters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.scalar_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.scalar_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.scalar

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.conversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.conversion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.hkdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.hkdf
