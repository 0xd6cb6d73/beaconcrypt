-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
/-! Individual source DH, conversion, byte-getter and HKDF contracts for the concrete initialized control. The literal toy DH is nonzero and constant; the root HKDF is the same fixed-zero-salt/two-block implementation used by the configured functional source. No source callback or security conclusion is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed cryptography sealing localOperations originalCrypto
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.containers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup

abbrev crypto := RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.crypto
noncomputable abbrev setup := RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup

def checks : PqxdhServerAuthExperiment.Checks := ⟨fun _ => true, fun _ => true, fun _ => true,
  fun _ => true, true, false, fun _ => true⟩

def representation : RegistrationServerRoleBackend.ConvertedIdentity setup where
  converted _ := array 32#usize zero
  bytes _ := array_bytes 32#usize zero

theorem getters : AdapterPublicAgreementFunctional.KeyGetters (m := ProbComp) view where
  secret _ := rfl
  publicKey _ := rfl

theorem identity : AdapterPublicAgreementFunctional.IdentityConversion (m := ProbComp) view representation.converted where
  operation _ := rfl

/-- Literal toy DH always returns its actual nonzero32-byte source result. -/
theorem scalar_reply (secret publicKey : Std.Array U8 32#usize) :
    AdapterPublicAgreementFunctional.scalarReply crypto secret publicKey =
      .Some (array 32#usize (List.Vector.replicate 32 1)) := by
  unfold AdapterPublicAgreementFunctional.scalarReply PqxdhJointGapDh.sourceScalarDh
  change RegistrationAgreementRoot.nativeOption
    (Option.map PqxdhRootTableInitialization.rootArray
      (if PqxdhServerAuthControlWitness.one32 = Pqxdh.zero32 then none else some _)) = _
  rw [ite_eq_right PqxdhServerAuthControlWitness.one32_ne]
  rfl

noncomputable def scalar : AdapterPublicAgreementFunctional.Scalar (m := ProbComp) crypto where
  failure _ _ := ()
  operation secret publicKey := by
    rw [scalar_reply]
    rfl

/-- A typed public key passes the exact original width parser with all bytes preserved. -/
theorem parsed (input : Std.Array U8 32#usize) :
    PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes input) = some input := by
  unfold PqxdhServerAuthExperiment.toWord32
  have width : (PqxdhRefinement.absBytes input).length = 32 := by simp
  rw [dite_eq_left width]
  congr 1
  apply Subtype.ext
  exact congrArg (fun bytes : Slice U8 => bytes.val) (AdapterPublicConcreteCodecs.input_roundtrip input.to_slice)

noncomputable def conversion : AdapterPublicAgreementPublicConversion.Contract (m := ProbComp) crypto view where
  parse input := .Ok input
  conversion _ := .Ok (array 32#usize zero)
  parseNormal input := by
    change (match PqxdhServerAuthExperiment.toWord32 (PqxdhRefinement.absBytes input) with
      | none => RustM.ok (core.result.Result.Err ())
      | some key => RustM.ok (core.result.Result.Ok key)) = .ok (.Ok input)
    rw [parsed]
  parseView _ _ found := by cases found; rfl
  parseRejected _ _ rejected := by cases rejected
  operation _ := rfl
  value _ := by rfl

noncomputable def hkdf : AdapterPublicAgreementHkdf.Contract (m := ProbComp) crypto where
  prk input := PqxdhSecretInputKdf.extract PqxdhHypothesisWitness.toyHmac (PqxdhRefinement.absBytes input)
  extract _ := rfl
  expand input info := by
    apply AdapterPublicWrapperRustT.RustT.ext
    apply congrArg pure
    congr 2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.representation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.getters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.getters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.identity

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.scalar_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.scalar_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.scalar

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.parsed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.parsed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.conversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.conversion

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.hkdf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement.hkdf
