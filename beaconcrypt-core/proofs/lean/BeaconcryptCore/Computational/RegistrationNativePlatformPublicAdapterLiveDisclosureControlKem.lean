-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
/-! Complete individual KEM parsing, byte representation and sampling contracts for the source control. Functional decapsulation is the exact original always-successful toy KEM, with all original ambient interpretation retained. This is a concrete insecure fixture, not an IND-CCA hypothesis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement
open AdapterPublicWrapperRustT (RustT)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator parsedVector shared)
attribute [local instance] material platform allocator ed
variable (hmac : HmacSha512)

/-- The source KEM parser preserves its exact fixed-width input. -/
theorem parsed_vector (width : Usize) (input : Std.Array U8 width) :
    parsedVector width input.to_slice = .Ok (vector width input) := by
  simp only [parsedVector, parse_array]

def encapView : AdapterPublicAgreementKemEncapsulation.Views := ⟨array 1088#usize, array 32#usize⟩
theorem encapGetters : AdapterPublicAgreementKemEncapsulation.Getters (m := ProbComp) (crypto := originalCrypto hmac) encapView := by
  let := originalCrypto hmac
  exact ⟨fun _ => rfl, fun _ => rfl⟩

noncomputable def publicParsing : AdapterPublicAgreementKemEncapsulation.PublicKey (m := ProbComp) (crypto := originalCrypto hmac) view
    (fun input => checks.kemKey (RegistrationRootInput.pqKey input)) := by
  letI := originalCrypto hmac
  exact {
  parse input := .Ok (RegistrationRootInput.pqKey input)
  operation input := by
    change (⟨pure (.ok (parsedVector 1184#usize input.to_slice))⟩ : RustT ProbComp _) = _
    rw [parsed_vector]
    rfl
  exactBytes _ _ parsed := by cases parsed; rfl
  admission input := ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩

  }

noncomputable def encapsulate : PqxdhKemIndCca.MlKem768PublicKey → ProbComp
    (AdapterPublicAgreementFields.CipherArray × AdapterPublicAgreementFields.Array32) :=
  AdapterPublicAgreementServerNative.encapsulation (setup hmac)

noncomputable def encap : AdapterPublicAgreementKemEncapsulation.Contract (crypto := originalCrypto hmac) generator view encapView (encapsulate hmac) := by
  letI := originalCrypto hmac
  exact {
  realize _ bytes rng := (vector 1088#usize bytes.1, vector 32#usize bytes.2, rng)
  ciphertextView _ bytes _ := array_vector _ bytes.1
  sharedView _ bytes _ := array_vector _ bytes.2
  operation key rng := by
    simp only [encapsulate, AdapterPublicAgreementServerNative.encapsulation, setup,
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup,
      PqxdhHypothesisWitness.toyKem, simulateQ_pure, map_pure, RustT.lift_pure]
    rfl

  }

def decapView : AdapterPublicAgreementKemDecapsulation.Views := ⟨array 1088#usize, array 32#usize⟩
noncomputable def sharedView : AdapterPublicAgreementKemDecapsulation.Shared (m := ProbComp) (crypto := originalCrypto hmac) decapView := by
  letI := originalCrypto hmac
  exact {
  realize := vector 32#usize
  exactBytes := array_vector 32#usize
  getter _ := rfl

  }

noncomputable def cipherParsing : AdapterPublicAgreementKemDecapsulation.Ciphertext (m := ProbComp) (crypto := originalCrypto hmac) decapView := by
  letI := originalCrypto hmac
  exact {
  parse := vector 1088#usize
  operation input := by
    change (⟨pure (.ok (parsedVector 1088#usize input.to_slice))⟩ : RustT ProbComp _) = _
    rw [parsed_vector]
    rfl
  exactBytes := array_vector 1088#usize

  }

noncomputable def decapsulate (_ : AdapterPublicAgreementFields.CipherArray) (_ : Unit) :
    ProbComp (core.option.Option AdapterPublicAgreementFields.Array32) := pure (.Some (array 32#usize shared))

noncomputable def decap : AdapterPublicAgreementKemDecapsulation.Contract (m := ProbComp) (crypto := originalCrypto hmac) view decapView (sharedView hmac) decapsulate := by
  letI := originalCrypto hmac
  exact {
  failure _ _ := ()
  operation _ _ := by simp only [decapsulate, map_pure, RustT.lift_pure]; rfl

  }

/-- The fixture uses the actual configured source's ambient KEM decapsulation distribution. -/
theorem aligned : RegistrationNativePlatformSdkFinishDecapsulation.Aligned (setup hmac) decapsulate := by
  intro ciphertext secret
  simp only [setup, RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.setup,
    PqxdhHypothesisWitness.toyKem, simulateQ_pure, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.parsed_vector' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.parsed_vector
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapGetters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapGetters
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.publicParsing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.publicParsing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encapsulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.encap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decapView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.sharedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.sharedView
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.cipherParsing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.cipherParsing
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decapsulate
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.decap
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlKem.aligned
