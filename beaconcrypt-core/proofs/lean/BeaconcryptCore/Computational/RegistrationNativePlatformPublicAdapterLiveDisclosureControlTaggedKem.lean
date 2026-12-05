-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement
/-! Exact native byte, parser and sampling contracts for the additive fixed-tag KEM. Encapsulation and decapsulation return the same supplied word. The algorithm is deliberately insecure and these are functional contracts only. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedAgreement
open AdapterPublicWrapperRustT (RustT)
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (generator parsedVector shared)
attribute [local instance] material platform allocator ed
private theorem vector_root (word : RootOutput) :
    vector 32#usize (PqxdhRootTableInitialization.rootArray word) = word := by
  apply List.Vector.toList_injective
  exact PqxdhRootTableInitialization.rootArray_bytes word

private theorem vector_array (word : RootOutput) : vector 32#usize (array 32#usize word) = word := by
  apply List.Vector.toList_injective
  exact array_bytes 32#usize word

variable (sharedTag : RootOutput) (hmac : HmacSha512)

/-- The source KEM parser preserves its exact fixed-width input. -/
theorem parsed_vector (width : Usize) (input : Std.Array U8 width) :
    parsedVector width input.to_slice = .Ok (vector width input) := by
  simp only [parsedVector, parse_array]

def encapView : AdapterPublicAgreementKemEncapsulation.Views := ⟨array 1088#usize, array 32#usize⟩
theorem encapGetters : AdapterPublicAgreementKemEncapsulation.Getters (m := ProbComp) (crypto := originalCrypto sharedTag hmac) encapView := by
  let := originalCrypto sharedTag hmac
  exact ⟨fun _ => rfl, fun _ => rfl⟩

noncomputable def publicParsing : AdapterPublicAgreementKemEncapsulation.PublicKey (m := ProbComp) (crypto := originalCrypto sharedTag hmac) view
    (fun input => checks.kemKey (RegistrationRootInput.pqKey input)) := by
  letI := originalCrypto sharedTag hmac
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
  AdapterPublicAgreementServerNative.encapsulation (setup sharedTag hmac)

noncomputable def encap : AdapterPublicAgreementKemEncapsulation.Contract (crypto := originalCrypto sharedTag hmac) generator view encapView (encapsulate sharedTag hmac) := by
  letI := originalCrypto sharedTag hmac
  exact {
  realize _ bytes rng := (vector 1088#usize bytes.1, vector 32#usize bytes.2, rng)
  ciphertextView _ bytes _ := array_vector _ bytes.1
  sharedView _ bytes _ := array_vector _ bytes.2
  operation key rng := by
    simp only [encapsulate, AdapterPublicAgreementServerNative.encapsulation, setup,
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem, simulateQ_pure, map_pure, RustT.lift_pure]
    rw [vector_root]
    rfl

  }

def decapView : AdapterPublicAgreementKemDecapsulation.Views := ⟨array 1088#usize, array 32#usize⟩
noncomputable def sharedView : AdapterPublicAgreementKemDecapsulation.Shared (m := ProbComp) (crypto := originalCrypto sharedTag hmac) decapView := by
  letI := originalCrypto sharedTag hmac
  exact {
  realize := vector 32#usize
  exactBytes := array_vector 32#usize
  getter _ := rfl

  }

noncomputable def cipherParsing : AdapterPublicAgreementKemDecapsulation.Ciphertext (m := ProbComp) (crypto := originalCrypto sharedTag hmac) decapView := by
  letI := originalCrypto sharedTag hmac
  exact {
  parse := vector 1088#usize
  operation input := by
    change (⟨pure (.ok (parsedVector 1088#usize input.to_slice))⟩ : RustT ProbComp _) = _
    rw [parsed_vector]
    rfl
  exactBytes := array_vector 1088#usize

  }

noncomputable def decapsulate (sharedTag : RootOutput) (_ : AdapterPublicAgreementFields.CipherArray) (_ : Unit) :
    ProbComp (core.option.Option AdapterPublicAgreementFields.Array32) := pure (.Some (array 32#usize sharedTag))

noncomputable def decap : AdapterPublicAgreementKemDecapsulation.Contract (m := ProbComp) (crypto := originalCrypto sharedTag hmac) view decapView (sharedView sharedTag hmac) (decapsulate sharedTag) := by
  letI := originalCrypto sharedTag hmac
  exact {
  failure _ _ := ()
  operation _ _ := by
    change (pure (.Ok sharedTag) : RustT ProbComp (core.result.Result RootOutput Unit)) = pure (.Ok (vector 32#usize (array 32#usize sharedTag)))
    rw [vector_array]

  }

/-- The fixture uses the actual configured source's ambient KEM decapsulation distribution. -/
theorem aligned : RegistrationNativePlatformSdkFinishDecapsulation.Aligned (setup sharedTag hmac) (decapsulate sharedTag) := by
  intro ciphertext secret
  simp only [setup, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.kem, simulateQ_pure, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.parsed_vector' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.parsed_vector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapGetters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapGetters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.publicParsing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.publicParsing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.encap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decapView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.sharedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.sharedView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.cipherParsing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.cipherParsing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.decap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKem.aligned
