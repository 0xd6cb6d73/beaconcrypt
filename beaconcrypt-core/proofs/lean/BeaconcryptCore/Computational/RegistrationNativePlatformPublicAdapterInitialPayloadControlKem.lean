-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
/-! Complete individual KEM parsing, byte representation and sampling contracts for the source control. Functional decapsulation is the exact original always-successful toy KEM, with all original ambient interpretation retained. This is a concrete insecure fixture, not an IND-CCA hypothesis. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations
open RegistrationNativePlatformPublicAdapterInitialPayloadControlSampling
open RegistrationNativePlatformPublicAdapterInitialPayloadControlAgreement
open AdapterPublicWrapperRustT (RustT)
attribute [local instance] material platform allocator ed originalCrypto

/-- The source KEM parser preserves its exact fixed-width input. -/
theorem parsed_vector (width : Usize) (input : Std.Array U8 width) :
    parsedVector width input.to_slice = .Ok (vector width input) := by
  simp only [parsedVector, parse_array]

def encapView : AdapterPublicAgreementKemEncapsulation.Views := ⟨array 1088#usize, array 32#usize⟩
theorem encapGetters : AdapterPublicAgreementKemEncapsulation.Getters (m := ProbComp) encapView := ⟨fun _ => rfl, fun _ => rfl⟩

noncomputable def publicParsing : AdapterPublicAgreementKemEncapsulation.PublicKey (m := ProbComp) view
    (fun input => checks.kemKey (RegistrationRootInput.pqKey input)) where
  parse input := .Ok (RegistrationRootInput.pqKey input)
  operation input := by
    change (⟨pure (.ok (parsedVector 1184#usize input.to_slice))⟩ : RustT ProbComp _) = _
    rw [parsed_vector]
    rfl
  exactBytes _ _ parsed := by cases parsed; rfl
  admission input := ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩

noncomputable def encapsulate : PqxdhKemIndCca.MlKem768PublicKey → ProbComp
    (AdapterPublicAgreementFields.CipherArray × AdapterPublicAgreementFields.Array32) :=
  AdapterPublicAgreementServerNative.encapsulation setup

noncomputable def encap : AdapterPublicAgreementKemEncapsulation.Contract generator view encapView encapsulate where
  realize _ bytes rng := (vector 1088#usize bytes.1, vector 32#usize bytes.2, rng)
  ciphertextView _ bytes _ := array_vector _ bytes.1
  sharedView _ bytes _ := array_vector _ bytes.2
  operation key rng := by
    simp only [encapsulate, AdapterPublicAgreementServerNative.encapsulation, setup,
      RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup,
      PqxdhHypothesisWitness.toyKem, simulateQ_pure, map_pure, RustT.lift_pure]
    rfl

def decapView : AdapterPublicAgreementKemDecapsulation.Views := ⟨array 1088#usize, array 32#usize⟩
noncomputable def sharedView : AdapterPublicAgreementKemDecapsulation.Shared (m := ProbComp) decapView where
  realize := vector 32#usize
  exactBytes := array_vector 32#usize
  getter _ := rfl

noncomputable def cipherParsing : AdapterPublicAgreementKemDecapsulation.Ciphertext (m := ProbComp) decapView where
  parse := vector 1088#usize
  operation input := by
    change (⟨pure (.ok (parsedVector 1088#usize input.to_slice))⟩ : RustT ProbComp _) = _
    rw [parsed_vector]
    rfl
  exactBytes := array_vector 1088#usize

noncomputable def decapsulate (_ : AdapterPublicAgreementFields.CipherArray) (_ : Unit) :
    ProbComp (core.option.Option AdapterPublicAgreementFields.Array32) := pure (.Some (array 32#usize shared))

noncomputable def decap : AdapterPublicAgreementKemDecapsulation.Contract (m := ProbComp) view decapView sharedView decapsulate where
  failure _ _ := ()
  operation _ _ := by simp only [decapsulate, map_pure, RustT.lift_pure]; rfl

/-- The fixture uses the actual configured source's ambient KEM decapsulation distribution. -/
theorem aligned : RegistrationNativePlatformSdkFinishDecapsulation.Aligned setup decapsulate := by
  intro ciphertext secret
  simp only [setup, RegistrationNativePlatformPublicAdapterInitialPayloadControlCrypto.setup,
    PqxdhHypothesisWitness.toyKem, simulateQ_pure, map_pure]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.parsed_vector' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.parsed_vector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapGetters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapGetters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.publicParsing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.publicParsing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.encap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decapView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decapView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.sharedView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.sharedView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.cipherParsing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.cipherParsing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decapsulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decapsulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.decap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlKem.aligned
