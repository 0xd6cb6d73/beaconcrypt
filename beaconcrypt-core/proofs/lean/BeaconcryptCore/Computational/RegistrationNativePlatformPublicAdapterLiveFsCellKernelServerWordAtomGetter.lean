-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordAtomTail
/-! The actual authenticated Server encapsulation uses the first selected getter after its real native request-log update. The optional key-check failure is preserved; any supported encapsulation reply carries the exact atom and challenge ciphertext. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root true




/-- A supported successful actual encapsulation at the first matching getter returns its exact atom and challenge ciphertext. -/
theorem agreement_encap_atom (key : Array Std.U8 1184#usize) (word resultWord : RegistrationNativeSecretWord.Word)
    (ciphertext : Array Std.U8 1088#usize) (before after : ModelState)
    (unused : before.1.2.1.2 = none) (matching : RegistrationRootInput.pqKey key = publicKey)
    (called : (.Some (ciphertext, resultWord), after) ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks (.encapsulate (.Some key), word))).run before)) :
    resultWord = .atom ∧ ciphertext = PqxdhAcceptedRegistration.ciphertextArray challenge := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨logged, middle⟩, logSource, coreSource⟩ := called
  rw [root_model_modify setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root true _ before] at logSource
  have firstUnused : middle.1.2.1.2 = none :=
    (congrArg (fun value : Unit × ModelState => value.2.1.2.1.2)
      ((mem_support_pure_iff _ _).mp logSource)).trans unused
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore,
    QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server] at coreSource
  split_ifs at coreSource with checked
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate, simulateQ_map,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, StateT.run_map] at coreSource
    rw [matching] at coreSource
    obtain ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ coreSource
    rw [first_model_getter setup nativeAmbient selected pairs publicKey challenge candidate root middle actual firstUnused sampled] at same
    have replyEq : (ciphertext, resultWord) =
        (PqxdhAcceptedRegistration.ciphertextArray challenge, RegistrationNativeSecretWord.Word.atom) :=
      Option.some.inj (congrArg Prod.fst same)
    exact ⟨congrArg Prod.snd replyEq, congrArg Prod.fst replyEq⟩
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff, Prod.mk.injEq] at coreSource
    cases coreSource.1

#guard_full_output_values agreement_encap_atom includes [root_model_modify, first_model_getter]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
  RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server includes [
  RegistrationRootInput.pqKey, RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.encapsulate]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_encap_atom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.agreement_encap_atom
