-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootModel
/-! Actual word/native counter source laws are kept independent of the root comparison oracle. A private root/cache interpreter is allowed arbitrary replies and cache poststates while the executable source itself frames Native. -/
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

/-- The word interface embeds the literal native counter update and frames it at all other leaves. -/
def afterWordCounter (query : (WordSpec).Domain) (before : WordState) : Nat :=
  match query with | .inl ambientQuery => afterAmbientCounter ambientQuery before.1 | _ => before.1.1.parsedAccepts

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

/-- Every actual word-mode query obeys the source native counter update, with arbitrary provider phase, KEM replies and root descriptors. -/
theorem mode_query_counter (exposed : Bool) (query : (WordSpec).Domain) (before : WordState)
    (result : (WordSpec).Range query × WordState)
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic
      setup nativeAmbient selected pairs publicKey challenge candidate exposed query).run before)) :
    result.2.1.1.parsedAccepts = afterWordCounter query before := by
  rcases query with ambientQuery | (((otherQuery | (poolQuery | key)) | request) | hmacQuery)
  case inl =>
    change result ∈ support ((fun actual => (actual.1, (actual.2, before.2))) <$>
      (nativeAmbient ambientQuery).run before.1) at called
    obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
    exact ambient_counter setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer checks representation ambientQuery before.1 actual sampled
  case inr.inl.inl.inl =>
    change result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).wordKernel (.inl (.inl otherQuery))).run before) at called
    rw [(RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration
      setup nativeAmbient selected pairs publicKey challenge candidate exposed).word_other otherQuery] at called
    exact let ⟨actual, sampled, same⟩ := mem_support_map_peel _ _ called
      (congrArg (fun result : _ × WordState => result.2.1.1.parsedAccepts) same).trans
        (ambient_counter setup wire route created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer checks representation
          (.inl (.primitive otherQuery)) before.1 actual sampled)
  case inr.inl.inl.inr.inr =>
    cases exposed
    all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
      RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
      StateT.run, StateT.lift, Bool.false_eq_true, ite_false, ite_true, bind_pure_comp, Functor.map_map] at called
    all_goals exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
      congrArg (fun result : _ × WordState => result.2.1.1.parsedAccepts) same)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordModeKernel.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordPrimitiveProvider.symbolic,
    StateT.run, StateT.monad_pure_def, StateT.pure, Functor.map_map, map_pure, mem_support_pure_iff] at called
  all_goals first
    | exact congrArg (fun result : _ × WordState => result.2.1.1.parsedAccepts) called
    | exact (let ⟨_actual, _reached, same⟩ := mem_support_map_peel _ _ called
        congrArg (fun result : _ × WordState => result.2.1.1.parsedAccepts) same)

/-- An arbitrary private root/cache oracle has arbitrary replies and cache poststates but cannot alter the source's native parsed counter. Every other query keeps its actual complete mode execution. -/
theorem root_model_counter
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (query : (WordSpec).Domain) (before : WordState × Cache)
    (result : (WordSpec).Range query × (WordState × Cache))
    (called : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed query).run before)) :
    result.2.1.1.1.parsedAccepts = afterWordCounter query before.1 := by
  rcases query with ambientQuery | ((primitive | request) | hmacQuery)
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service, StateT.run] at called
  all_goals obtain ⟨actual, sampled, rfl⟩ := mem_support_map_peel _ _ called
  all_goals first
    | rfl
    | exact mode_query_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate exposed _ before.1 actual sampled

/-- The actual Native Get returns and installs its literal uniform-only mask, retaining the full platform, provider/history and arbitrary root-cache state. -/
theorem root_model_get
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (before : WordState × Cache) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed (.inl (.inl .get))).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1,
        (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

/-- The actual Native Put installs the supplied masked client, preserving the platform, provider/history and arbitrary private root cache. -/
theorem root_model_put
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (next : RegistrationNativeKemServerState.State n source) (before : WordState × Cache) :
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed (.inl (.inl (.put next)))).run before =
      pure ((), (((RegistrationNativeKemServerState.mask next, before.1.1.2), before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service,
    RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.symbolic,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativeKemServerInterface.other, StateT.run, map_pure]

/-- The actual Get-then-Put modifier uses the returned masked client and retains every platform, provider/history and root-cache coordinate. -/
theorem root_model_modify
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
    (exposed : Bool) (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source)
    (before : WordState × Cache) :
    (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
      setup nativeAmbient selected pairs publicKey challenge candidate root exposed)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change)).run before =
      pure ((), (((RegistrationNativeKemServerState.mask (change (RegistrationNativeKemServerState.mask before.1.1.1)),
        before.1.1.2), before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
  rw [root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed before]
  simp only [pure_bind]
  exact root_model_put setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    (change (RegistrationNativeKemServerState.mask before.1.1.1))
    (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)

#guard_full_output_values afterWordCounter includes [afterAmbientCounter]
#guard_full_output_values mode_query_counter includes [ambient_counter,
  RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.configuration]
#guard_full_output_values root_model_counter includes [mode_query_counter]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service includes [
  RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic,
  RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace]
#guard_full_output_values RegistrationNativeKemServerInterface.other includes [RegistrationNativeKemServerState.mask]
#guard_full_output_values root_model_modify includes [root_model_get, root_model_put]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.afterWordCounter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.afterWordCounter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.mode_query_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.mode_query_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_put

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.root_model_modify
