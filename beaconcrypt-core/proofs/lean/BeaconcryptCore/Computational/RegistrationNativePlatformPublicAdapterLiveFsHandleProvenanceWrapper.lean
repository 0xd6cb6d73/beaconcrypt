-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceRender
/-! The original tagged Word wrapper over the original pinned root oracle is exactly one original indexed callback followed by its deterministic report and token update. All full Word and pin-cache fields are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
theorem map_state_apply {S A B : Type} (f : A → B) (work : StateT S ProbComp A) (state : S) :
    (f <$> work) state = (fun result => (f result.1, result.2)) <$> work state := by
  change (f <$> work).run state = _
  rw [StateT.run_map]
  rfl

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)

local notation "wrap" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper
  cfg.setup cfg.checks (ambientB cfg) cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.selectedAccept
local notation "pin" => RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl

theorem wrapper_pin_run (root : RootOutput)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
      (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : StateB n source P KemSK) (tags : TagsO) :
    (stack wrap (pin index root) query).run ((before.1, tags), before.2) =
      (fun result =>
        let reported := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report before.1.2.2 result.2.1.2.2
        ((result.1, reported), ((result.2.1,
          RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate query result.1 reported tags), result.2.2))) <$>
          (byteExpand cfg index root query).run before := by
  obtain ⟨word, cache⟩ := before
  simp only [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper_run, simulateQ_map, StateT.run_map,
    byteExpand, Functor.map_map]

variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

noncomputable def taggedWordB (root : RootOutput) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.RootT
      RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.ObsT source KemSK)
      (StateT (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.TagState
        (n := n) (source := source) (P := P) (KemSK := KemSK) ×
        RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT
    cfg.setup cfg.checks (ambientB cfg) cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.selectedAccept
    cfg.created cfg.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop cfg.created cfg.credential target)) (pin index root)

theorem tagged_low_run (root : RootOutput) (parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateB n source P KemSK) (tags : TagsO) :
    (taggedWordB cfg index target root (.low parsed query)).run ((before.1, tags), before.2) =
      (fun result =>
        let reported := RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.report before.1.2.2 result.2.1.2.2
        ((result.1.1, (result.1.2, reported)), ((result.2.1,
          RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate (.inl (.inl (parsed, query)))
            result.1 reported tags), result.2.2))) <$>
          (byteExpand cfg index root (.inl (.inl (parsed, query)))).run before := by
  dsimp only [RegistrationNativePlatformPublicAdapterLiveFsHandleClient.VSpec]
  obtain ⟨word, cache⟩ := before
  simp only [taggedWordB, byteExpand]
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper,
    simulateQ_map, StateT.run, Functor.map_map]
  rw [map_state_apply, Functor.map_map]



theorem tagged_view_run (root : RootOutput) (before : StateB n source P KemSK) (tags : TagsO) :
    (taggedWordB cfg index target root .view).run ((before.1, tags), before.2) =
      (fun result => (RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.tagView tags result.1,
        ((result.2.1, tags), result.2.2))) <$> (wordB cfg index target root .view).run before := by
  obtain ⟨word, cache⟩ := before
  simp only [taggedWordB, wordB, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient]
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT,
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget, simulateQ_map, simulateQ_spec_query,
    StateT.run_map, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper_run,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate, Functor.map_map]
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  dsimp only [StateT.run]
  simp only [simulateQ_map, map_state_apply, Functor.map_map]

theorem tagged_read_run (root : RootOutput) (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : StateB n source P KemSK) (tags : TagsO) :
    (taggedWordB cfg index target root (.read transcript request)).run ((before.1, tags), before.2) =
      (fun result => (result.1, ((result.2.1, tags), result.2.2))) <$>
        (wordB cfg index target root (.read transcript request)).run before := by
  obtain ⟨word, cache⟩ := before
  simp only [taggedWordB, wordB, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient]
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT,
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower,
    RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget, simulateQ_map, simulateQ_spec_query,
    StateT.run_map, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper_run,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate, Functor.map_map]
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  dsimp only [StateT.run]
  simp only [Functor.map_map]

theorem tagged_kem_run (root : RootOutput) (handle : Nat)
    (before : StateB n source P KemSK) (tags : TagsO) :
    (taggedWordB cfg index target root (.kem handle)).run ((before.1, tags), before.2) =
      (fun result => (result.1, ((result.2.1, tags), result.2.2))) <$>
        (wordB cfg index target root (.kem handle)).run before := by
  obtain ⟨word, cache⟩ := before
  simp only [taggedWordB, wordB, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower]
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.wordT,
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.lower,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget, simulateQ_map, simulateQ_spec_query,
    StateT.run_map, RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.wrapper_run,
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.tokenUpdate, Functor.map_map]
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  dsimp only [StateT.run]
  simp only [Functor.map_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wrapper_pin_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.wrapper_pin_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.taggedWordB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.taggedWordB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_low_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.map_state_apply' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.map_state_apply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_view_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_view_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_kem_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagged_kem_run
