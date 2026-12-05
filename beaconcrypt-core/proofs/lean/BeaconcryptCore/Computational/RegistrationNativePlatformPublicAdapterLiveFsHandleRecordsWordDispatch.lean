-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecordsAmbient
/-! Thin source dispatch facts are derived from the promoted original indexed Word and pin service. Ambient record work retains every private suffix and the actual pre-call exposure mode. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhCorrelatedExpand (rootCoins)
/-- The pinned interpreter forwards original uniform computations without touching its root cache or fresh count. -/
private theorem pin_coins {Value : Type} (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)
    (work : ProbComp Value) (cache : RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (rootCoins work)).run cache =
      (fun value => (value, cache)) <$> work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
      change (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
        (PqxdhCorrelatedExpand.RootSpec.query (.inl query) >>= fun answer => rootCoins (next answer))).run cache = _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      change (do
        let answer ← (unifSpec.query query : ProbComp _)
        (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
          (rootCoins (next answer))).run cache) = _
      simp only [ih, map_bind]

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : A → B) (work : StateT S m A) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem pin_coins_apply {Value : Type} (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)
    (work : ProbComp Value) (cache : RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.RootCache) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned) (rootCoins work) cache =
      (fun value => (value, cache)) <$> work := pin_coins index pinned work cache

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base)

noncomputable def sourceWord (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool) :=
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
    (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed)
    (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)

/-- The actual original byte ambient callback retains its private provider, permanent receipts and root cache. -/
noncomputable def byteAmbient
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Domain) :
    StateT (StateB n source P KemSK) ProbComp
      ((RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Range query) :=
  fun before => (fun result => (result.1, ((result.2, before.1.2), before.2))) <$>
    (ambientB cfg query).run before.1.1

/-- Every actual ambient branch of the original pinned Word compiler keeps its complete private suffix. -/
theorem source_word_ambient (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
    (query : (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient (n := n) (source := source) (E := E)).Domain)
    (before : StateB n source P KemSK) :
    (sourceWord cfg index pinned exposed (.inl query)).run before =
      (byteAmbient cfg query).run before := by
  unfold sourceWord
  rcases before with ⟨word, cache⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.instrument,
    RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation,
    RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.ordinary,
    RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient,
    StateT.run, simulateQ_map, map_apply, pin_coins_apply, Functor.map_map,
    RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily.update, byteAmbient]
  rfl


variable (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput)
/-- Each original indexed low compiler is exactly the same actual pinned Word source at its fixed pre-call exposure mode. -/
theorem byte_expand_low_run (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateB n source P KemSK) :
    (byteExpand cfg index pinned (.inl (.inl (parsed, query)))).run before =
      (simulateQ (sourceWord cfg index pinned
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
        (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks (.inl (.inl (parsed, query))))).run before := by
  rw [byteExpand, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService]
  have packed := RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run
    (RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.family cfg.setup (ambientB cfg)
      cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))))
    (RegistrationNativePlatformPublicAdapterLiveFsRootPinDefs.pinImpl index pinned)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord cfg.setup cfg.checks (.inl (.inl (parsed, query))))
    before.1 before.2
  have regrouped := congrArg (fun work => (fun result => (result.1.1, (result.1.2, result.2))) <$> work) packed
  simpa only [sourceWord, Functor.map_map, Prod.mk.eta, id_map'] using regrouped



end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteAmbient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byteAmbient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.source_word_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.source_word_ambient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byte_expand_low_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.byte_expand_low_run
