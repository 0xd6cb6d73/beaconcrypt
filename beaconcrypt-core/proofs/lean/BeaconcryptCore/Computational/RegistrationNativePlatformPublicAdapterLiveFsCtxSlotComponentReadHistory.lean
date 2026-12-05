-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentExplicitState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopClient

/-! The literal readK continuation records the exact key of an actual material reply, independently of owner/request labels and byte aliases, or raises the original sticky flag on a stopped reply. These local history laws use actual material values rather than the older chain-only read predicate. They do not add a final client/event/source admission condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret note)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (known known_note recordValues)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT : Type}

/-- Local evidence for a newly marked material read. This is derived from the actual source/slot reply later; it is separate from the frozen chain-only ReadSafe. -/
def MaterialReadSafe (blocked : RatchetChain → Prop) (priorMark nextMark : Bool)
    (reply : ReadReply source KemSK) : Prop :=
  nextMark = true → priorMark = true ∨ reply = .policy ∨ reply = .stopped ∨
    ∃ value, reply = .value (some (.material value)) ∧ blocked ⟨value.key.bytes⟩

/-- Recording an actual material reply records exactly its key bytes for every request and prior history. -/
theorem material_known (request : Request) (value : RatchetMaterial)
    (before : StateG Root source KemSK) :
    (⟨value.key.bytes⟩ : RatchetChain) ∈ known [] (note request (some (.material value)) before.history) := by
  simp [known_note, recordValues]

/-- A completed actual material value preserves prior evidence and records the newly marked key. -/
theorem value_read_inv (blocked : RatchetChain → Prop) (request : Request)
    (reply : Option (Secret source KemSK)) (before : StateG Root source KemSK) (priorMark nextMark : Bool)
    (prior : ClientInv blocked before priorMark)
    (safe : MaterialReadSafe blocked priorMark nextMark (.value reply)) :
    ClientInv blocked {before with history := note request reply before.history} nextMark := by
  intro marked
  rcases safe marked with earlier | policy | stopped | ⟨value, same, protectedValue⟩
  · exact clientInv_extend blocked before _ priorMark prior (note_extends request reply before) earlier
  · cases policy
  · cases stopped
  · have exactReply : reply = some (.material value) := by injection same
    subst reply
    exact Or.inr ⟨⟨value.key.bytes⟩, protectedValue, material_known request value before⟩

/-- Every literal readK branch preserves the flag/recorded-material invariant, including the no-query optional/refused KEM cases and every actual allowed provider reply. -/
theorem readK_inv (blocked : RatchetChain → Prop) (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) (priorMark nextMark : Bool) (reply : ReadReply source KemSK)
    (prior : ClientInv blocked before priorMark) (safe : MaterialReadSafe blocked priorMark nextMark reply)
    (result : Option (Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support (readK (ObsT := ObsT) refused request before reply)) :
    ClientInv blocked result.2 nextMark := by
  cases reply with
  | policy =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    simp [ClientInv]
  | stopped =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    simp [ClientInv]
  | value reply =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    exact value_read_inv blocked request reply before priorMark nextMark prior safe
  | kem handle =>
    have oldMark : nextMark = true → priorMark = true := by
      intro marked
      rcases safe marked with earlier | policy | stopped | ⟨value, same, _protectedValue⟩
      · exact earlier
      · cases policy
      · cases stopped
      · cases same
    cases handle with
    | none =>
      simp only [readK, pure_bind, mem_support_pure_iff] at supported
      subst result
      exact fun marked => clientInv_extend blocked before _ priorMark prior (note_extends request none before) (oldMark marked)
    | some handle =>
      by_cases refusedHere : refused = some handle
      · simp only [readK, refusedHere, ↓reduceIte, pure_bind, mem_support_pure_iff] at supported
        subst result
        exact fun marked => clientInv_extend blocked before _ priorMark prior (note_extends request none before) (oldMark marked)
      · simp only [readK, refusedHere, ↓reduceIte] at supported
        obtain ⟨reply, _actual, final⟩ := mem_support_bind_peel _ _ supported
        have same := eq_of_mem_support_pure _ final
        subst result
        exact fun marked => clientInv_extend blocked before _ priorMark prior (note_extends request reply before) (oldMark marked)

/-- The literal continuation always extends the original core flag and every prior known byte value, independently of read classification or provider state. -/
theorem readK_extends (refused : Option Nat) (request : Request) (before : StateG Root source KemSK)
    (reply : ReadReply source KemSK) (result : Option (Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support (readK (ObsT := ObsT) refused request before reply)) :
    ClientExtends before result.2 := by
  cases reply with
  | policy =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    exact flag_extends before
  | stopped =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    exact flag_extends before
  | value reply =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    exact note_extends request reply before
  | kem handle =>
    cases handle with
    | none =>
      simp only [readK, pure_bind, mem_support_pure_iff] at supported
      subst result
      exact note_extends request none before
    | some handle =>
      by_cases refusedHere : refused = some handle
      · simp only [readK, refusedHere, ↓reduceIte, pure_bind, mem_support_pure_iff] at supported
        subst result
        exact note_extends request none before
      · simp only [readK, refusedHere, ↓reduceIte] at supported
        obtain ⟨reply, _actual, final⟩ := mem_support_bind_peel _ _ supported
        have same := eq_of_mem_support_pure _ final
        subst result
        exact note_extends request reply before

/-- The exact 32-byte material key in the original disclosure-history representation. -/
def keyValue (key : CtxRomAuth.CtxKey) : RatchetChain := RawCtxFreshChainCut.concreteChain key

/-- Interpreting a hidden nonce retains exactly the selected key bytes, without an injectivity or key-inequality condition. -/
theorem hidden_key_value (key : CtxRomAuth.CtxKey) (nonce : PqxdhFullSecretInputKdf.NonceOutput) :
    (⟨(RawCtxSelectedMessageKey.interpret key (.hidden nonce)).key.bytes⟩ : RatchetChain) = keyValue key := rfl

variable {n : Nat} {P E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
variable (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
variable (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (ordinal : Nat)

/-- Every newly marked source-comparison read supplies the actual selected material key. The evidence is derived from the same complete supported reply, for every transcript and request, without a caller read-safety or admission certificate. -/
theorem source_read_safe (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (priorMark : Bool)
    (result : ReadReply source KemSK × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((sourceWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run (before, ctx))) :
    MaterialReadSafe
      (fun value => value = keyValue (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt cfg.setup.source world (direction, ordinal)))
      priorMark (priorMark || queryWithheld target (.read transcript request) before) result.1 := by
  intro marked
  by_cases old : priorMark = true
  · exact Or.inl old
  · have stopped : queryWithheld target (.read transcript request) before = true := by
      cases priorMark
      · exact marked
      · exact False.elim (old rfl)
    obtain ⟨nonce, _slot, original⟩ := word_read_withheld cfg rootIndex target world stop direction ordinal transcript request before ctx stopped
    simp only [sourceWord, StateT.run] at supported
    erw [original] at supported
    simp only [map_pure] at supported
    subst result
    exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hidden_key_value _ nonce⟩))

/-- Every newly marked actual slot read is the literal stopped reply at the same complete supported state. No key-byte comparison, caller source promise or selected-nonce premise is used. -/
theorem slot_read_safe (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (priorMark : Bool)
    (result : ReadReply source KemSK × (State n source P KemSK × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((interpretedWord cfg rootIndex target world stop direction ordinal (.read transcript request)).run (before, ctx))) :
    MaterialReadSafe
      (fun value => value = keyValue (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.keyAt cfg.setup.source world (direction, ordinal)))
      priorMark (priorMark || queryWithheld target (.read transcript request) before) result.1 := by
  intro marked
  by_cases old : priorMark = true
  · exact Or.inl old
  · have stopped : queryWithheld target (.read transcript request) before = true := by
      cases priorMark
      · exact marked
      · exact False.elim (old rfl)
    obtain ⟨_nonce, slot, _original⟩ := word_read_withheld cfg rootIndex target world stop direction ordinal transcript request before ctx stopped
    rw [interpretedWord, interpret_query_run, slot] at supported
    simp only [map_pure] at supported
    subst result
    exact Or.inr (Or.inr (Or.inl rfl))

omit primitive in
/-- The two pure client output properties turn a marked flag-or-recorded-key invariant into the unchanged key-retaining event gate. This local implication does not assume a probability-zero or whole-run security conclusion. -/
theorem marked_event_false {U : Type} (key : CtxRomAuth.CtxKey) (core : U → StateG Root source KemSK)
    (ok : U → Bool) (cands : U → List CtxRomAuth.CtxKey)
    (flag_clear : ∀ state, ok state = true → (core state).flag = false)
    (contains : ∀ state value, value ∈ known [] (core state).history →
      RawCtxSelectedQueryTrace.rootVector value ∈ cands state)
    (state : U) (marked : Bool)
    (held : ClientInv (fun value => value = keyValue key) (core state) marked)
    (actual : marked = true) :
    (ok state && !decide (key ∈ cands state)) = false := by
  rcases held actual with flagged | ⟨value, same, recorded⟩
  · cases good : ok state with
    | false => simp only [Bool.false_and]
    | true =>
      have cleared := flag_clear state good
      rw [cleared] at flagged
      cases flagged
  · subst value
    have present := contains state (keyValue key) recorded
    rw [keyValue, RawCtxSelectedQueryTrace.rootVector_concrete] at present
    simp [present]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.MaterialReadSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.MaterialReadSafe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.material_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.material_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.value_read_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.value_read_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.keyValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.keyValue

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.hidden_key_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.hidden_key_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.source_read_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.source_read_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.slot_read_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.slot_read_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.marked_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.marked_event_false

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.MaterialReadSafe excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ReadSafe]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.material_known includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known_note,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.value_read_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.material_known,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.note_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.value_read_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.readK,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_extends includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.note_extends,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.flag_extends]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.keyValue includes [
  BeaconcryptCore.Computational.RawCtxFreshChainCut.concreteChain]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.source_read_safe includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_read_withheld,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.hidden_key_value]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.slot_read_safe includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_read_withheld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.marked_event_false includes [
  BeaconcryptCore.Computational.RawCtxSelectedQueryTrace.rootVector_concrete,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.keyValue]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_inv excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ReadSafe,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_inv]
