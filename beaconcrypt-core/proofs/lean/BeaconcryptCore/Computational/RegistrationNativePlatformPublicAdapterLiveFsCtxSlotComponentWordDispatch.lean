-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentViewRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordDispatch

/-! The literal complete Word service keeps its four original query classes. Actual low commands, views, arbitrary-transcript reads and optional KEM provider calls use their closed component callbacks. Source comparison before a hidden skipped read and all-query same-supported prefix preservation remain distinct from the final client/event proof. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- The actual component Word answers exactly the original four query classes, preserving all configured inputs and optional provider behavior without a selected-key runtime argument. -/
noncomputable def wordQueries : QueryImpl (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
    (ServiceM n source P KemSK)
  | .view => viewWord
  | .low parsed query => Commands.lowQueries cfg rootIndex parsed query
  | .read transcript request => readWord cfg.created cfg.credential target transcript request
  | .kem handle => readKem cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle

/-- This local proof marker names precisely the existing hidden skipped-material branch; other Word queries have no such branch. It is not an extra executable policy or final caller condition. -/
noncomputable def queryWithheld
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) : Bool :=
  match query with
  | .read transcript request => withheld target transcript request (maskNative before.1.1)
  | _ => false

variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Before its local hidden-read branch, every actual Word query restores the entire original native reply/Word marginal, supplying all concrete callbacks and poststate facts internally. This local branch interface is separate from final key-retaining event equality. -/
theorem word_query_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion cfg.view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength cfg.setup.source.crypto)
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (clear : queryWithheld target query before = false) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    (fun result => (result.1.1, projectState key result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
        (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
          ((wordQueries cfg rootIndex target query).run before))).run ctx =
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target query).run
          (projectState key ctx.2.cache before)) := by
  dsimp only
  let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
  cases query with
  | view =>
    change @Eq (ProbComp ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) _ _
    have law := congrArg (fun actual => Prod.fst <$> actual)
      (view_word_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        cfg.setup.source world stop direction ordinal before ctx)
    simp only [wordQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH,
      Functor.map_map, id_map'] at law ⊢
    convert law using 1
    rfl
  | low parsed query =>
    exact Commands.low_query_source cfg world stop direction ordinal rootIndex converted length parsed query before ctx held
  | read transcript request =>
    change @Eq (ProbComp ((RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ReadReply source KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) _ _
    have law := congrArg (fun actual => Prod.fst <$> actual)
      (read_word_source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
        cfg.setup.source world stop direction ordinal cfg.created cfg.credential target transcript request before ctx clear)
    simp only [wordQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH,
      Functor.map_map, id_map'] at law ⊢
    convert law using 1
    rfl
  | kem handle =>
    change @Eq (ProbComp ((Option KemSK) ×
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)) _ _
    have law := congrArg (fun actual => Prod.fst <$> actual)
      (read_kem_source cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
        cfg.setup.source world stop direction ordinal before ctx)
    simp only [wordQueries, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH,
      Functor.map_map, id_map'] at law ⊢
    convert law using 1
    rfl

/-- Every actual Word query preserves the full changing Word/CTX prefix on the SAME supported run, including hidden skipped reads and optional KEM None; no local unwithheld condition is needed. -/
theorem word_query_prefix
    (query : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Domain)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (result : ((VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range query × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((wordQueries cfg rootIndex target query).run before))).run ctx)) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2 := by
  let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
  cases query with
  | view =>
    exact view_word_prefix RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
      cfg.setup.source world stop direction ordinal before ctx held result supported
  | low parsed query =>
    exact Commands.low_query_prefix cfg world stop direction ordinal rootIndex parsed query before ctx held result supported
  | read transcript request =>
    exact read_word_prefix RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
      cfg.setup.source world stop direction ordinal cfg.created cfg.credential target transcript request before ctx held result supported
  | kem handle =>
    exact read_kem_prefix cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge handle
      RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key
      cfg.setup.source world stop direction ordinal before ctx held result supported

/-- The hidden-read branch of the complete Word retains the same entire lower state; source material disclosure and slot stopped reply are exact and supply later generic client/event reasoning internally. -/
theorem word_read_withheld (transcript : List PqxdhDeploymentInterface.Entry)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (stopped : queryWithheld target (.read transcript request) before = true) :
    let key := CellService.keyAt cfg.setup.source world (direction, ordinal)
    ∃ nonce : PqxdhFullSecretInputKdf.NonceOutput,
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto key)
        (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
          ((wordQueries cfg rootIndex target (.read transcript request)).run before))).run ctx =
        pure ((.stopped, afterRead before), ctx) ∧
      simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.wordH cfg rootIndex target (.read transcript request)).run
          (projectState key ctx.2.cache before)) =
        pure (materialReply (.Some (RawCtxSelectedMessageKey.interpret key (.hidden nonce))),
          projectState key ctx.2.cache (afterRead before)) :=
  read_word_withheld RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
    (CellService.keyAt cfg.setup.source world (direction, ordinal)) cfg.setup.source world stop direction ordinal
    cfg.created cfg.credential target transcript request before ctx stopped

/-- Every adaptive actual Word program preserves the complete changing Word/CTX prefix using internally supplied concrete query laws, including programs with hidden reads. -/
theorem word_program_prefix {A : Type}
    (work : OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
        (CellService.keyAt cfg.setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
        ((simulateQ (wordQueries cfg rootIndex target) work).run before))).run ctx)) :
    PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) result.2 result.1.2 := by
  rw [interpret_program_run, support_map] at supported
  obtain ⟨actual, reached, rfl⟩ := supported
  refine OracleComp.simulateQ_run_preserves_inv_of_query
    (interpret RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder cfg.setup.source.crypto
      (CellService.keyAt cfg.setup.source world (direction, ordinal)) cfg.setup.source world stop direction ordinal
      (wordQueries cfg rootIndex target))
    (fun state => PrefixInv (CellService.keyAt cfg.setup.source world (direction, ordinal)) state.2 state.1)
    ?_ work (before, ctx) held actual reached
  intro query state prior output head
  rw [interpret_query_run, support_map] at head
  obtain ⟨raw, rawSupported, rfl⟩ := head
  exact word_query_prefix cfg rootIndex target world stop direction ordinal query state.1 state.2 prior raw rawSupported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.queryWithheld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.queryWithheld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_read_withheld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_read_withheld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.viewWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.lowQueries,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readWord,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.readKem]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.wordQueries excludes [
  BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.queryWithheld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.queryWithheld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withheld,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.maskNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.Commands.low_query_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_kem_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.view_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_read_withheld includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.read_word_withheld]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.word_query_prefix,
  OracleComp.simulateQ_run_preserves_inv_of_query]
