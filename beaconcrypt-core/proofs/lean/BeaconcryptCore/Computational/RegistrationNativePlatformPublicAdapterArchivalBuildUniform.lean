-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformViewStable
import BeaconcryptCore.Computational.RegistrationNativePlatformCtxCompletionProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService
import BeaconcryptCore.Computational.RegistrationNativeKemCompletionPrimitives
/-! The supplied-pending current source Build uses the actual AEAD, mutable commitment, dynamic writers and shared platform while ignoring the private uniform analysis total. The original counted execution remains the resource witness. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeKemWorldAgreement (mask)
open RegistrationNativePlatformViewStable (Stable pure_stable bind_stable program_stable map_stable modify_stable)
variable {n : Nat} {I KemSK P Reader Response Auxiliary E Value : Type} {base : OracleSpec I}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem native_lift_input {A : Type} (work : StateT (RegistrationWorldAgreement.State n Auxiliary) ProbComp A)
    (same : RegistrationNativeKemCounterIndependence.Stable mask work) :
    Stable mask (RegistrationNativePlatformServerCompletion.liftNative
      (m := StateT P ProbComp) RegistrationNativePlatformMldsaProgram.coins work) := by
  intro before
  funext previous
  have lifted := congrArg (fun computation => (fun result => (result, previous)) <$> computation) (same before)
  simpa only [RegistrationNativePlatformServerCompletion.liftNative, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq] using lifted

private theorem external_input {A : Type} (work : StateT P ProbComp A) :
    Stable (mask (n := n) (Auxiliary := Auxiliary)) (StateT.lift work) := by
  intro before
  funext previous
  simp only [map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map,
    Prod.map, id_eq, mask, RegistrationNativeKemWorldUniform.mask]

/-- Actual initializer, ratchet, hash and record callbacks retain the same complete Local/platform output under uniform-only projection. -/
theorem records_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (selected : RegistrationRecordPrimitives.Spec.Domain)
    (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformServerCompletion.records (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins setup codec selected).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins
          setup codec selected).run (mask before) :=
  native_lift_input _ (RegistrationNativeKemCompletionPrimitives.record_handler_input setup codec selected) before

private theorem record_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (selected : RawCtxMixedOwner.NativeSpec.Domain) (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$> (RegistrationWorldRecords.record setup codec selected).run before =
      Prod.map id mask <$> (RegistrationWorldRecords.record setup codec selected).run (mask before) := by
  have same := congrArg (fun computation => (fun result => (result.1,
      {before with world := ({before.world.1 with primitive := result.2}, before.world.2)})) <$> computation)
    (RegistrationNativeKemWorldRecordUniform.primitive_input setup codec selected before.world.1.primitive)
  simp only [RegistrationWorldRecords.record, StateT.run, Functor.map_map, Prod.map, id_eq,
    mask, RegistrationNativeKemWorldUniform.mask, RegistrationNativeKemWorldRecordUniform.primitiveMask] at same ⊢
  convert same using 1

variable [primitive : AdapterSealPrimitive.Operations]

/-- The literal source AEAD child preserves the same request, optional reply and shared cache/platform under uniform-only projection. -/
theorem aead_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (plaintext : Slice U8) (associated : core.option.Option (Slice U8))
    (nonce : primitive.Nonce) (key : primitive.Key) (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformSourceSeal.aead (m := StateT P ProbComp) RegistrationNativePlatformMldsaProgram.coins
        setup codec view failure plaintext associated nonce key).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformSourceSeal.aead RegistrationNativePlatformMldsaProgram.coins
          setup codec view failure plaintext associated nonce key).run (mask before) := by
  have same := congrArg (fun computation =>
    Prod.map (fun reply => (RustM.ok (RegistrationNativePlatformSourceSeal.detached failure reply))) id <$> computation)
    (record_input setup codec (.inr (.inl (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key))) before)
  funext previous
  have lifted := congrArg (fun computation => (fun result => (result, previous)) <$> computation) same
  simpa only [RegistrationNativePlatformSourceSeal.aead, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq] using lifted

/-- Every actual allocation/AEAD source leaf retains its full projected Local/platform result. -/
theorem seal_query_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (selected : (AdapterSealNative.Spec E).Domain) (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformSourceSeal.handler RegistrationNativePlatformMldsaProgram.coins
        setup codec view failure allocation selected).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformSourceSeal.handler RegistrationNativePlatformMldsaProgram.coins
          setup codec view failure allocation selected).run (mask before) := by
  cases selected with
  | reserve buffer capacity => exact external_input _ before
  | aead plaintext associated nonce key => exact aead_input setup codec view failure plaintext associated nonce key before

/-- The whole extracted seal child and its exact request marker preserve all failure and cache/platform coordinates under uniform-only projection. -/
theorem sealing_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (request : record_effects.AeadSealRequest) (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins
        setup codec view failure allocation request).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins
          setup codec view failure allocation request).run (mask before) := by
  have stable : Stable (mask (n := n) (Auxiliary := Auxiliary))
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins
        setup codec view failure allocation request) := by
    unfold RegistrationNativePlatformSourceSeal.sealing
    apply bind_stable mask _ _
      (program_stable mask (fun _ => rfl) _ (seal_query_input setup codec view failure allocation) _)
    intro result
    apply bind_stable mask _ _
    · exact modify_stable mask _ (fun _ => rfl)
    · intro _
      exact pure_stable mask (fun _ => rfl) result
  exact stable before

omit primitive in
/-- The actual mutable commitment callback preserves its reply, erased transcript and exact cache/platform state under uniform-only projection. -/
theorem hash_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (erased transcript : commitment.CommitmentTranscript) (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformSourceSeal.hash (m := StateT P ProbComp) RegistrationNativePlatformMldsaProgram.coins
        setup codec erased transcript).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins
          setup codec erased transcript).run (mask before) := by
  have stable : Stable (mask (n := n) (Auxiliary := Auxiliary))
      (RegistrationNativePlatformSourceSeal.hash (m := StateT P ProbComp) RegistrationNativePlatformMldsaProgram.coins
        setup codec erased transcript) := by
    unfold RegistrationNativePlatformSourceSeal.hash
    apply bind_stable mask _ _ (records_input setup codec (.hash transcript))
    intro reply
    exact pure_stable mask (fun _ => rfl) _
  exact stable before

omit primitive in
/-- The literal record writer retains its original request-kind log and actual shared-platform outcome under uniform-only projection. -/
theorem write_input
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (before : RegistrationServerRootCompiler.Local n) :
    Prod.map id mask <$> (RegistrationNativePlatformSourceBuild.write helper request).run before =
      Prod.map id mask <$> (RegistrationNativePlatformSourceBuild.write helper request).run (mask before) := by
  funext previous
  simp only [RegistrationNativePlatformSourceBuild.write, map_apply, StateT.run, Functor.map_map,
    mask, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq]

omit primitive in
/-- The actual source response encoder preserves every external platform effect and reached state under uniform-only projection. -/
theorem encode_input
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (before : RegistrationServerRootCompiler.Local n) :
    Prod.map id mask <$> (RegistrationNativePlatformSourceBuild.encode writer view).run before =
      Prod.map id mask <$> (RegistrationNativePlatformSourceBuild.encode writer view).run (mask before) :=
  external_input _ before

omit primitive in
/-- Native installation and public effects retain their actual World/cache/counter and external-platform state under uniform-only projection. -/
theorem effects_input (selected : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformPairedServerService.nativeEffects (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins selected).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformPairedServerService.nativeEffects RegistrationNativePlatformMldsaProgram.coins
          selected).run (mask before) := by
  have native : RegistrationNativeKemCounterIndependence.Stable (mask (n := n) (Auxiliary := Auxiliary))
      (RegistrationServerPublicationWorldCompiler.effect selected) := by
    intro current
    have same := congrArg (fun computation => (fun result =>
        (result.1, {current with world := (result.2, current.world.2)})) <$> computation)
      (RegistrationNativeKemWorldEffects.effects_input selected current.world.1)
    simpa only [RegistrationServerPublicationWorldCompiler.effect, StateT.run, Functor.map_map,
      mask, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq] using same
  exact native_lift_input _ native before

omit primitive in
/-- The actual session AD hash retains its literal digest continuation, failures and complete projected Local/platform state. -/
theorem adHash_stable (pending : registration.ServerAdHash) :
    Stable (mask (n := n) (Auxiliary := Auxiliary))
      (RegistrationNativePlatformServerCompletion.adHash (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins pending) := by
  unfold RegistrationNativePlatformServerCompletion.adHash RegistrationNativePlatformServerCompletion.adHashWith RegistrationServerAdHash.runWith
  cases requested : pending.request with
  | fail error | div => exact pure_stable mask (fun _ => rfl) _
  | ok request =>
      exact bind_stable mask _ _
        (bind_stable mask _ _ (effects_input (.inr (.hash (RegistrationInputs.hashBytes request))))
          (fun digest => pure_stable mask (fun _ => rfl) (core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest))))
        (fun digest => pure_stable mask (fun _ => rfl) (pending.resume digest))

omit primitive in
/-- Actual response hash/signing preserves every chronological receipt and primitive/platform output under uniform-only projection. -/
theorem signing_input
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selected : RegistrationSigningShared.Spec.Domain) (before : RegistrationWorldAgreement.State n Auxiliary) :
    Prod.map id mask <$>
      (RegistrationNativePlatformServerCompletion.outgoing (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins sign selected).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins
          sign selected).run (mask before) := by
  have native : RegistrationNativeKemCounterIndependence.Stable (mask (n := n) (Auxiliary := Auxiliary))
      (RegistrationNativePlatformServerCompletion.nativeOutgoing sign selected) := by
    intro current
    have same := congrArg (fun computation => (fun result =>
        (result.1, {current with world := result.2})) <$> computation)
      (RegistrationNativeKemCompletionPrimitives.signing_input sign selected current.world)
    simpa only [RegistrationNativePlatformServerCompletion.nativeOutgoing, StateT.run, Functor.map_map,
      mask, RegistrationNativeKemCompletionPrimitives.signingMask, RegistrationNativeKemWorldUniform.mask,
      Prod.map, id_eq] using same
  exact native_lift_input _ native before

noncomputable def components (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :
    QueryImpl (RegistrationNativePlatformCtxCompletionProgram.Spec n)
      (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
  | .records query => RegistrationNativePlatformServerCompletion.records RegistrationNativePlatformMldsaProgram.coins setup codec query
  | .seal query => RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation query
  | .hash query => RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased query
  | .write query => RegistrationNativePlatformSourceBuild.write helper query
  | .signing query => RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins sign query
  | .encode current => RegistrationNativePlatformSourceBuild.encode writer current
  | .effect query => RegistrationNativePlatformPairedServerService.nativeEffects RegistrationNativePlatformMldsaProgram.coins query

/-- Every individual callback in the literal supplied-pending Build tree has its actual uniform-only projection law. -/
theorem query_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selected : (RegistrationNativePlatformCtxCompletionProgram.Spec n).Domain)
    (before : RegistrationServerRootCompiler.Local n) :
    Prod.map id mask <$> (components setup codec view failure allocation erased sign helper writer selected).run before =
      Prod.map id mask <$> (components setup codec view failure allocation erased sign helper writer selected).run (mask before) := by
  cases selected with
  | records query => exact records_input setup codec query before
  | «seal» query => exact sealing_input setup codec view failure allocation query before
  | hash query => exact hash_input setup codec erased query before
  | write query => exact write_input helper query before
  | signing query => exact signing_input sign query before
  | encode current => exact encode_input writer current before
  | effect query => exact effects_input query before

/-- The whole actual supplied-pending first-record/signing/publication/installation computation retains its complete projected Local/platform result, including every failure branch. -/
theorem completion_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (pending : registration.ServerInitialKdf)
    (before : RegistrationServerRootCompiler.Local n) :
    Prod.map id mask <$>
      (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        sign helper writer control pending).run before =
      Prod.map id mask <$>
        (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
          (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
          (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
          sign helper writer control pending).run (mask before) := by
  let implementation := components (n := n) setup codec view failure allocation erased sign helper writer
  have stable := program_stable mask (fun _ => rfl) implementation
    (query_input setup codec view failure allocation erased sign helper writer)
    (RegistrationNativePlatformCtxCompletionProgram.program control pending)
  have interpreted := RegistrationNativePlatformCtxCompletionProgram.interpret implementation control pending
  rw [interpreted] at stable
  exact stable before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.records_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.records_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.aead_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.aead_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.seal_query_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.seal_query_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.sealing_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.sealing_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.hash_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.hash_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.write_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.write_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.encode_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.encode_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.effects_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.effects_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.signing_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.signing_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.query_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.query_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.completion_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.completion_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.adHash_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform.adHash_stable
