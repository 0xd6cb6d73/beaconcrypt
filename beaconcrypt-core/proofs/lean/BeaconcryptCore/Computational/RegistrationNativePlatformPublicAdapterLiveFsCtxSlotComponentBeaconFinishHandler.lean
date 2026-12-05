-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBeaconDriverPrograms

/-! The complete actual Finish handler delegates preparation, saved-owner root/ordinary agreement and original first-record opening/post-processing on the same changing local and persistent states. Its source restores the complete native marginal; supported preservation separately retains every CTX coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

/-- Literal Finish preparation, saved-owner agreement and opening/post-processing use the original public query interface without a nonce-admission branch. -/
noncomputable def finishHandler (rootIndex index : Nat) (packet : Option registration.ResponsePacket) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source))
      (InitialOpening.BeaconM n source P KemSK)
  | .inl () => prepare setup index packet
  | .inr (owner, oneTime, .inl query) =>
      beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query
  | .inr (owner, _, .inr ready) => post setup.source index owner ready

/-- Every actual Finish query restores the complete original native marginal at the fixed payload decoder, with concrete callback laws supplied internally. -/
theorem finish_handler_source (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    (fun result => (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
      (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query).run owners).run
            environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH
          setup selected pairs publicKey challenge exposed wire rootIndex index packet query).run owners).run
            (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  rcases query with query | ⟨owner, oneTime, query⟩
  · cases query
    exact prepare_source setup RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)) setup.source world stop direction ordinal
      index packet owners environment before ctx held localMarkers
  · rcases query with query | ready
    · have law := beacon_driver_source setup selected pairs publicKey challenge exposed owner oneTime
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)) setup.source world stop direction ordinal
        rootIndex query owners environment before ctx held
      simpa only [Functor.map_map, id_map', finishHandler,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.AgreementSpec,
        OracleSpec.Range, OracleSpec.add_apply_inr, OracleSpec.add_apply_inl] using
          congrArg (fun work => Prod.fst <$> work) law
    · exact post_source setup wire world stop direction ordinal index owner ready owners environment before ctx held localMarkers

/-- Every actual Finish query supplies its complete reached prefix and detached marker locality from its concrete preparation, driver or opening continuation. -/
theorem finish_handler_prefix
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (query : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : ((((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((((finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query).run owners).run
          environment).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2.2 ∧
      Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
        result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  rcases query with query | ⟨owner, oneTime, query⟩
  · cases query
    exact prepare_prefix setup RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)) setup.source world stop direction ordinal
      index packet owners environment before ctx held localMarkers result supported
  · rcases query with query | ready
    · exact beacon_driver_prefix setup selected pairs publicKey challenge exposed owner oneTime
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)) setup.source world stop direction ordinal
        rootIndex query owners environment before ctx held localMarkers result supported
    · exact post_prefix (CellService.keyAt setup.source world (direction, ordinal)) setup.source.crypto
        setup.source world stop direction ordinal index owner ready owners environment before ctx held localMarkers result supported

private theorem finish_program_bind_run {B : Type}
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : InitialOpening.BeaconM n source P KemSK A)
    (next : A → InitialOpening.BeaconM n source P KemSK B)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal)
        ((((work >>= next).run owners).run environment).run before))).run ctx =
      (do let result ← (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              (((work.run owners).run environment).run before))).run ctx
          (simulateQ (Component.source decode ctxCrypto key)
            (simulateQ (evaluateCells crypto world stop direction ordinal)
              ((((next result.1.1.1.1).run result.1.1.1.2).run result.1.1.2).run result.1.2))).run result.2) := by
  simp only [simulateQ_bind, StateT.run_bind]

private abbrev NativeFinishResult (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  ((A × RegistrationNativeBeaconFrontend.State source) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.EnvH) ×
    (List (Option CellService.Handle) × RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK)

private def projectFinish (key : CtxKey)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)) :
    NativeFinishResult n source P KemSK A :=
  (((result.1.1.1.1, result.1.1.1.2), projectEnv key result.2.2.cache result.1.1.2),
    (result.1.2.1, projectState key result.2.2.cache result.1.2.2))

/-- Every adaptive program over the actual Finish interface restores its complete original native marginal, with all callback source and reached-prefix facts supplied internally. -/
theorem finish_program_source (wire : RegistrationNativeWire.Wire)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests) :
    let key := CellService.keyAt setup.source world (direction, ordinal)
    projectFinish key <$>
      (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto key)
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((simulateQ (finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet)
            work).run owners).run environment).run before))).run ctx =
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH
          setup selected pairs publicKey challenge exposed wire rootIndex index packet) work).run owners).run
            (projectEnv key ctx.2.cache environment)).run (before.1, projectState key ctx.2.cache before.2)) := by
  dsimp only
  let key := CellService.keyAt setup.source world (direction, ordinal)
  induction work using OracleComp.inductionOn generalizing owners environment before ctx with
  | pure value => rfl
  | query_bind query continuation ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rw [finish_program_bind_run, map_bind]
      let head := (simulateQ (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
        setup.source.crypto key) (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((((finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet query).run owners).run
            environment).run before))).run ctx
      let next : NativeFinishResult n source P KemSK
          ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)).Range query) →
          ProbComp (NativeFinishResult n source P KemSK A) := fun actual =>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH
            setup selected pairs publicKey challenge exposed wire rootIndex index packet)
              (continuation actual.1.1.1)).run actual.1.1.2).run actual.1.2).run actual.2)
      have headSource : projectFinish key <$> head = _ :=
        finish_handler_source setup selected pairs publicKey challenge exposed wire world stop direction ordinal
          rootIndex index packet query owners environment before ctx held localMarkers
      calc
        _ = (projectFinish key <$> head) >>= next := by
          rw [bind_map_left]
          apply bind_congr_of_forall_mem_support
          intro result supported
          have post := finish_handler_prefix setup selected pairs publicKey challenge exposed world stop direction ordinal
            rootIndex index packet query owners environment before ctx held localMarkers result supported
          exact ih result.1.1.1.1 result.1.1.1.2 result.1.1.2 result.1.2 result.2 post.1 post.2
        _ = _ := by
          rw [headSource]
          simp only [next, StateT.run_bind, simulateQ_bind]

/-- Every adaptive program over the actual Finish interface derives its complete reached prefix and detached marker locality from the same supported callback results. -/
theorem finish_program_prefix
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (rootIndex index : Nat) (packet : Option registration.ResponsePacket)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.Spec (mlSource := source)) A)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before.2)
    (localMarkers : Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
      before.2.1.1.server.world.world.primitive.2 environment.recordRequests)
    (result : (((A × RegistrationNativeBeaconFrontend.State source) × Env) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ
      (Component.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder setup.source.crypto
        (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((((simulateQ (finishHandler setup selected pairs publicKey challenge exposed rootIndex index packet) work).run owners).run
          environment).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2.2 ∧
      Cache.SourceLocal (CellService.keyAt setup.source world (direction, ordinal))
        result.1.2.2.1.1.server.world.world.primitive.2 result.1.1.2.recordRequests := by
  induction work using OracleComp.inductionOn generalizing owners environment before ctx result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run] at supported
      subst result
      exact ⟨held, localMarkers⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query] at supported
      rw [finish_program_bind_run] at supported
      obtain ⟨head, reached, continued⟩ := OracleComp.mem_support_bind_peel _ _ supported
      have post := finish_handler_prefix setup selected pairs publicKey challenge exposed world stop direction ordinal
        rootIndex index packet query owners environment before ctx held localMarkers head reached
      exact ih head.1.1.1.1 head.1.1.1.2 head.1.1.2 head.1.2 head.2 post.1 post.2 result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finishHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finishHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finishHandler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beaconDriver,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Material.openingCall]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finishHandler excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.finishHandlerH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.prepare_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.beacon_driver_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.post_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_prefix,
  OracleComp.bind_congr_of_forall_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_program_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconFinish.finish_handler_prefix,
  OracleComp.mem_support_bind_peel]
