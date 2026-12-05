-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentBuildFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildCompleteSource

/-! Complete component Build rejoins the returned frontend over its freshly reached complete Word and performs precisely the original current-only masks. Concrete all-cell frontend source and preservation supply every intermediate fact internally. Every provider, historical receipt, root cache and CTX poststate is retained at its stated full-support scope; source equality is a complete projected Word marginal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}
variable {I Reader Response : Type} {base : OracleSpec I}

/-- The actual complete component Build preserves the full reached prefix through its original frontend and fresh mask/commit/mask sequence. -/
theorem build_prefix
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (handle : Nat) (application : Option (Slice U8))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK) ×
      (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode setup.source.crypto
      (CellService.keyAt setup.source world (direction, ordinal)))
      (simulateQ (evaluateCells setup.source world stop direction ordinal)
        ((Build.build setup.source decode allocation credential reservePeer helper writer handle application).run before))).run ctx)) :
    PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) result.2 result.1.2 := by
  rw [Build.build_run] at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨body, bodySupported, continued⟩ := supported
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
  subst result
  exact BuildPreservation.frontend_rejoin_prefix _ body.2 body.1.1.2 body.1.2
    (frontend_prefix setup allocation credential reservePeer helper writer world stop direction ordinal
      decode handle application (frontendPart (maskNative before.1.1).server)
      ((maskNative before.1.1, before.1.2), before.2) ctx
      (BuildPreservation.mask_word_prefix _ ctx before held) body bodySupported)

section Native
variable [primitive : AdapterSealPrimitive.Operations]

/-- The complete actual component Build restores its original ABI and every reached Word coordinate at every selected cell, retaining the original current masks and fresh frontend merge. -/
theorem build_source
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (credential : RegistrationNativeMldsa.Credential source)
    (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv (CellService.keyAt setup.source world (direction, ordinal)) ctx before) :
    (fun result => (result.1.1,
      projectState (CellService.keyAt setup.source world (direction, ordinal)) result.2.2.cache result.1.2)) <$>
      (simulateQ (Component.source decode setup.source.crypto (CellService.keyAt setup.source world (direction, ordinal)))
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((Build.build setup.source decode allocation credential reservePeer helper writer handle application).run before))).run ctx =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH setup codec credential view failure allocation erased
            reservePeer helper writer handle application).run
            (projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before)) := by
  let key := CellService.keyAt setup.source world (direction, ordinal)
  let started : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have law := frontend_source setup codec view failure allocation erased credential reservePeer helper writer
    world stop direction ordinal converted length decode handle application
    (frontendPart (maskNative before.1.1).server) started ctx
    (BuildPreservation.mask_word_prefix key ctx before held)
  have transported := congrArg (fun actual =>
    (fun result =>
      let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH result.2.1.1
      let committed := {current with server :=
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH current.server result.1.2}
      (result.1.1, ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH committed,
        result.2.1.2), result.2.2))) <$> actual) law
  rw [Build.build_run, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.source_frontend_work_run]
  simp only [bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
  simp only [Functor.map_map, BuildPreservation.frontend_rejoin_source, started] at transported ⊢
  exact transported

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.frontend_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.source_frontend_work_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Build.build_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BuildFrontend.build_source excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_source_away,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.frontend_source_away,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildSource.ScheduleFresh]
