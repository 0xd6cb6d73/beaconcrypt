-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotBuildFrontendSource

/-! The complete Build source comparison uses the literal native wrapper and commits returned frontend metadata over its actual reached Word. Original masks, provider state, historical receipts and root cache remain complete. The selected first-cell component-mode case required by coordinator1187 is separate from the checked-mode noninitial coordinate case proved here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

private theorem source_get_run
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH.run before =
      pure (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1,
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, map_pure]

private theorem source_put_run
    (after : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.NativeH n source P)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH after).run before =
      pure ((), ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH after, before.1.2), before.2)) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH,
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.nativeWorkH, StateT.run, map_pure]

/-- The literal original frontend wrapper rejoins only returned frontend fields over the complete actual body poststate and performs its original current-only masks. -/
theorem source_frontend_work_run {A : Type}
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendWorkH work).run before =
      (do
        let started := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1
        let result ← (work.run (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPartH started.server)).run
          ((started, before.1.2), before.2)
        let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH result.2.1.1
        let committed := {current with server :=
          RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH current.server result.1.2}
        pure (result.1.1, ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH committed,
          result.2.1.2), result.2.2))) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendWorkH, StateT.run_bind,
    source_get_run, source_put_run, StateT.run_pure, pure_bind]

section Native
variable {I Reader Response : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]

/-- Actual complete REAL Build restores the original ABI and every reached Word coordinate in the noninitial coordinate case, with only the local incoming initialized prefix. -/
theorem build_source_away
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure : primitive.Error)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (decode : RawDecoder) (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (away : direction ≠ .serverToBeacon ∨ ordinal ≠ 0)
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
      (simulateQ (Known.source true decode setup.source.crypto (CellService.keyAt setup.source world (direction, ordinal)))
        (simulateQ (evaluateCells setup.source world stop direction ordinal)
          ((Build.build setup.source decode allocation credential reservePeer helper writer handle application).run before))).run ctx =
      (fun result => (some result.1, result.2)) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH setup codec credential view failure allocation erased
            reservePeer helper writer handle application).run
            (projectState (CellService.keyAt setup.source world (direction, ordinal)) ctx.2.cache before)) := by
  let key := CellService.keyAt setup.source world (direction, ordinal)
  let started : State n source P KemSK := ((maskNative before.1.1, before.1.2), before.2)
  have law := frontend_source_away setup codec view failure allocation erased credential reservePeer helper writer
    world stop direction ordinal converted length decode away handle application
    (frontendPart (maskNative before.1.1).server) started ctx
    (BuildPreservation.mask_word_prefix key ctx before held)
  have transported := congrArg (fun actual =>
    (fun result =>
      let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH result.2.1.1
      let committed := {current with server :=
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH current.server result.1.2}
      (result.1.1, ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH committed,
        result.2.1.2), result.2.2))) <$> actual) law
  rw [Build.build_run, RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH, source_frontend_work_run]
  simp only [bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
  simp only [Functor.map_map, BuildPreservation.frontend_rejoin_source, started] at transported ⊢
  exact transported

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.source_frontend_work_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.source_frontend_work_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_source_away' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_source_away

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.source_frontend_work_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendWorkH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.getNativeH,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.putNativeH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_source_away includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.frontend_source_away,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.build_source_away includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildFrontend.source_frontend_work_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.buildH]
