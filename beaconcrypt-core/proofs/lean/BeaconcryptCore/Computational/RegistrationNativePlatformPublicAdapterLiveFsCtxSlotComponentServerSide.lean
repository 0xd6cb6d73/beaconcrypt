-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentServerAuthentication

/-! Actual Accept side callbacks retain original replay-aware reference retention, stateful reservation, authentication and native view/tick/pin boundaries. Full returned frontend fields commit over the same reached Word with the original masks; provider, historical receipts, root cache and CTX retain their actual states, without a caller body or source certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}

private def frontendCommit (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) : State n source P KemSK :=
  let current := maskNative before.1.1
  ((maskNative {current with server := withFrontend current.server frontend}, before.1.2), before.2)

private noncomputable def frontendP
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A) :
    ServiceM n source P KemSK A :=
  frontendWork fun before => StateT.lift (simulateQ ctxQueries (simulateQ Known.coin (work.run before)))

private theorem lifted_run (work : OracleComp ServiceSpec A) (before : State n source P KemSK) :
    (StateT.lift work : ServiceM n source P KemSK A).run before =
      (fun value => (value, before)) <$> work := by
  simpa only [bind_pure_comp] using StateT.run_lift work before

private theorem frontend_p_run
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : State n source P KemSK) :
    (frontendP work).run before =
      (fun result => (result.1, frontendCommit result.2 ((maskNative before.1.1, before.1.2), before.2))) <$>
        simulateQ ctxQueries (simulateQ Known.coin
          (work.run (frontendPart (maskNative before.1.1).server))) := by
  rw [frontendP, frontend_work_run]
  simp only [StateT.run, StateT.lift, bind_pure_comp, Functor.map_map]
  rfl

private noncomputable def nativeFrontendP
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM (n := n) (source := source) (P := P) (KemSK := KemSK) A :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendWorkH fun before => StateT.lift
    (simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins (work.run before))

private def nativeFrontendCommit (frontend : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK :=
  let current := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1
  ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH {current with server := RegistrationNativePlatformPublicAdapterLiveFsHandleWord.withFrontendH current.server frontend}, before.1.2), before.2)

private theorem native_lifted_run (work : OracleComp (CellService.Spec + unifSpec) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (StateT.lift work : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.HM
      (n := n) (source := source) (P := P) (KemSK := KemSK) A).run before =
      (fun value => (value, before)) <$> work := by
  simpa only [bind_pure_comp] using StateT.run_lift work before

private theorem native_frontend_p_run
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.StateH n source P KemSK) :
    (nativeFrontendP work).run before =
      (fun result => (result.1, nativeFrontendCommit result.2
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1, before.1.2), before.2))) <$>
          simulateQ RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coins
            (work.run (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.frontendPartH
              (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.maskNativeH before.1.1).server)) := by
  rw [nativeFrontendP, BuildFrontend.source_frontend_work_run]
  simp only [StateT.run, StateT.lift, bind_pure_comp, Functor.map_map]
  rfl

private theorem frontend_p_component_run
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((frontendP work).run before))).run ctx =
      (fun result => ((result.1, frontendCommit result.2 ((maskNative before.1.1, before.1.2), before.2)), ctx)) <$>
        work.run (frontendPart (maskNative before.1.1).server) := by
  rw [frontend_p_run]
  simp only [simulateQ_map, evaluate_ctx, StateT.run_map]
  rw [coin_program_source]
  simp only [Functor.map_map]

private theorem frontend_p_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((frontendP work).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((nativeFrontendP work).run (projectState key ctx.2.cache before)) := by
  rw [frontend_p_component_run, native_frontend_p_run]
  simp only [simulateQ_map, original_coins_source, Functor.map_map]
  rfl

private theorem frontend_p_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (work : StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State ProbComp A)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (A × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((frontendP work).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 := by
  rw [frontend_p_component_run, support_map] at supported
  obtain ⟨actual, _reached, rfl⟩ := supported
  exact BuildPreservation.frontend_rejoin_prefix key ctx actual.2
    ((maskNative before.1.1, before.1.2), before.2) (BuildPreservation.mask_word_prefix key ctx before held)

/-- Replay-aware one-use retention runs the original reference-store transition and fresh frontend wrapper with every Rust/replay and reached-state branch intact. -/
noncomputable def retain (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) :
    ServiceM n source P KemSK (RustM (Option Nat)) :=
  frontendP (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready)

/-- Actual reference retention restores the full original Word and unchanged CTX on every outcome without a caller invariant, frame or source certificate. -/
theorem retain_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) :
    (fun result => ((result.1.1, projectState key result.2.2.cache result.1.2), result.2)) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal) ((retain ready).run before))).run ctx =
      (fun result => (result, ctx)) <$>
        simulateQ (CellService.impl crypto world stop + CellService.coins)
          ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.retainReferenceH ready).run
            (projectState key ctx.2.cache before)) :=
  frontend_p_source decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready) before ctx

/-- Every actual retained or replay-refused result derives its full reached combined prefix internally through the same frontend transition and original masks. -/
theorem retain_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (before : State n source P KemSK) (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState)
    (held : PrefixInv key ctx before)
    (result : (RustM (Option Nat) × State n source P KemSK) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((retain ready).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2 :=
  frontend_p_prefix decode ctxCrypto key crypto world stop direction ordinal
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained ready) before ctx held result supported

private noncomputable def observeSide (work : ServiceM n source P KemSK A) :
    StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A := fun before =>
  (fun result => (result.1, (before.1, result.2))) <$> work.run before.2

private theorem observe_side_run (work : ServiceM n source P KemSK A)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    (observeSide work).run before = (fun result => (result.1, (before.1, result.2))) <$> work.run before.2 := rfl

section Side
variable {I : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (reserveRegistration : StateT P ProbComp Bool)

/-- Literal Accept side dispatch keeps actual control/consumed/pin reads, parsed-accept tick, pin-bound authentication and stateful reservation, preserving the same per-call observations. -/
noncomputable def side : QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary
    (StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec))
  | .view => observeSide do
      let before ← getNative
      pure (⟨before.server.control, before.server.consumed⟩ : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.View)
  | .tick => observeSide do
      let before ← getNative
      putNative {before with parsedAccepts := before.parsedAccepts + 1}
  | .pin => observeSide do
      let before ← getNative
      pure (.ok (.Some before.server.pin))
  | .authenticate pin packet => observeSide (authentication setup.source.crypto source.verify pin packet)
  | .reserve => observeSide (platformWork reserveRegistration)

/-- Every actual Accept side reply restores the complete original observed native Word marginal, with actual authentication/reservation callbacks supplied internally and only incoming local Prefix. -/
theorem side_source
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2) :
    (fun result => (result.1.1, (result.1.2.1, projectState key result.2.2.cache result.1.2.2))) <$>
      (simulateQ (Component.source decode ctxCrypto key)
        (simulateQ (evaluateCells crypto world stop direction ordinal)
          ((side setup reserveRegistration query).run before))).run ctx =
      simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH setup reserveRegistration query).run
          (before.1, projectState key ctx.2.cache before.2)) := by
  cases query with
  | view =>
      simp only [side, observe_side_run, StateT.run_bind, get_native_run, pure_bind, StateT.run_pure, map_pure,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run]
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | tick =>
      simp only [side, observe_side_run, StateT.run_bind, get_native_run, put_native_run, pure_bind, map_pure,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.put_native_run]
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | pin =>
      simp only [side, observe_side_run, StateT.run_bind, get_native_run, pure_bind, StateT.run_pure, map_pure,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.get_native_run]
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | authenticate pin packet =>
      have law := authentication_source setup.source.crypto source.verify pin packet
        decode ctxCrypto key crypto world stop direction ordinal before.2 ctx held
      have mapped := congrArg (fun actual => (fun result => (result.1, (before.1, result.2))) <$> actual) law
      simpa only [side, observe_side_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        simulateQ_map, StateT.run_map, Functor.map_map] using mapped
  | reserve =>
      have law := platform_work_source decode ctxCrypto key crypto world stop direction ordinal reserveRegistration before.2 ctx
      have mapped := congrArg (fun actual => (fun result => (result.1.1, (before.1, result.1.2))) <$> actual) law
      simpa only [side, observe_side_run,
        RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH,
        RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.lift_observed_run,
        simulateQ_map, StateT.run_map, Functor.map_map] using mapped

attribute [local irreducible] side authentication authenticationCalls RegistrationAuthenticationExecutor.begin

/-- Every actual Accept side outcome preserves its full combined prefix, including failed authentication and stateful reservation, with reached facts supplied internally from the same support. -/
theorem side_prefix
    (decode : RawDecoder) (ctxCrypto : Pqxdh.Crypto) (key : CtxKey)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (ctx : Nat × AdaptiveCtxDynamicKnownKeys.SourceState) (held : PrefixInv key ctx before.2)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Boundary.Range query ×
      (List (Option CellService.Handle) × State n source P KemSK)) × (Nat × AdaptiveCtxDynamicKnownKeys.SourceState)))
    (supported : result ∈ support ((simulateQ (Component.source decode ctxCrypto key)
      (simulateQ (evaluateCells crypto world stop direction ordinal) ((side setup reserveRegistration query).run before))).run ctx)) :
    PrefixInv key result.2 result.1.2.2 := by
  cases query with
  | view =>
      simp only [side, observe_side_run, StateT.run_bind, get_native_run, pure_bind, StateT.run_pure, map_pure,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact BuildPreservation.mask_word_prefix key ctx before.2 held
  | tick =>
      simp only [side, observe_side_run, StateT.run_bind, get_native_run, put_native_run, pure_bind, map_pure,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      let current : State n source P KemSK := ((maskNative before.2.1.1, before.2.1.2), before.2.2)
      have currentHeld : PrefixInv key ctx current := BuildPreservation.mask_word_prefix key ctx before.2 held
      let updated : State n source P KemSK :=
        (({current.1.1 with parsedAccepts := current.1.1.parsedAccepts + 1}, current.1.2), current.2)
      have updatedHeld : PrefixInv key ctx updated := currentHeld
      exact BuildPreservation.mask_word_prefix key ctx updated updatedHeld
  | pin =>
      simp only [side, observe_side_run, StateT.run_bind, get_native_run, pure_bind, StateT.run_pure, map_pure,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact BuildPreservation.mask_word_prefix key ctx before.2 held
  | authenticate pin packet =>
      simp only [side, observe_side_run, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, reached, resultEq⟩ := supported
      rw [← resultEq]
      exact authentication_prefix setup.source.crypto source.verify pin packet
        decode ctxCrypto key crypto world stop direction ordinal before.2 ctx held actual reached
  | reserve =>
      simp only [side, observe_side_run, simulateQ_map, StateT.run_map, support_map] at supported
      obtain ⟨actual, reached, resultEq⟩ := supported
      rw [← resultEq]
      exact platform_work_prefix decode ctxCrypto key crypto world stop direction ordinal reserveRegistration before.2 ctx held actual reached

end Side
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_prefix

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.retained,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.frontendWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Known.coin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.retainReferenceH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.coin_program_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.original_coins_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.retain_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.frontend_rejoin_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.platformWork,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.getNative,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.putNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.projectState,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.serverSideH]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_source]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.side_prefix includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ServerAccept.authentication_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.platform_work_prefix,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.BuildPreservation.mask_word_prefix]
