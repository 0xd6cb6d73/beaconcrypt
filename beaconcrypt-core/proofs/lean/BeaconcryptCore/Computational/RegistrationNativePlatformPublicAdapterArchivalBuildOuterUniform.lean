-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildUniform
/-! The actual outer Build keeps moved-token consumption, recomputed pin, sizing, occupancy, reservation and final commitment in their original order. Uniform-only projection changes no operational or shared-platform field. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeKemWorldAgreement (mask)
open RegistrationNativeKemServerState (maskServer)
open RegistrationNativePlatformViewStable (Stable pure_stable bind_stable program_stable map_stable)
variable {n : Nat} {I KemSK P Reader Response E Value Encoded : Type} {base : OracleSpec I}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem world_stable {A : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) A)
    (same : Stable mask work) :
    Stable maskServer (RegistrationNativePlatformServerSdk.world work) := by
  intro before
  have mapped := congrArg (fun computation =>
    (fun result => (result.1, {before with world := result.2})) <$> computation) (same before.world)
  simpa only [RegistrationNativePlatformServerSdk.world, StateT.run, Functor.map_map,
    maskServer, mask, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq] using mapped

private theorem commit_stable (result : RustM (RegistrationWorldServerCompletion.Result Encoded)) :
    Stable (maskServer (n := n)) (RegistrationNativePlatformServerSdk.commit (m := StateT P ProbComp) result) := by
  intro before
  cases result with
  | fail error | div =>
      simp only [RegistrationNativePlatformServerSdk.commit, StateT.run, map_pure,
        maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq]
  | ok result =>
      cases result <;> simp only [RegistrationNativePlatformServerSdk.commit, StateT.run, map_pure,
        maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq]

private theorem external_stable {A : Type} (work : StateT P ProbComp A) :
    Stable (maskServer (n := n)) (StateT.lift work) := by
  intro before
  funext previous
  simp only [map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map,
    maskServer, RegistrationNativeKemWorldUniform.mask, Prod.map, id_eq]

private theorem fromInitial_stable
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (finished : ∀ control pending, Stable mask (finish control pending))
    (control : pqxdh.ServerState) (pending : registration.ServerInitialKdf) :
    Stable maskServer (RegistrationNativePlatformCompletionSdk.fromInitial finish control pending) := by
  unfold RegistrationNativePlatformCompletionSdk.fromInitial
  exact bind_stable maskServer _ _ (world_stable _ (finished control pending))
    (fun result => commit_stable result)

private theorem afterOccupancy_stable
    (deriveAd : RegistrationNativePlatformCompletionSdk.AdHash n (StateT P ProbComp))
    (derived : ∀ pending, Stable maskServer (deriveAd pending))
    (reserve : StateT P ProbComp Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (finished : ∀ control pending, Stable mask (finish control pending))
    (control : pqxdh.ServerState) (lookup : peer.CompletionLookup) (occupied : Bool) :
    Stable maskServer (RegistrationNativePlatformCompletionSdk.afterOccupancy deriveAd (StateT.lift reserve) finish control lookup occupied) := by
  unfold RegistrationNativePlatformCompletionSdk.afterOccupancy
  cases resumed : lookup.resume occupied with
  | fail error | div => exact pure_stable maskServer (fun _ => rfl) _
  | ok result => cases result with
    | Err previous => exact pure_stable maskServer (fun _ => rfl) _
    | Ok pending =>
        apply bind_stable maskServer _ _ (derived pending)
        exact fun hashed => match hashed with
          | .fail _ => pure_stable maskServer (fun _ => rfl) _
          | .div => pure_stable maskServer (fun _ => rfl) _
          | .ok (.Err _) => pure_stable maskServer (fun _ => rfl) _
          | .ok (.Ok initial) => bind_stable maskServer _ _ (external_stable reserve)
              (fun admitted => match admitted with
                | false => pure_stable maskServer (fun _ => rfl) _
                | true => fromInitial_stable finish finished control initial)

private theorem afterPin_stable
    (deriveAd : RegistrationNativePlatformCompletionSdk.AdHash n (StateT P ProbComp))
    (derived : ∀ pending, Stable maskServer (deriveAd pending))
    (reserve : StateT P ProbComp Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Bool)
    (presented : ∀ key, Stable maskServer (present key))
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (finished : ∀ control pending, Stable mask (finish control pending))
    (control : pqxdh.ServerState) (token : peer.ConsumedRegistration) (application : Slice U8)
    (pinResult : RegistrationNativeServerPinRecompute.PinReply) :
    Stable maskServer (RegistrationNativePlatformCompletionSdk.afterPin deriveAd (StateT.lift reserve) present finish
      control token application pinResult) := by
  unfold RegistrationNativePlatformCompletionSdk.afterPin
  cases pinResult with
  | fail error | div => exact pure_stable maskServer (fun _ => rfl) _
  | ok result => cases result with
    | none => exact pure_stable maskServer (fun _ => rfl) _
    | some pin =>
        dsimp only
        cases lookupResult : peer.begin_completion_lookup control pin token application with
        | fail error | div => exact pure_stable maskServer (fun _ => rfl) _
        | ok result => cases result with
          | Err rejected => exact pure_stable maskServer (fun _ => rfl) _
          | Ok lookup =>
              dsimp only
              cases requested : lookup.request with
              | fail error | div => exact pure_stable maskServer (fun _ => rfl) _
              | ok keyId =>
                  dsimp only
                  cases sized : RegistrationServerSdkSource.preflight application keyId with
                  | false => exact pure_stable maskServer (fun _ => rfl) _
                  | true =>
                      apply bind_stable maskServer _ _ (presented keyId)
                      intro occupied
                      exact afterOccupancy_stable deriveAd derived reserve finish finished control lookup occupied

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl

private theorem complete_control {m : Type → Type} [Monad m] [LawfulMonad m]
    (deriveAd : RegistrationNativePlatformCompletionSdk.AdHash n m)
    (pin : StateT (RegistrationServerFrontendCompiler.State n) m RegistrationNativeServerPinRecompute.PinReply)
    (reserve : StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) m Bool)
    (finish : RegistrationNativePlatformCompletionSdk.Completion n m Encoded)
    (token : peer.ConsumedRegistration) (application : Slice U8) :
    RegistrationNativePlatformCompletionSdk.complete deriveAd pin reserve present finish token application = (do
      let control ← (fun before => pure (before.control, before) :
        StateT (RegistrationServerFrontendCompiler.State n) m pqxdh.ServerState)
      let current ← pin
      RegistrationNativePlatformCompletionSdk.afterPin deriveAd reserve present finish control token application current) := by
  funext before
  simp only [RegistrationNativePlatformCompletionSdk.complete, bind_apply, get_apply, pure_bind]

private theorem complete_stable
    (deriveAd : RegistrationNativePlatformCompletionSdk.AdHash n (StateT P ProbComp))
    (derived : ∀ pending, Stable maskServer (deriveAd pending))
    (pin : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) RegistrationNativeServerPinRecompute.PinReply)
    (pinned : Stable maskServer pin) (reserve : StateT P ProbComp Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Bool)
    (presented : ∀ key, Stable maskServer (present key))
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (finished : ∀ control pending, Stable mask (finish control pending))
    (token : peer.ConsumedRegistration) (application : Slice U8) :
    Stable maskServer (RegistrationNativePlatformCompletionSdk.complete deriveAd pin (StateT.lift reserve) present finish token application) := by
  rw [complete_control]
  apply bind_stable maskServer _ _
    (RegistrationNativePlatformViewStable.read_stable maskServer (fun _ => rfl) (fun before => before.control) (fun _ => rfl))
  intro control
  apply bind_stable maskServer _ _ pinned
  intro result
  exact afterPin_stable deriveAd derived reserve present presented finish finished control token application result

private theorem take_view (handle : Nat) (before : RegistrationServerFrontendCompiler.State n) :
    RegistrationServerSdkSource.take handle (maskServer before) =
      ((RegistrationServerSdkSource.take handle before).1, maskServer (RegistrationServerSdkSource.take handle before).2) := by
  unfold RegistrationServerSdkSource.take
  simp only [maskServer]
  cases before.sessions[handle]? with
  | none => rfl
  | some result => cases result <;> rfl

private theorem build_stable
    (deriveAd : RegistrationNativePlatformCompletionSdk.AdHash n (StateT P ProbComp))
    (derived : ∀ pending, Stable maskServer (deriveAd pending))
    (pin : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) RegistrationNativeServerPinRecompute.PinReply)
    (pinned : Stable maskServer pin) (reserve : StateT P ProbComp Bool)
    (present : U64 → StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Bool)
    (presented : ∀ key, Stable maskServer (present key))
    (finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) Encoded)
    (finished : ∀ control pending, Stable mask (finish control pending))
    (handle : Nat) (application : Option (Slice U8)) :
    Stable maskServer (RegistrationNativePlatformCompletionSdk.build deriveAd pin (StateT.lift reserve) present finish handle application) := by
  intro before
  have moved := take_view handle before
  cases taken : RegistrationServerSdkSource.take handle before with
  | mk selected current =>
      rw [taken] at moved
      cases selected with
      | none =>
          simp only [RegistrationNativePlatformCompletionSdk.build, StateT.run, taken, moved,
            map_pure, Prod.map, id_eq]
          rfl
      | some token => cases application with
        | none =>
            simp only [RegistrationNativePlatformCompletionSdk.build, StateT.run, taken, moved,
              map_pure, Prod.map, id_eq]
            rfl
        | some application =>
            simpa only [RegistrationNativePlatformCompletionSdk.build, StateT.run, taken, moved] using
              complete_stable deriveAd derived pin pinned reserve present presented finish finished token application current

/-- Literal peer occupancy retains the actual cache and platform state under uniform-only projection. -/
theorem present_input (keyId : U64) (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformCompletionSdk.nativePresent (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins keyId).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformCompletionSdk.nativePresent RegistrationNativePlatformMldsaProgram.coins keyId).run (maskServer before) :=
  world_stable _ (RegistrationNativePlatformPublicAdapterArchivalBuildUniform.effects_input (.inr (.peerPresent keyId))) before

variable [primitive : AdapterSealPrimitive.Operations]

/-- The complete actual current Build, including moved-token consumption and all pin/preflight/occupancy/reservation/seal/signing/writer failures, retains its operational and shared-platform result under uniform-only projection. -/
theorem build_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup codec
        view failure allocation erased reserve sign helper writer handle application).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup codec
          view failure allocation erased reserve sign helper writer handle application).run (maskServer before) := by
  let finish : RegistrationNativePlatformCompletionSdk.Completion n (StateT P ProbComp) (alloc.vec.Vec U8) :=
    RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
      sign helper writer
  have finished : ∀ control pending, Stable mask (finish control pending) :=
    RegistrationNativePlatformPublicAdapterArchivalBuildUniform.completion_input setup codec view failure allocation erased sign helper writer
  have same := build_stable
    (RegistrationNativePlatformCompletionSdk.nativeAdHash RegistrationNativePlatformMldsaProgram.coins)
    (fun pending => world_stable _ (RegistrationNativePlatformPublicAdapterArchivalBuildUniform.adHash_stable pending))
    (RegistrationNativePlatformSourceBuild.pin RegistrationNativePlatformMldsaProgram.coins)
    RegistrationNativePlatformPublicAdapterArchivalServerUniform.pin_input reserve
    (RegistrationNativePlatformCompletionSdk.nativePresent RegistrationNativePlatformMldsaProgram.coins)
    (fun key => present_input key) finish finished handle application before
  simpa only [RegistrationNativePlatformSourceSeal.build, RegistrationNativePlatformSourceBuild.buildSource, finish] using same

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.present_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.present_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.build_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.build_input
