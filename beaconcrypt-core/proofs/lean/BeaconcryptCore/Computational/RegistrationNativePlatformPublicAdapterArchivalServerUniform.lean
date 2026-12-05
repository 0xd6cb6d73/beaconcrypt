-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Computational.RegistrationNativeKemWorldAuthentication
import BeaconcryptCore.Computational.RegistrationNativeKemWorldAgreement
import BeaconcryptCore.Computational.RegistrationNativeKemCounterIndependence
/-! The actual current Server pin, authentication, reservation and agreement path retains its complete shared platform and primitive state under a uniform-only analysis projection. These are local functional equalities, with no cryptographic or whole-run correspondence premise. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform
open PqxdhServerAuthExperiment (Setup Checks Codec)
open RegistrationNativeKemServerState (maskServer)
variable {n : Nat} {I KemSK P Reader Response : Type} {base : OracleSpec I}

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem native_pin_input (binding : pqxdh.ServerBinding) (publicKey : Std.Array U8 1952#usize)
    (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeKemWorldUniform.mask <$>
      (RegistrationNativeServerPinRecompute.native binding publicKey).run before =
      Prod.map id RegistrationNativeKemWorldUniform.mask <$>
        (RegistrationNativeServerPinRecompute.native binding publicKey).run (RegistrationNativeKemWorldUniform.mask before) := by
  simp only [RegistrationNativeServerPinRecompute.native_run, map_pure, Prod.map, id_eq,
    RegistrationNativeKemWorldUniform.mask_idempotent]

private def Stable {S X : Type} (projection : S → S) (work : StateT S (StateT P ProbComp) X) : Prop :=
  ∀ before, Prod.map id projection <$> work.run before =
    Prod.map id projection <$> work.run (projection before)

private theorem pure_stable {S X : Type} (projection : S → S)
    (idempotent : ∀ before, projection (projection before) = projection before) (value : X) :
    Stable (P := P) projection (pure value) := by
  intro before
  simp only [StateT.run_pure, map_pure, Prod.map, id_eq, idempotent]

private theorem bind_stable {S X Y : Type} (projection : S → S)
    (work : StateT S (StateT P ProbComp) X) (next : X → StateT S (StateT P ProbComp) Y)
    (first : Stable projection work) (following : ∀ value, Stable projection (next value)) :
    Stable projection (work >>= next) := by
  intro before
  simp only [StateT.run_bind, map_bind]
  calc
    _ = work.run before >>= fun result => Prod.map id projection <$> (next result.1).run (projection result.2) := by
      apply bind_congr
      intro result
      exact following result.1 result.2
    _ = (Prod.map id projection <$> work.run before) >>= fun result => Prod.map id projection <$> (next result.1).run result.2 := by
      rw [bind_map_left]
      rfl
    _ = (Prod.map id projection <$> work.run (projection before)) >>= fun result => Prod.map id projection <$> (next result.1).run result.2 := by
      rw [first before]
    _ = work.run (projection before) >>= fun result => Prod.map id projection <$> (next result.1).run (projection result.2) := by
      rw [bind_map_left]
      rfl
    _ = _ := by
      apply bind_congr
      intro result
      exact (following result.1 result.2).symm

private theorem external_stable {S X : Type} (projection : S → S)
    (idempotent : ∀ before, projection (projection before) = projection before) (work : StateT P ProbComp X) :
    Stable projection (StateT.lift work) := by
  intro before
  funext previous
  simp only [map_apply, StateT.run, StateT.lift, bind_pure_comp,
    Functor.map_map, Prod.map, id_eq, idempotent]

private theorem native_stable {X : Type} (work : StateT (RegistrationServerFrontendCompiler.State n) ProbComp X)
    (same : RegistrationNativeKemCounterIndependence.Stable maskServer work) :
    Stable (P := P) maskServer (RegistrationNativePlatformServerSdk.liftNative
      RegistrationNativePlatformMldsaProgram.coins work) := by
  intro before
  funext previous
  have lifted := congrArg (fun computation => (fun result => (result, previous)) <$> computation) (same before)
  simpa only [RegistrationNativePlatformServerSdk.liftNative, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq] using lifted

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let middle ← work before; next middle.1 middle.2) := rfl
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl
private theorem get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl
private def readConsumed : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) RegistrationReplaySchedule.State :=
  fun before => pure (before.consumed, before)

private theorem read_stable : Stable (P := P) maskServer (readConsumed (n := n)) := by
  intro before
  simp only [readConsumed, StateT.run, map_pure, Prod.map, id_eq,
    maskServer, RegistrationNativeKemWorldUniform.mask]

attribute [local irreducible] RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain

private theorem after_shape (setup : Setup base KemSK) (checks : Checks) (reserve : StateT P ProbComp Bool)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    RegistrationNativePlatformServerSdk.afterAuthentication (n := n) RegistrationNativePlatformMldsaProgram.coins setup checks (StateT.lift reserve)
      representation created packet authenticated = (do
        let consumed ← readConsumed
        if consumed.contains (RegistrationReplaySchedule.identifier authenticated) then pure (.ok none)
        else do
          let admitted ← StateT.lift reserve
          if admitted then do
            let completed ← RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
              (RegistrationServerNativeSource.agree setup checks representation created packet authenticated)
            match completed with
            | .fail error => pure (.fail error)
            | .div => pure .div
            | .ok (.ServerComplete accepted) =>
              RegistrationNativePlatformServerSdk.liftNative RegistrationNativePlatformMldsaProgram.coins
                (RegistrationServerNativeSource.retain created accepted)
            | .ok _ => pure (.ok none)
          else pure (.ok none)) := by
  funext before previous
  simp only [RegistrationNativePlatformServerSdk.afterAuthentication, readConsumed, bind_apply, get_apply, pure_apply, pure_bind]
  congr 1

/-- Recomputing the actual Server pin preserves the reached CTX cache and complete external state under uniform-only projection. -/
theorem pin_input (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformSourceBuild.pin (m := StateT P ProbComp) RegistrationNativePlatformMldsaProgram.coins).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformSourceBuild.pin RegistrationNativePlatformMldsaProgram.coins).run (maskServer before) := by
  let assemble (result : RegistrationNativeServerPinRecompute.PinReply × PqxdhRecordLiftWorld.State n) :=
    (result.1, {before with world := {before.world with world := (result.2, before.world.world.2)}})
  have same := congrArg (Functor.map assemble)
    (native_pin_input before.pin.binding before.pin.public_key before.world.world.1)
  funext previous
  have lifted := congrArg (fun computation => (fun result => (result, previous)) <$> computation) same
  simpa only [RegistrationNativePlatformSourceBuild.pin, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map,
    maskServer, RegistrationNativeKemWorldUniform.mask, assemble, Prod.map, id_eq] using lifted

/-- Actual current Init authentication keeps the full primitive cache/history and shared external state under uniform-only projection. -/
theorem authentication_input (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformSourceAccept.authenticate (m := StateT P ProbComp)
        RegistrationNativePlatformMldsaProgram.coins setup codec route verify pin packet).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformSourceAccept.authenticate RegistrationNativePlatformMldsaProgram.coins
          setup codec route verify pin packet).run (maskServer before) := by
  let assemble (result : RustM (List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event × registration.InitAuthentication) ×
      PqxdhRecordLiftWorld.State n) :=
    (result.1, {before with world := {before.world with world := (result.2, before.world.world.2)}})
  have same := congrArg (Functor.map assemble)
    (RegistrationNativeKemWorldAuthentication.begin_input setup codec route verify pin packet before.world.world.1)
  funext previous
  have lifted := congrArg (fun computation => (fun result => (result, previous)) <$> computation) same
  simpa only [RegistrationNativePlatformSourceAccept.authenticate, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map,
    maskServer, RegistrationNativeKemWorldUniform.mask, assemble, Prod.map, id_eq] using lifted

/-- The actual replay/reservation/agreement/retention suffix preserves every failure and terminal primitive/platform state under uniform-only projection. -/
theorem afterAuthentication_input (setup : Setup base KemSK) (checks : Checks)
    (reserve : StateT P ProbComp Bool)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformServerSdk.afterAuthentication RegistrationNativePlatformMldsaProgram.coins setup checks
        (StateT.lift reserve) representation created packet authenticated).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformServerSdk.afterAuthentication RegistrationNativePlatformMldsaProgram.coins setup checks
          (StateT.lift reserve) representation created packet authenticated).run (maskServer before) := by
  have stable : Stable (maskServer (n := n))
      (RegistrationNativePlatformServerSdk.afterAuthentication RegistrationNativePlatformMldsaProgram.coins setup checks
        (StateT.lift reserve) representation created packet authenticated) := by
    rw [after_shape]
    apply bind_stable maskServer _ _ read_stable
    intro consumed
    split
    · exact pure_stable maskServer (fun _ => rfl) _
    · apply bind_stable maskServer _ _ (external_stable maskServer (fun _ => rfl) reserve)
      intro admitted
      cases admitted with
      | false => exact pure_stable maskServer (fun _ => rfl) _
      | true =>
          apply bind_stable maskServer _ _
            (native_stable _ (RegistrationNativeKemWorldAgreement.native_agree_input setup checks representation created packet authenticated))
          intro completed
          cases completed with
          | fail error => exact pure_stable maskServer (fun _ => rfl) _
          | div => exact pure_stable maskServer (fun _ => rfl) _
          | ok result =>
              cases result <;> first
                | exact pure_stable maskServer (fun _ => rfl) _
                | exact native_stable _ (RegistrationNativeKemWorldAgreement.native_retain_input created _)
  exact stable before

/-- Actual authentication rejection and the complete accepted suffix retain their literal reached states under uniform-only projection. -/
theorem afterPin_input (setup : Setup base KemSK) (codec : Codec Reader Response) (checks : Checks)
    (reserve : StateT P ProbComp Bool)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (packet : registration.InitPacket)
    (pinResult : RegistrationNativeServerPinRecompute.PinReply)
    (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformSourceAccept.afterPin RegistrationNativePlatformMldsaProgram.coins setup codec checks
        (StateT.lift reserve) route verify representation created packet pinResult).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformSourceAccept.afterPin RegistrationNativePlatformMldsaProgram.coins setup codec checks
          (StateT.lift reserve) route verify representation created packet pinResult).run (maskServer before) := by
  have stable : Stable (maskServer (n := n))
      (RegistrationNativePlatformSourceAccept.afterPin RegistrationNativePlatformMldsaProgram.coins setup codec checks
        (StateT.lift reserve) route verify representation created packet pinResult) := by
    cases pinResult with
    | fail error => exact pure_stable maskServer (fun _ => rfl) _
    | div => exact pure_stable maskServer (fun _ => rfl) _
    | ok selected => cases selected with
      | none => exact pure_stable maskServer (fun _ => rfl) _
      | some pin =>
          dsimp only [RegistrationNativePlatformSourceAccept.afterPin]
          apply bind_stable maskServer _ _ (authentication_input setup codec route verify pin packet)
          intro checked
          cases checked with
          | fail error => exact pure_stable maskServer (fun _ => rfl) _
          | div => exact pure_stable maskServer (fun _ => rfl) _
          | ok result =>
              rcases result with ⟨events, decision⟩
              cases decision <;> first
                | exact pure_stable maskServer (fun _ => rfl) _
                | exact afterAuthentication_input setup checks reserve representation created packet _
  exact stable before

/-- The complete actual current Accept path, including pin/authentication rejection and every replay/reservation/primitive failure, preserves its operational and external state under uniform-only projection. -/
theorem accept_input (setup : Setup base KemSK) (codec : Codec Reader Response) (checks : Checks)
    (reserve : StateT P ProbComp Bool)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (packet : registration.InitPacket)
    (before : RegistrationServerFrontendCompiler.State n) :
    Prod.map id maskServer <$>
      (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup codec checks
        reserve route verify representation created packet).run before =
      Prod.map id maskServer <$>
        (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup codec checks
          reserve route verify representation created packet).run (maskServer before) := by
  have stable : Stable (maskServer (n := n))
      (RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformMldsaProgram.coins setup codec checks
        reserve route verify representation created packet) := by
    unfold RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceAccept.acceptWith
    exact bind_stable maskServer _ _ pin_input
      (fun result => afterPin_input setup codec checks reserve route verify representation created packet result)
  exact stable before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.pin_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.pin_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.authentication_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.authentication_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.afterAuthentication_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.afterAuthentication_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.afterPin_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.afterPin_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.accept_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalServerUniform.accept_input
