-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformHashReceipt

/-! Actual source acceptance leaves the Server allocation counter unchanged through pin hashing, authentication, stateful replay reservation, agreement and one-use retention. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAcceptControl
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
variable {n : Nat} {Platform Value Next State ι KemSK Reader Response : Type} {base : OracleSpec ι}
private def serverCache (before : RegistrationServerFrontendCompiler.State n) := before.control

private def Keeps (cache : State → pqxdh.ServerState)
    (work : StateT State (StateT Platform ProbComp) Value) : Prop :=
  ∀ before previous result, result ∈ support ((work.run before).run previous) → cache result.1.2 = cache before

private theorem pure_keeps (cache : State → pqxdh.ServerState) (value : Value) :
    Keeps (Platform := Platform) cache (pure value) := by
  intro before previous result supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  cases supported
  rfl

private theorem bind_keeps (cache : State → pqxdh.ServerState)
    (work : StateT State (StateT Platform ProbComp) Value)
    (next : Value → StateT State (StateT Platform ProbComp) Next)
    (first : Keeps cache work) (rest : ∀ value, Keeps cache (next value)) : Keeps cache (work >>= next) := by
  intro before previous result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  exact (rest middle.1.1 middle.1.2 middle.2 result continued).trans (first before previous middle called)

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) : (observe <$> work) before = Prod.map observe id <$> work before := bind_pure_comp _ _
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl
private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let middle ← work before; next middle.1 middle.2) := rfl
private theorem get_apply {S : Type} {m : Type → Type} [Monad m] (before : S) :
    (get : StateT S m S) before = pure (before, before) := rfl

private theorem get_keeps : Keeps (serverCache (n := n))
    (get : StateT (RegistrationServerFrontendCompiler.State n) (StateT Platform ProbComp) _) := by
  intro before previous result supported
  simp only [StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  cases supported
  rfl

private theorem pin_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp)) :
    Keeps (serverCache (n := n)) (RegistrationNativePlatformSourceBuild.pin coins) := by
  intro before previous result supported
  simp only [RegistrationNativePlatformSourceBuild.pin, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner, _possible, same⟩ := supported
  cases same
  rfl

private theorem reserve_keeps (work : StateT Platform ProbComp Value) :
    Keeps (serverCache (n := n)) (StateT.lift work) := by
  intro before previous result supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨inner, _possible, same⟩ := supported
  cases same
  rfl

private theorem native_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (work : StateT (RegistrationServerFrontendCompiler.State n) ProbComp Value)
    (same : ∀ before result, result ∈ support (work.run before) → result.2.control = before.control) :
    Keeps serverCache (fun before => simulateQ coins (work.run before)) := by
  intro before previous result supported
  exact same before result.1 (RegistrationNativePlatformHashReceipt.native_support coins _ _ _ _ supported)

private theorem agree_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Keeps (serverCache (n := n)) (RegistrationNativePlatformServerSdk.liftNative coins
      (RegistrationServerNativeSource.agree setup checks representation created packet authenticated)) := by
  apply native_keeps
  intro before result supported
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨inner, _possible, same⟩ := supported
  cases same
  rfl

private theorem retain_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (accepted : agreement.ServerAgreement) :
    Keeps (serverCache (n := n)) (RegistrationNativePlatformServerSdk.liftNative coins
      (RegistrationServerNativeSource.retain created accepted)) := by
  apply native_keeps
  intro before result supported
  simp only [RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore, StateT.run] at supported
  cases consumed : RegistrationReplaySchedule.consume accepted before.consumed with
  | fail error | div =>
      simp only [consumed, map_pure, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      rfl
  | ok retained => rcases retained with ⟨token, history⟩; cases token <;>
      simp only [consumed, map_pure, support_pure, Set.mem_singleton_iff] at supported <;> cases supported <;> rfl

private theorem after_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (checks : Checks)
    (reserve : StateT Platform ProbComp Bool) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Keeps (serverCache (n := n)) (RegistrationNativePlatformServerSdk.afterAuthentication coins setup checks (StateT.lift reserve) representation created packet authenticated) := by
  unfold RegistrationNativePlatformServerSdk.afterAuthentication
  apply bind_keeps serverCache _ _ get_keeps
  intro before
  split
  · exact pure_keeps _ _
  · apply bind_keeps _ _ _ (reserve_keeps reserve)
    intro admitted
    cases admitted with
    | false => exact pure_keeps _ _
    | true =>
      apply bind_keeps _ _ _ (agree_keeps coins setup checks representation created packet authenticated)
      intro completed
      cases completed with
      | fail error | div => exact pure_keeps _ _
      | ok effect => cases effect <;> first
          | exact pure_keeps _ _
          | exact retain_keeps coins created _

attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program
  RegistrationAuthenticationShared.begin

private theorem authentication_keeps (coins : QueryImpl unifSpec (StateT Platform ProbComp))
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Keeps (serverCache (n := n)) (RegistrationNativePlatformSourceAccept.authenticate coins setup codec route verify pin packet) := by
  intro before previous result supported
  simp only [RegistrationNativePlatformSourceAccept.authenticate, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner, _possible, same⟩ := supported
  cases same
  rfl

private theorem after_pin (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (checks : Checks) (reserve : StateT Platform ProbComp Bool) (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (serverCache (n := n)) (RegistrationNativePlatformSourceAccept.afterPin coins setup codec checks (StateT.lift reserve) route verify representation created packet pin) := by
  unfold RegistrationNativePlatformSourceAccept.afterPin
  cases pin with
  | fail error | div => exact pure_keeps _ _
  | ok optional => cases optional with
    | none => exact pure_keeps _ _
    | some pin =>
      apply bind_keeps _ _ _ (authentication_keeps coins setup codec route verify pin packet)
      intro checked
      cases checked with
      | fail error | div => exact pure_keeps _ _
      | ok answer =>
        rcases answer with ⟨events, status⟩
        cases status with
        | Accepted authenticated => exact after_keeps coins setup checks reserve representation created packet authenticated
        | _ => exact pure_keeps _ _

/-- Recomputed pin, mandatory source authentication, replay, stateful reservation and token retention never rotate the configured Server pin. -/
theorem accept (coins : QueryImpl unifSpec (StateT Platform ProbComp)) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (checks : Checks) (reserve : StateT Platform ProbComp Bool) (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (before : RegistrationServerFrontendCompiler.State n) (previous : Platform)
    (result : (RustM (Option Nat) × RegistrationServerFrontendCompiler.State n) × Platform)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.accept coins setup codec checks reserve route verify representation created packet).run before).run previous)) :
    result.1.2.control = before.control := by
  apply bind_keeps serverCache _ _ (pin_keeps coins) (after_pin coins setup codec checks reserve route verify representation created packet) before previous result supported
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAcceptControl
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAcceptControl.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAcceptControl.accept
