-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk
import BeaconcryptCore.Computational.RegistrationNativeG3AuditWorldFrameProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept

/-! Actual pin/authentication/Server agreement/token leaves preserve the full source seed table and all role-use bits, through their original samplers and platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer
open PqxdhServerAuthExperiment (Setup Codec Checks)
open RegistrationServerFrontendCompiler (State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk (serverFields)
variable {n : Nat} {I KemSK Reader Response P A B : Type} {base : OracleSpec I}

abbrev Keeps (work : StateT (State n) (StateT P ProbComp) A) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.Keeps serverFields work

private theorem pure_keeps (value : A) : Keeps (n := n) (P := P) (pure value) := by
  intro before previous result next supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  rfl
private theorem bind_keeps (work : StateT (State n) (StateT P ProbComp) A)
    (next : A → StateT (State n) (StateT P ProbComp) B) (first : Keeps work) (later : ∀ value, Keeps (next value)) : Keeps (work >>= next) := by
  intro before previous result platform supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle,reached,continued⟩ := supported
  exact (later middle.1.1 middle.1.2 middle.2 result platform continued).trans (first before previous middle.1 middle.2 reached)
private theorem map_apply {S X Y : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem native_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) (work : StateT (State n) ProbComp A)
    (safe : ∀ before result, result ∈ support (work.run before) → serverFields result.2 = serverFields before) :
    Keeps (RegistrationNativePlatformServerSdk.liftNative coins work) := by
  intro before previous result next supported
  exact safe before result (RegistrationNativePlatformHashReceipt.native_support coins _ result previous next supported)

/-- Repeated actual stored-pin selection preserves the complete seed/use fields and its reached cache/platform result. -/
theorem pin (coins : QueryImpl unifSpec (StateT P ProbComp)) (_setup : Setup base KemSK) (_codec : Codec Reader Response) :
    Keeps (RegistrationNativePlatformSourceBuild.pin (n := n) coins) := by
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.pin coins

attribute [local irreducible] RegistrationWorldAuthentication.begin RegistrationAuthenticationExecutor.begin

private theorem authentication_allowed (crypto : Pqxdh.Crypto) (verify : MldsaTranscriptAuth.Verify)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) :
    AllQueriesSatisfy (simulateQ (RegistrationWorldAuthentication.callbacks (n := n) crypto verify) work) RegistrationNativeG3KnownWorldFrameCore.Allowed := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, allQueriesSatisfy_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    apply allQueriesSatisfy_bind _ ih
    cases query with
    | hash request =>
      simp only [RegistrationWorldAuthentication.callbacks, allQueriesSatisfy_query_bind_iff, allQueriesSatisfy_pure]
      exact ⟨(fun impossible => impossible),fun _ => trivial⟩
    | mldsa request | ed25519 request => simp only [RegistrationWorldAuthentication.callbacks, allQueriesSatisfy_pure]

/-- Actual Init Ed authentication uses only literal hash World effects and preserves the source seed/use fields on every branch. -/
theorem authenticate (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Keeps (RegistrationNativePlatformSourceAccept.authenticate (n := n) coins setup codec route verify pin packet) := by
  intro before previous result next supported
  simp only [RegistrationNativePlatformSourceAccept.authenticate, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner,called,same⟩ := supported
  cases same
  have actual := RegistrationNativePlatformHashReceipt.native_support coins
    ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before.world.world.1) inner.1 previous inner.2 called
  rw [RegistrationWorldAuthentication.begin] at actual
  have kept := RegistrationNativeG3AuditWorldFrameProgram.program_keeps setup codec route
    (RegistrationWorldAuthentication.program setup.source.crypto verify pin packet)
    (authentication_allowed setup.source.crypto verify (RegistrationAuthenticationExecutor.begin pin packet))
    before.world.world.1 inner.1 actual
  exact Prod.ext kept.1 kept.2

private theorem agreement_query {Auxiliary : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (primitive : QueryImpl RegistrationAgreementShared.PrimitiveSpec (StateT Auxiliary ProbComp))
    (query : RegistrationAgreementExecutor.Spec.Domain) (before : RegistrationWorldAgreement.State n Auxiliary)
    (result : RegistrationAgreementExecutor.Spec.Range query × RegistrationWorldAgreement.State n Auxiliary)
    (supported : result ∈ support ((RegistrationWorldAgreement.agreement source primitive query).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalSourceSeedLocal.fields result.2 =
      RegistrationNativePlatformPublicAdapterArchivalSourceSeedLocal.fields before := by
  simp only [RegistrationWorldAgreement.agreement, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨inner,_reached,same⟩ := supported
  cases same
  rfl

private theorem agreement_program {Auxiliary : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (primitive : QueryImpl RegistrationAgreementShared.PrimitiveSpec (StateT Auxiliary ProbComp))
    (work : OracleComp RegistrationAgreementExecutor.Spec A) (before : RegistrationWorldAgreement.State n Auxiliary)
    (result : A × RegistrationWorldAgreement.State n Auxiliary)
    (supported : result ∈ support ((simulateQ (RegistrationWorldAgreement.agreement source primitive) work).run before)) :
    RegistrationNativePlatformPublicAdapterArchivalSourceSeedLocal.fields result.2 =
      RegistrationNativePlatformPublicAdapterArchivalSourceSeedLocal.fields before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle,reached,continued⟩ := supported
    exact (ih middle.1 middle.2 continued).trans (agreement_query source primitive query before middle reached)

/-- Actual conversion/KEM/DH/root primitive outcomes retain seeds and used bits, including every failed or incomplete agreement. -/
theorem agree (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Keeps (RegistrationNativePlatformServerSdk.liftNative (n := n) coins (RegistrationServerNativeSource.agree setup checks representation created packet authenticated)) := by
  apply native_keeps
  intro before result supported
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨inner,reached,same⟩ := supported
  cases same
  exact agreement_program setup.source (RegistrationServerRoleBackend.native setup checks representation created.seed) _ before.world inner reached

/-- One-use token retention changes only the real consumed/session fields and preserves the whole source World seed/use fields. -/
theorem retain (coins : QueryImpl unifSpec (StateT P ProbComp)) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (accepted : agreement.ServerAgreement) :
    Keeps (RegistrationNativePlatformServerSdk.liftNative (n := n) coins (RegistrationServerNativeSource.retain created accepted)) := by
  apply native_keeps
  intro before result supported
  simp only [RegistrationServerNativeSource.retain, RegistrationServerNativeSource.sourceStep,
    RegistrationWorldServerFrontend.retain, RegistrationServerFrontendCompiler.restore,
    StateT.run] at supported
  split at supported <;> simp only [map_pure, mem_support_pure_iff] at supported <;> cases supported <;> rfl

private theorem get_keeps : Keeps (n := n) (P := P) (get : StateT (State n) (StateT P ProbComp) (State n)) := by
  intro before previous result next supported
  simp only [StateT.run_get, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  rfl

private theorem lift_keeps (work : StateT P ProbComp A) : Keeps (n := n) (StateT.lift work) := by
  intro before previous result next supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨inner,_reached,same⟩ := supported
  cases same
  rfl

private theorem after_authentication (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK) (checks : Checks)
    (reserve : StateT (State n) (StateT P ProbComp) Bool) (reserved : Keeps reserve)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Keeps (RegistrationNativePlatformServerSdk.afterAuthentication coins setup checks reserve representation created packet authenticated) := by
  unfold RegistrationNativePlatformServerSdk.afterAuthentication
  apply bind_keeps _ _ get_keeps
  intro current
  split
  · exact pure_keeps _
  · apply bind_keeps _ _ reserved
    intro admitted
    cases admitted with
    | false => exact pure_keeps _
    | true =>
      apply bind_keeps _ _ (agree coins setup checks representation created packet authenticated)
      intro completed
      cases completed with
      | fail error | div => exact pure_keeps _
      | ok completed =>
        cases completed <;> try exact pure_keeps _
        rename_i accepted
        exact retain coins created accepted

private theorem after_pin (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (checks : Checks) (reserve : StateT (State n) (StateT P ProbComp) Bool) (reserved : Keeps reserve)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (packet : registration.InitPacket) (reply : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (RegistrationNativePlatformSourceAccept.afterPin coins setup codec checks reserve route verify representation created packet reply) := by
  cases reply with
  | fail error | div => exact pure_keeps _
  | ok reply => cases reply with
    | none => exact pure_keeps _
    | some pin =>
      unfold RegistrationNativePlatformSourceAccept.afterPin
      apply bind_keeps _ _ (authenticate coins setup codec route verify pin packet)
      intro checked
      cases checked with
      | fail error | div => exact pure_keeps _
      | ok checked =>
        rcases checked with ⟨events, authentication⟩
        cases authentication <;> try exact pure_keeps _
        rename_i authenticated
        exact after_authentication coins setup checks reserve reserved representation created packet authenticated

/-- The complete actual pin/authentication/replay/reservation/agreement/one-use Accept preserves seed/use fields for every native and platform outcome. -/
theorem accept (coins : QueryImpl unifSpec (StateT P ProbComp)) (setup : Setup base KemSK)
    (codec : Codec Reader Response) (checks : Checks) (reserve : StateT P ProbComp Bool)
    (route : RawCtxServerRouting.SenderDecoder) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (packet : registration.InitPacket) :
    Keeps (RegistrationNativePlatformSourceAccept.accept (n := n) coins setup codec checks reserve route verify representation created packet) := by
  unfold RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceAccept.acceptWith
  exact bind_keeps _ _ (pin coins setup codec)
    (after_pin coins setup codec checks (StateT.lift reserve) (lift_keeps reserve) route verify representation created packet)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.pin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.authenticate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.authenticate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.agree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.accept
