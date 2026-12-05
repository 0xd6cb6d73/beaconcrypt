-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Refinement.AdapterPublicServerRetain
/-! The complete actual Accept operation introduces no new established stream. The same mandatory authentication, replay, reservation and agreement control paths preserve exact administrative slot inheritance with their real poststates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept
attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication
  RegistrationNativeServerPinRecompute.native RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain
  RegistrationReplaySchedule.begin
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld (Inherited)
variable {n : Nat} {I KemSK Reader Response P Auxiliary A B : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
variable (origin : PqxdhRecordLiftWorld.State n)

private theorem authentication_query (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : PqxdhRecordLiftWorld.State n)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × PqxdhRecordLiftWorld.State n)
    (invariant : Inherited origin before)
    (supported : result ∈ support ((RegistrationWorldAuthentication.implementation setup codec route verify query).run before)) :
    Inherited origin result.2 := by
  cases query with
  | hash request =>
    simp only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
      PqxdhRecordLiftWorld.handler, StateT.run_map, support_map] at supported
    obtain ⟨inner, called, rfl⟩ := supported
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects origin
      (.inr (.hash (RegistrationInputs.hashBytes request))) trivial before inner invariant called
  | mldsa request | ed25519 request =>
    simp only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at supported
    cases supported
    exact invariant

private theorem authentication_program (verify : MldsaTranscriptAuth.Verify)
    (work : OracleComp RegistrationAuthenticationExecutor.Spec A) (before : PqxdhRecordLiftWorld.State n)
    (result : A × PqxdhRecordLiftWorld.State n)
    (invariant : Inherited origin before)
    (supported : result ∈ support ((simulateQ (RegistrationWorldAuthentication.implementation setup codec route verify) work).run before)) :
    Inherited origin result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact ih middle.1 middle.2 result
      (authentication_query setup codec route origin verify query before middle invariant called) continued

/-- The entire literal mandatory authentication controller retains every installed source root position on every verdict. -/
theorem authentication (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (before : PqxdhRecordLiftWorld.State n)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × PqxdhRecordLiftWorld.State n)
    (invariant : Inherited origin before)
    (supported : result ∈ support ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before)) :
    Inherited origin result.2 := by
  unfold RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program at supported
  rw [← QueryImpl.simulateQ_compose] at supported
  exact authentication_program setup codec route origin verify
    (RegistrationAuthenticationExecutor.begin pin packet) before result invariant supported

private theorem agreement_query (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (primitive : QueryImpl RegistrationAgreementShared.PrimitiveSpec (StateT Auxiliary ProbComp))
    (query : RegistrationAgreementExecutor.Request) (before : RegistrationWorldAgreement.State n Auxiliary)
    (result : RegistrationAgreementExecutor.Spec.Range query × RegistrationWorldAgreement.State n Auxiliary)
    (invariant : Inherited origin before.world.1)
    (supported : result ∈ support ((RegistrationWorldAgreement.agreement hkdf primitive query).run before)) :
    Inherited origin result.2.world.1 := by
  simp only [RegistrationWorldAgreement.agreement, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  exact invariant

/-- Actual replay-aware agreement sampling cannot alter an existing established ratchet, regardless of its new agreement result. -/
theorem agreement (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (primitive : QueryImpl RegistrationAgreementShared.PrimitiveSpec (StateT Auxiliary ProbComp))
    (work : OracleComp RegistrationAgreementExecutor.Spec A) (before : RegistrationWorldAgreement.State n Auxiliary)
    (result : A × RegistrationWorldAgreement.State n Auxiliary)
    (invariant : Inherited origin before.world.1)
    (supported : result ∈ support ((simulateQ (RegistrationWorldAgreement.agreement hkdf primitive) work).run before)) :
    Inherited origin result.2.world.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact ih middle.1 middle.2 result
      (agreement_query origin hkdf primitive query before middle invariant called) continued

local notation "Front" => RegistrationServerFrontendCompiler.State n

def Holds (before : Front) : Prop := Inherited origin before.world.world.1

private def Keeps (work : StateT Front (StateT P ProbComp) A) : Prop :=
  ∀ before previous result, Holds (n := n) origin before →
    result ∈ support ((work.run before).run previous) → Holds (n := n) origin result.1.2

private theorem pure_keeps (value : A) : Keeps (n := n) origin (P := P) (pure value) := by
  intro before previous result invariant supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  cases supported
  exact invariant

private theorem bind_keeps (work : StateT Front (StateT P ProbComp) A)
    (next : A → StateT Front (StateT P ProbComp) B)
    (first : Keeps (n := n) origin work)
    (later : ∀ value, Keeps (n := n) origin (next value)) :
    Keeps (n := n) origin (work >>= next) := by
  intro before previous result invariant supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  exact later middle.1.1 middle.1.2 middle.2 result (first before previous middle invariant called) continued

private theorem external_keeps (work : StateT P ProbComp A) :
    Keeps (n := n) origin (StateT.lift work : StateT Front (StateT P ProbComp) A) := by
  intro before previous result invariant supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  exact invariant

private theorem get_keeps : Keeps (n := n) origin (P := P) (get : StateT Front (StateT P ProbComp) Front) := by
  intro before previous result invariant supported
  simp only [StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  cases supported
  exact invariant

private theorem native_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) (work : StateT Front ProbComp A)
    (kept : ∀ before result, Holds (n := n) origin before →
      result ∈ support (work.run before) → Holds (n := n) origin result.2) :
    Keeps (n := n) origin (RegistrationNativePlatformServerSdk.liftNative coins work) := by
  intro before previous result invariant supported
  exact kept before result.1 invariant
    (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)

private theorem pin_native (binding : pqxdh.ServerBinding) (key : Std.Array U8 1952#usize)
    (before : PqxdhRecordLiftWorld.State n) (result : RegistrationNativeServerPinRecompute.PinReply × PqxdhRecordLiftWorld.State n)
    (invariant : Inherited origin before)
    (supported : result ∈ support ((RegistrationNativeServerPinRecompute.native binding key).run before)) :
    Inherited origin result.2 := by
  rw [RegistrationNativeServerPinRecompute.native_run, mem_support_pure_iff] at supported
  cases supported
  exact invariant

private theorem pin_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) :
    Keeps (n := n) origin (RegistrationNativePlatformSourceBuild.pin coins) := by
  intro before previous result invariant supported
  change result ∈ support (((fun inner => (inner.1, {before with world :=
    {before.world with world := (inner.2, before.world.world.2)}})) <$>
      simulateQ coins ((RegistrationNativeServerPinRecompute.native before.pin.binding before.pin.public_key).run before.world.world.1)).run previous) at supported
  rw [StateT.run_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact pin_native origin before.pin.binding before.pin.public_key before.world.world.1 inner.1 invariant
    (RegistrationNativePlatformHashReceipt.native_support coins _ inner.1 previous inner.2 called)

private theorem authentication_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Keeps (n := n) origin (RegistrationNativePlatformSourceAccept.authenticate coins setup codec route verify pin packet) := by
  intro before previous result invariant supported
  change result ∈ support (((fun inner => (inner.1, {before with world :=
    {before.world with world := (inner.2, before.world.world.2)}})) <$>
      simulateQ coins ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before.world.world.1)).run previous) at supported
  rw [StateT.run_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact authentication setup codec route origin verify pin packet before.world.world.1 inner.1 invariant
    (RegistrationNativePlatformHashReceipt.native_support coins _ inner.1 previous inner.2 called)

private theorem agree_native (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Front) (result : RustM agreement.AgreementEffect × Front)
    (invariant : Holds (n := n) origin before)
    (supported : result ∈ support ((RegistrationServerNativeSource.agree setup checks representation created packet authenticated).run before)) :
    Holds (n := n) origin result.2 := by
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact agreement origin setup.source
    (RegistrationServerRoleBackend.native setup checks representation created.seed)
    (RegistrationReplaySchedule.begin before.control authenticated before.consumed) before.world inner invariant called

private theorem retain_native (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (accepted : agreement.ServerAgreement)
    (before : Front) (result : RustM (Option Nat) × Front)
    (invariant : Holds (n := n) origin before)
    (supported : result ∈ support ((RegistrationServerNativeSource.retain created accepted).run before)) :
    Holds (n := n) origin result.2 := by
  rw [AdapterPublicServerRetain.native, mem_support_pure_iff] at supported
  cases supported
  exact invariant

private theorem after_authentication_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (reserve : StateT P ProbComp Bool)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Keeps (n := n) origin (RegistrationNativePlatformServerSdk.afterAuthentication coins setup checks
      (StateT.lift reserve) representation created packet authenticated) := by
  unfold RegistrationNativePlatformServerSdk.afterAuthentication
  apply bind_keeps _ _ _ (get_keeps origin)
  intro before
  split
  · exact pure_keeps origin _
  · apply bind_keeps _ _ _ (external_keeps origin reserve)
    intro admitted
    split
    · apply bind_keeps _ _ _ (native_keeps origin coins _
        (agree_native setup origin checks representation created packet authenticated))
      intro completed
      cases completed with
      | fail error | div => exact pure_keeps origin _
      | ok effect => cases effect with
        | ServerComplete accepted =>
          exact native_keeps origin coins _
            (retain_native origin created accepted)
        | _ => exact pure_keeps origin _
    · exact pure_keeps origin _

private theorem after_pin_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (reserve : StateT P ProbComp Bool) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (n := n) origin (RegistrationNativePlatformSourceAccept.afterPin coins setup codec checks
      (StateT.lift reserve) route verify representation created packet result) := by
  unfold RegistrationNativePlatformSourceAccept.afterPin
  cases result with
  | fail error | div => exact pure_keeps origin _
  | ok optional => cases optional with
    | none => exact pure_keeps origin _
    | some pin =>
      apply bind_keeps _ _ _ (authentication_keeps setup codec route origin coins verify pin packet)
      intro checked
      cases checked with
      | fail error | div => exact pure_keeps origin _
      | ok pair =>
        rcases pair with ⟨events, verdict⟩
        cases verdict with
        | Accepted authenticated => exact after_authentication_keeps setup origin coins checks reserve representation created packet authenticated
        | _ => exact pure_keeps origin _

/-- Every actual source accept preserves all earlier established stream positions, retaining failed authentication, replay, reservation and agreement effects. -/
theorem accept (coins : QueryImpl unifSpec (StateT P ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (reserve : StateT P ProbComp Bool) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (before : Front) (previous : P)
    (result : (RustM (Option Nat) × Front) × P)
    (invariant : Holds (n := n) origin before)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.accept coins setup codec checks reserve
      route verify representation created packet).run before).run previous)) :
    Holds (n := n) origin result.1.2 := by
  have keeps : Keeps (n := n) origin (RegistrationNativePlatformSourceAccept.accept coins setup codec checks reserve
      route verify representation created packet) := by
    unfold RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceAccept.acceptWith
    exact bind_keeps _ _ _ (pin_keeps origin coins)
      (after_pin_keeps setup codec route origin coins checks reserve verify representation created packet)
  exact keeps before previous result invariant supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.accept
