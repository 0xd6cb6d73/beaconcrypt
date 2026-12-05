-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceAccept
import BeaconcryptCore.Refinement.AdapterPublicServerRetain
/-! Actual mandatory Init authentication and source agreement preserve every already established root-relative kernel while retaining their actual cache, auxiliary and request poststates. These structural facts are separate from authenticating a new session or assigning its later Build root. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept
attribute [local irreducible] RegistrationAuthenticationExecutor.execute registration.begin_init_authentication
  RegistrationNativeServerPinRecompute.native RegistrationServerNativeSource.agree RegistrationServerNativeSource.retain
  RegistrationReplaySchedule.begin
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld (PositionedWorld)
variable {n : Nat} {I KemSK Reader Response P Auxiliary A B : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
variable (serverOrigins : U64 → RatchetChain × RatchetChain) (beaconOrigins : Nat → RatchetChain × RatchetChain)

private theorem authentication_query (verify : MldsaTranscriptAuth.Verify)
    (query : RegistrationAuthenticationExecutor.Spec.Domain) (before : PqxdhRecordLiftWorld.State n)
    (result : RegistrationAuthenticationExecutor.Spec.Range query × PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((RegistrationWorldAuthentication.implementation setup codec route verify query).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  cases query with
  | hash request =>
    simp only [RegistrationWorldAuthentication.implementation, QueryImpl.apply_compose,
      RegistrationWorldAuthentication.callbacks, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
      PqxdhRecordLiftWorld.handler, StateT.run_map, support_map] at supported
    obtain ⟨inner, called, rfl⟩ := supported
    exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietWorld.effects setup serverOrigins beaconOrigins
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
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((simulateQ (RegistrationWorldAuthentication.implementation setup codec route verify) work).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact ih middle.1 middle.2 result
      (authentication_query setup codec route serverOrigins beaconOrigins verify query before middle invariant called) continued

/-- The entire literal mandatory authentication controller retains every installed source root position on every verdict. -/
theorem authentication (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin)
    (packet : registration.InitPacket) (before : PqxdhRecordLiftWorld.State n)
    (result : RustM (List RegistrationAuthenticationFlow.Event × registration.InitAuthentication) × PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  unfold RegistrationWorldAuthentication.begin RegistrationWorldAuthentication.program at supported
  rw [← QueryImpl.simulateQ_compose] at supported
  exact authentication_program setup codec route serverOrigins beaconOrigins verify
    (RegistrationAuthenticationExecutor.begin pin packet) before result invariant supported

private theorem agreement_query (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (primitive : QueryImpl RegistrationAgreementShared.PrimitiveSpec (StateT Auxiliary ProbComp))
    (query : RegistrationAgreementExecutor.Request) (before : RegistrationWorldAgreement.State n Auxiliary)
    (result : RegistrationAgreementExecutor.Spec.Range query × RegistrationWorldAgreement.State n Auxiliary)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.world.1)
    (supported : result ∈ support ((RegistrationWorldAgreement.agreement hkdf primitive query).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2.world.1 := by
  simp only [RegistrationWorldAgreement.agreement, PqxdhRecordLiftWorld.sampled, StateT.run,
    bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  exact invariant

/-- Actual replay-aware agreement sampling cannot alter an existing established ratchet, regardless of its new agreement result. -/
theorem agreement (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (primitive : QueryImpl RegistrationAgreementShared.PrimitiveSpec (StateT Auxiliary ProbComp))
    (work : OracleComp RegistrationAgreementExecutor.Spec A) (before : RegistrationWorldAgreement.State n Auxiliary)
    (result : A × RegistrationWorldAgreement.State n Auxiliary)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before.world.1)
    (supported : result ∈ support ((simulateQ (RegistrationWorldAgreement.agreement hkdf primitive) work).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2.world.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    cases supported
    exact invariant
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact ih middle.1 middle.2 result
      (agreement_query setup serverOrigins beaconOrigins hkdf primitive query before middle invariant called) continued

local notation "Front" => RegistrationServerFrontendCompiler.State n

def Holds (before : Front) : Prop := PositionedWorld setup serverOrigins beaconOrigins before.world.world.1

private def Keeps (work : StateT Front (StateT P ProbComp) A) : Prop :=
  ∀ before previous result, Holds (n := n) setup serverOrigins beaconOrigins before →
    result ∈ support ((work.run before).run previous) → Holds (n := n) setup serverOrigins beaconOrigins result.1.2

private theorem pure_keeps (value : A) : Keeps (n := n) setup serverOrigins beaconOrigins (P := P) (pure value) := by
  intro before previous result invariant supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  cases supported
  exact invariant

private theorem bind_keeps (work : StateT Front (StateT P ProbComp) A)
    (next : A → StateT Front (StateT P ProbComp) B)
    (first : Keeps (n := n) setup serverOrigins beaconOrigins work)
    (later : ∀ value, Keeps (n := n) setup serverOrigins beaconOrigins (next value)) :
    Keeps (n := n) setup serverOrigins beaconOrigins (work >>= next) := by
  intro before previous result invariant supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, continued⟩ := supported
  exact later middle.1.1 middle.1.2 middle.2 result (first before previous middle invariant called) continued

private theorem external_keeps (work : StateT P ProbComp A) :
    Keeps (n := n) setup serverOrigins beaconOrigins (StateT.lift work : StateT Front (StateT P ProbComp) A) := by
  intro before previous result invariant supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  exact invariant

private theorem get_keeps : Keeps (n := n) setup serverOrigins beaconOrigins (P := P) (get : StateT Front (StateT P ProbComp) Front) := by
  intro before previous result invariant supported
  simp only [StateT.run_get, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  cases supported
  exact invariant

private theorem native_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) (work : StateT Front ProbComp A)
    (kept : ∀ before result, Holds (n := n) setup serverOrigins beaconOrigins before →
      result ∈ support (work.run before) → Holds (n := n) setup serverOrigins beaconOrigins result.2) :
    Keeps (n := n) setup serverOrigins beaconOrigins (RegistrationNativePlatformServerSdk.liftNative coins work) := by
  intro before previous result invariant supported
  exact kept before result.1 invariant
    (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)

private theorem pin_native (binding : pqxdh.ServerBinding) (key : Std.Array U8 1952#usize)
    (before : PqxdhRecordLiftWorld.State n) (result : RegistrationNativeServerPinRecompute.PinReply × PqxdhRecordLiftWorld.State n)
    (invariant : PositionedWorld setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((RegistrationNativeServerPinRecompute.native binding key).run before)) :
    PositionedWorld setup serverOrigins beaconOrigins result.2 := by
  rw [RegistrationNativeServerPinRecompute.native_run, mem_support_pure_iff] at supported
  cases supported
  exact invariant

private theorem pin_keeps (coins : QueryImpl unifSpec (StateT P ProbComp)) :
    Keeps (n := n) setup serverOrigins beaconOrigins (RegistrationNativePlatformSourceBuild.pin coins) := by
  intro before previous result invariant supported
  change result ∈ support (((fun inner => (inner.1, {before with world :=
    {before.world with world := (inner.2, before.world.world.2)}})) <$>
      simulateQ coins ((RegistrationNativeServerPinRecompute.native before.pin.binding before.pin.public_key).run before.world.world.1)).run previous) at supported
  rw [StateT.run_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact pin_native setup serverOrigins beaconOrigins before.pin.binding before.pin.public_key before.world.world.1 inner.1 invariant
    (RegistrationNativePlatformHashReceipt.native_support coins _ inner.1 previous inner.2 called)

private theorem authentication_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (verify : MldsaTranscriptAuth.Verify) (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket) :
    Keeps (n := n) setup serverOrigins beaconOrigins (RegistrationNativePlatformSourceAccept.authenticate coins setup codec route verify pin packet) := by
  intro before previous result invariant supported
  change result ∈ support (((fun inner => (inner.1, {before with world :=
    {before.world with world := (inner.2, before.world.world.2)}})) <$>
      simulateQ coins ((RegistrationWorldAuthentication.begin setup codec route verify pin packet).run before.world.world.1)).run previous) at supported
  rw [StateT.run_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact authentication setup codec route serverOrigins beaconOrigins verify pin packet before.world.world.1 inner.1 invariant
    (RegistrationNativePlatformHashReceipt.native_support coins _ inner.1 previous inner.2 called)

private theorem agree_native (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (before : Front) (result : RustM agreement.AgreementEffect × Front)
    (invariant : Holds (n := n) setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((RegistrationServerNativeSource.agree setup checks representation created packet authenticated).run before)) :
    Holds (n := n) setup serverOrigins beaconOrigins result.2 := by
  simp only [RegistrationServerNativeSource.agree, StateT.run, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact agreement setup serverOrigins beaconOrigins setup.source
    (RegistrationServerRoleBackend.native setup checks representation created.seed)
    (RegistrationReplaySchedule.begin before.control authenticated before.consumed) before.world inner invariant called

private theorem retain_native (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (accepted : agreement.ServerAgreement)
    (before : Front) (result : RustM (Option Nat) × Front)
    (invariant : Holds (n := n) setup serverOrigins beaconOrigins before)
    (supported : result ∈ support ((RegistrationServerNativeSource.retain created accepted).run before)) :
    Holds (n := n) setup serverOrigins beaconOrigins result.2 := by
  rw [AdapterPublicServerRetain.native, mem_support_pure_iff] at supported
  cases supported
  exact invariant

private theorem after_authentication_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (reserve : StateT P ProbComp Bool)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    Keeps (n := n) setup serverOrigins beaconOrigins (RegistrationNativePlatformServerSdk.afterAuthentication coins setup checks
      (StateT.lift reserve) representation created packet authenticated) := by
  unfold RegistrationNativePlatformServerSdk.afterAuthentication
  apply bind_keeps _ _ _ _ _ (get_keeps setup serverOrigins beaconOrigins)
  intro before
  split
  · exact pure_keeps setup serverOrigins beaconOrigins _
  · apply bind_keeps _ _ _ _ _ (external_keeps setup serverOrigins beaconOrigins reserve)
    intro admitted
    split
    · apply bind_keeps _ _ _ _ _ (native_keeps setup serverOrigins beaconOrigins coins _
        (agree_native setup serverOrigins beaconOrigins checks representation created packet authenticated))
      intro completed
      cases completed with
      | fail error | div => exact pure_keeps setup serverOrigins beaconOrigins _
      | ok effect => cases effect with
        | ServerComplete accepted =>
          exact native_keeps setup serverOrigins beaconOrigins coins _
            (retain_native setup serverOrigins beaconOrigins created accepted)
        | _ => exact pure_keeps setup serverOrigins beaconOrigins _
    · exact pure_keeps setup serverOrigins beaconOrigins _

private theorem after_pin_keeps (coins : QueryImpl unifSpec (StateT P ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (reserve : StateT P ProbComp Bool) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (n := n) setup serverOrigins beaconOrigins (RegistrationNativePlatformSourceAccept.afterPin coins setup codec checks
      (StateT.lift reserve) route verify representation created packet result) := by
  unfold RegistrationNativePlatformSourceAccept.afterPin
  cases result with
  | fail error | div => exact pure_keeps setup serverOrigins beaconOrigins _
  | ok optional => cases optional with
    | none => exact pure_keeps setup serverOrigins beaconOrigins _
    | some pin =>
      apply bind_keeps _ _ _ _ _ (authentication_keeps setup codec route serverOrigins beaconOrigins coins verify pin packet)
      intro checked
      cases checked with
      | fail error | div => exact pure_keeps setup serverOrigins beaconOrigins _
      | ok pair =>
        rcases pair with ⟨events, verdict⟩
        cases verdict with
        | Accepted authenticated => exact after_authentication_keeps setup serverOrigins beaconOrigins coins checks reserve representation created packet authenticated
        | _ => exact pure_keeps setup serverOrigins beaconOrigins _

/-- Every actual source accept preserves all earlier established stream positions, retaining failed authentication, replay, reservation and agreement effects. -/
theorem accept (coins : QueryImpl unifSpec (StateT P ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (reserve : StateT P ProbComp Bool) (verify : MldsaTranscriptAuth.Verify)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (before : Front) (previous : P)
    (result : (RustM (Option Nat) × Front) × P)
    (invariant : Holds (n := n) setup serverOrigins beaconOrigins before)
    (supported : result ∈ support (((RegistrationNativePlatformSourceAccept.accept coins setup codec checks reserve
      route verify representation created packet).run before).run previous)) :
    Holds (n := n) setup serverOrigins beaconOrigins result.1.2 := by
  have keeps : Keeps (n := n) setup serverOrigins beaconOrigins (RegistrationNativePlatformSourceAccept.accept coins setup codec checks reserve
      route verify representation created packet) := by
    unfold RegistrationNativePlatformSourceAccept.accept RegistrationNativePlatformSourceAccept.acceptWith
    exact bind_keeps _ _ _ _ _ (pin_keeps setup serverOrigins beaconOrigins coins)
      (after_pin_keeps setup codec route serverOrigins beaconOrigins coins checks reserve verify representation created packet)
  exact keeps before previous result invariant supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept.authentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept.authentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept.agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept.agreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAccept.accept
