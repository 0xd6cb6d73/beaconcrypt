-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame
/-! The actual known World, including seed-table installation and ordinary current record controllers, emits only shared public effects into the initial-key component. Its classification is derived from the literal source compiler and includes stateful platform reservation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly
open PqxdhRecordLiftInterface
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {n : Nat} {A P E ι KemSK Reader Response : Type} {base : OracleSpec ι}

/-- Actual hidden reference resolution draws its seed through external coins and never invokes selected sealing/opening. -/
theorem resolve_bound (role : Role) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve role reference).run before).IsQueryBoundP IsPrivate 0 := by
  cases reference with
  | known kernel => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run_pure, isQueryBoundP_pure]
  | hidden slot =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run,
      bind_pure_comp, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds)

/-- Every actual Server installer branch has the same public-only source bill, including refused occupancy and reused roles. -/
theorem install_server_bound (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer keyId identity reference).run before).IsQueryBoundP IsPrivate 0 := by
  cases current : before.server with
  | none => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer, StateT.run, current, isQueryBoundP_pure]
  | some server =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer, StateT.run, current]
    split_ifs
    · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using resolve_bound .server reference before
    · trivial

/-- Every actual Beacon installer branch forwards only the same persistent seed-table coins. -/
theorem install_beacon_bound (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon owner shell reference).run before).IsQueryBoundP IsPrivate 0 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon, StateT.run]
  split_ifs
  · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using resolve_bound .beacon reference before
  · trivial

/-- Current restricted capabilities retain actual phase, installation and public-hash behavior without selected-private queries. -/
theorem capability_bound (query : (CapabilitySpec n).Domain) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before).IsQueryBoundP IsPrivate 0 := by
  cases query with
  | installServer keyId identity reference => exact install_server_bound keyId identity reference before
  | installBeacon owner shell reference => exact install_beacon_bound owner shell reference before
  | peerPresent _ | ownerPresent _ | appendOwner _ _ _ =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run, isQueryBoundP_pure]
  | hash bytes =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      PqxdhServerAuthCtxAmbient.hash, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_query_iff, IsPrivate, IsEmpty.forall_iff]
  | advanceOwner owner phase =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run]
    cases current : before.owners[owner]? with
    | none => trivial
    | some previous =>
      cases previous with
      | established shell kernel => trivial
      | inactive previous =>
        dsimp only
        split_ifs <;> trivial

/-- World effects preserve their complete source ledger while using only external coins and public hashes. -/
theorem effects_bound (query : (EnvEffects n).Domain) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run before).IsQueryBoundP IsPrivate 0 := by
  cases query with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      bind_pure_comp, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.coins (unifSpec.query coin : ProbComp _)
  | inr query => exact capability_bound query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect (.inr query) before)

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

/-- Every literal current Server record callback has the zero selected-private bill, retaining actual dynamic writer execution. -/
theorem server_bound (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep setup codec reserve route query).run before).run previous).IsQueryBoundP IsPrivate 0 := by
  cases current : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep,
      StateT.run, current, pure_apply, isQueryBoundP_pure]
  | some server =>
    let work := PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
      (fun _ => server.sender) route codec.frameRead query).run server.records)
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_program setup.source reserve work previous
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep, current, StateT.run,
      bind_apply, pure_apply, bind_pure_comp, isQueryBoundP_map_iff, work] using bill

/-- Every literal current Beacon send/raw callback has the same public-only source bill through its actual phase and skipped-key controller. -/
theorem beacon_bound (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep setup codec reserve owner query).run before).run previous).IsQueryBoundP IsPrivate 0 := by
  cases current : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep,
      StateT.run, current, pure_apply, isQueryBoundP_pure]
  | some phase =>
    let work := PqxdhDeploymentNative.logged
      ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩)
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly.native_program setup.source reserve work previous
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep, current, StateT.run,
      bind_apply, pure_apply, bind_pure_comp, isQueryBoundP_map_iff, work] using bill

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- The complete actual known World handler forwards only shared public effects, including startup and all current record routes. -/
theorem handler_bound (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler setup codec reserve route query).run before).run previous).IsQueryBoundP IsPrivate 0 := by
  cases query with
  | inl created =>
    cases current : before.server <;>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld, StateT.run, current,
        pure_apply, isQueryBoundP_pure]
  | inr query => cases query with
    | inl effect =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork, StateT.run,
        lift_apply, isQueryBoundP_map_iff] using effects_bound effect before
    | inr record =>
      rcases record with (send | raw) | ⟨owner, send | raw⟩
      · exact server_bound setup codec reserve route (.inl send) before previous
      · exact server_bound setup codec reserve route (.inr raw) before previous
      · exact beacon_bound setup codec reserve owner (.inl send) before previous
      · exact beacon_bound setup codec reserve owner (.inr raw) before previous

/-- Canonical source refusal guards add no selected-private query or source writer work. -/
theorem guarded_bound (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route query).run before).run previous).IsQueryBoundP IsPrivate 0 := by
  cases refused : CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell before) with
  | some reply =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, StateT.run, refused,
      pure_apply, isQueryBoundP_pure]
  | none =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, StateT.run, refused] using
      handler_bound setup codec reserve route query before previous

/-- Any adaptive source World program retains the zero selected-private bill through its concrete guarded compiler. -/
theorem program_bound (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : State n × P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route).flattenStateT work).run before).IsQueryBoundP IsPrivate 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_run_of_step
  · intro query impossible
    exact impossible.elim
  · intro query _free previous
    simpa only [QueryImpl.flattenStateT, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
      guarded_bound setup codec reserve route query previous.1 previous.2

/-- The actual saved canonical World client, with the original reservation retained in its caller, uses no selected seal/raw query. -/
theorem client_bound (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before).IsQueryBoundP IsPrivate 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, isQueryBoundP_map_iff] using
    program_bound setup codec (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit)) route work (before, ())

/-- Consequently the complete actual World client preserves selected nonce/seal/raw/private/dictionary and known histories in both source modes, on every supported outcome. -/
theorem client_frame (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (before : State n) (component : AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (A × State n) × AdaptiveCtxDynamicKnownKeys.SourceState)
    (supported : result ∈ support ((simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before)).run component)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.Keeps component result.2 :=
  RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program real decode crypto key _
    (client_bound setup codec route work before) component result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.resolve_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.resolve_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.install_server_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.install_server_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.install_beacon_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.install_beacon_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.capability_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.capability_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.effects_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.effects_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.server_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.server_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.beacon_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.beacon_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.handler_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.handler_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.guarded_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.guarded_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_frame
