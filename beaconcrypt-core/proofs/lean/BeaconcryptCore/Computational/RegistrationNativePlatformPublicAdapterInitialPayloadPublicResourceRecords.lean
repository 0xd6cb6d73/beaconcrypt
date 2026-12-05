-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld
/-! Actual ordinary Server and Beacon record callbacks add at most one public hash each to the saved initial-material client. The 51-step receive allowance applies to KDF work; its hash allowance is one. Frame logging, dynamic routing, skipped-key handling and the actual fallible writer remain in the bounded source tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
variable {n : Nat} {P E ι KemSK Reader Response A : Type} {base : OracleSpec ι}

abbrev NativeHash (query : RawCtxMixedOwner.NativeSpec.Domain) : Prop := RawCtxMixedOwner.callKind query = .hash

/-- Private frame logging preserves the exact reached native hash count for the whole adaptive controller. -/
theorem logged (work : OracleComp RawCtxMixedOwner.NativeSpec A) (budget : Nat)
    (bounded : work.IsQueryBoundP NativeHash budget) :
    (PqxdhDeploymentNative.logged work).IsQueryBoundP NativeHash budget := by
  have same := PqxdhDeploymentNative.logged_forget work []
  rw [← same] at bounded
  exact (isQueryBoundP_map_iff _ _ _).mp bounded

/-- Actual routed Server sends and raw receives have one native hash allowance, independently of their KDF allowance. -/
theorem server_tree (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain) (server : PqxdhRecordLiftWorld.Server) :
    (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
      (fun _ => server.sender) route codec.frameRead query).run server.records)).IsQueryBoundP NativeHash 1 := by
  apply logged _ 1
  cases query with
  | inl send =>
    rcases send with ⟨plaintext, kid⟩
    exact MldsaServerRouting.send_bound PqxdhRefinement.absBytes (fun _ => server.sender) plaintext kid server.records .hash
  | inr raw =>
    exact MldsaServerRouting.raw_bound PqxdhRefinement.absBytes route codec.frameRead raw server.records .hash

/-- The complete actual Beacon controller likewise has one native hash allowance in either direction and every phase. -/
theorem beacon_tree (codec : Codec Reader Response) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (phase : PqxdhRecordLiftBeacon.Phase) (rawAttempts : Nat) :
    (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run
      ⟨phase, rawAttempts⟩)).IsQueryBoundP NativeHash 1 := by
  apply logged _ 1
  have bill := PqxdhRecordLiftBeacon.handler_bound codec.frameRead query ⟨phase, rawAttempts⟩ .hash
  cases query <;> exact bill

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

/-- Every actual Server record callback forwards at most one public hash while retaining native routing, full World state and all writer/platform effects. -/
theorem server (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep setup codec reserve route query).run before).run previous).IsQueryBoundP HashRoute 1 := by
  cases current : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep,
      StateT.run, current, pure_apply, isQueryBoundP_pure]
  | some server =>
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.hash_program setup.source reserve _ 1
      (server_tree codec route query server) previous
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep, current, StateT.run,
      bind_apply, pure_apply, bind_pure_comp, isQueryBoundP_map_iff] using bill

/-- Every actual Beacon send/raw callback forwards at most one public hash, including skipped-key, malformed, failed and absent-owner paths. -/
theorem beacon (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep setup codec reserve owner query).run before).run previous).IsQueryBoundP HashRoute 1 := by
  cases current : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep,
      StateT.run, current, pure_apply, isQueryBoundP_pure]
  | some phase =>
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceNative.hash_program setup.source reserve _ 1
      (beacon_tree codec query phase (before.ownerRaw owner)) previous
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep, current, StateT.run,
      bind_apply, pure_apply, bind_pure_comp, isQueryBoundP_map_iff] using bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.server_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.server_tree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.beacon_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.beacon_tree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.beacon
