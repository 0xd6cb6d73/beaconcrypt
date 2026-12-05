-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
/-! The saved known World client charges one public hash per actual hash capability or ordinary record callback. All other capabilities and original seed-table coins use zero. This preserves the full adaptive client and its guarded refusal paths, and keeps the resource bill distinct from the registration-initial attempt charge. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld
open PqxdhRecordLiftInterface
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open AdaptiveCtxDynamicKnownBounds (HashRoute)
variable {n : Nat} {A P E ι KemSK Reader Response : Type} {base : OracleSpec ι}

def CapabilityWork (query : (CapabilitySpec n).Domain) : Prop := match query with
  | .hash _ => True
  | _ => False

noncomputable instance : DecidablePred (CapabilityWork (n := n)) := Classical.decPred _

def EffectWork (query : (EnvEffects n).Domain) : Prop := match query with
  | .inl _ => False
  | .inr query => CapabilityWork query

noncomputable instance : DecidablePred (EffectWork (n := n)) := Classical.decPred _

def Work (query : (WorldSpec n).Domain) : Prop := match query with
  | .inl _ => False
  | .inr (.inl query) => EffectWork query
  | .inr (.inr _) => True

noncomputable instance : DecidablePred (Work (n := n)) := Classical.decPred _

/-- Installing known or lazily resolved kernels uses zero public hash requests while retaining all original seed-table randomness. -/
theorem resolve (role : Role) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve role reference).run before).IsQueryBoundP HashRoute 0 := by
  cases reference with
  | known kernel => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run_pure, isQueryBoundP_pure]
  | hidden slot =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run,
      bind_pure_comp, isQueryBoundP_map_iff] using
      (PqxdhServerAuthCtxAmbient.coin_other ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds)).1

/-- Actual Server occupancy and role-use guards add no public hash even when installation resolves a fresh persistent seed. -/
theorem install_server (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer keyId identity reference).run before).IsQueryBoundP HashRoute 0 := by
  cases current : before.server with
  | none => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer, StateT.run, current, isQueryBoundP_pure]
  | some server =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer, StateT.run, current]
    split_ifs
    · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using resolve .server reference before
    · trivial

/-- Actual pending-owner and unused-role guards add no public hash on any Beacon installation branch. -/
theorem install_beacon (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon owner shell reference).run before).IsQueryBoundP HashRoute 0 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon, StateT.run]
  split_ifs
  · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using resolve .beacon reference before
  · trivial

/-- The only capability hash request is the actual public hash capability itself; all administrative paths cost zero. -/
theorem capability (query : (CapabilitySpec n).Domain) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before).IsQueryBoundP HashRoute
      (if CapabilityWork query then 1 else 0) := by
  cases query with
  | installServer keyId identity reference =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, CapabilityWork, ite_false] using
      install_server keyId identity reference before
  | installBeacon owner shell reference =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, CapabilityWork, ite_false] using
      install_beacon owner shell reference before
  | peerPresent _ | ownerPresent _ | appendOwner _ _ _ =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run, isQueryBoundP_pure]
  | hash bytes =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      PqxdhServerAuthCtxAmbient.hash, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_query_iff, CapabilityWork, ite_true, HashRoute, AdaptiveCtxQueryBounds.SourceHash]
    decide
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

/-- World effect accounting forwards actual source coins with zero hashes and public hash requests with their one-call allowance. -/
theorem effects (query : (EnvEffects n).Domain) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run before).IsQueryBoundP HashRoute
      (if EffectWork query then 1 else 0) := by
  cases query with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      bind_pure_comp, isQueryBoundP_map_iff, EffectWork, ite_false] using
      (PqxdhServerAuthCtxAmbient.coin_other (unifSpec.query coin : ProbComp _)).1
  | inr query => exact capability query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect (.inr query) before)

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- Every complete actual World callback has one public hash allowance precisely for public hash effects and ordinary record callbacks. -/
theorem handler (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler setup codec reserve route query).run before).run previous).IsQueryBoundP HashRoute
      (if Work query then 1 else 0) := by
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
        lift_apply, isQueryBoundP_map_iff, Work] using effects effect before
    | inr record =>
      rcases record with (send | raw) | ⟨owner, send | raw⟩
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Work, ite_true] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.server setup codec reserve route (.inl send) before previous
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Work, ite_true] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.server setup codec reserve route (.inr raw) before previous
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Work, ite_true] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.beacon setup codec reserve owner (.inl send) before previous
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Work, ite_true] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceRecords.beacon setup codec reserve owner (.inr raw) before previous

/-- Public refusal guards add no hash and retain the same bound on all actual source paths. -/
theorem guarded (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route query).run before).run previous).IsQueryBoundP HashRoute
      (if Work query then 1 else 0) := by
  cases refused : CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell before) with
  | some reply =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, StateT.run, refused,
      pure_apply, isQueryBoundP_pure]
  | none =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, StateT.run, refused] using
      handler setup codec reserve route query before previous

/-- The complete adaptive saved World client keeps the public hash bill from its actual command tree. -/
theorem program (setup : Setup base KemSK) (codec : Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (budget : Nat) (bounded : work.IsQueryBoundP Work budget) (before : State n × P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec reserve route).flattenStateT work).run before).IsQueryBoundP HashRoute budget := by
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  simpa only [QueryImpl.flattenStateT, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
    guarded setup codec reserve route query current.1 current.2

/-- The canonical saved client has the same explicit public hash allowance with its actual static reservation implementation. -/
theorem client (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (budget : Nat) (bounded : work.IsQueryBoundP Work budget) (before : State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before).IsQueryBoundP HashRoute budget := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, isQueryBoundP_map_iff] using
    program setup codec (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit)) route work budget bounded (before, ())

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.resolve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.resolve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.install_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.install_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.install_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.install_beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.capability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.capability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.guarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.guarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld.client
