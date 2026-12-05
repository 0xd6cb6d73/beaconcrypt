-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins
/-! The actual saved canonical World has separate explicit coin and persistent seed-installation allowances. Each actual coin query is forwarded once; each attempted installation has a conservative 64-byte seed allowance. Native ordinary records use the pure internal reservation and add no coin allowance. These are bounds on the complete adaptive command tree. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins
open PqxdhRecordLiftInterface
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {n : Nat} {A P E ι KemSK Reader Response : Type} {base : OracleSpec ι}

def Installation (query : (CapabilitySpec n).Domain) : Prop := match query with
  | .installServer _ _ _ | .installBeacon _ _ _ => True
  | _ => False

noncomputable instance : DecidablePred (Installation (n := n)) := Classical.decPred _

def Coin (query : (WorldSpec n).Domain) : Prop := match query with
  | .inr (.inl (.inl _)) => True
  | _ => False

noncomputable instance : DecidablePred (Coin (n := n)) := Classical.decPred _

def Install (query : (WorldSpec n).Domain) : Prop := match query with
  | .inr (.inl (.inr query)) => Installation query
  | _ => False

noncomputable instance : DecidablePred (Install (n := n)) := Classical.decPred _

/-- Actual Server installation has the conservative seed miss allowance, retaining all occupancy and reuse refusal paths. -/
theorem install_server (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer keyId identity reference).run before).IsQueryBoundP UniformRoute 64 := by
  cases current : before.server with
  | none => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer, StateT.run, current, isQueryBoundP_pure]
  | some server =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installServer, StateT.run, current]
    split_ifs
    · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.resolve .server reference before
    · trivial

/-- Actual Beacon installation has the same miss allowance without requiring occupancy or a fresh seed. -/
theorem install_beacon (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon owner shell reference).run before).IsQueryBoundP UniformRoute 64 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.installBeacon, StateT.run]
  split_ifs
  · simpa only [StateT.run, bind_pure_comp, isQueryBoundP_map_iff] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.resolve .beacon reference before
  · trivial

/-- Only actual installation capabilities have an internal seed-query allowance; public hashing and administration draw no coins. -/
theorem capability (query : (CapabilitySpec n).Domain) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability query).run before).IsQueryBoundP UniformRoute
      (if Installation query then 64 else 0) := by
  cases query with
  | installServer keyId identity reference =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, Installation, ite_true] using
      install_server keyId identity reference before
  | installBeacon owner shell reference =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, Installation, ite_true] using
      install_beacon owner shell reference before
  | peerPresent _ | ownerPresent _ | appendOwner _ _ _ =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run, isQueryBoundP_pure]
  | hash bytes =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability, StateT.run,
      PqxdhServerAuthCtxAmbient.hash, bind_pure_comp, isQueryBoundP_map_iff,
      isQueryBoundP_query_iff, Installation, ite_false, UniformRoute,
      AdaptiveCtxQueryBounds.SourceUniform, IsEmpty.forall_iff]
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

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work : StateT S m X) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

/-- Each actual World coin request is forwarded once, while capability effects retain their explicit 64-byte installation charge. -/
theorem effects (query : (EnvEffects n).Domain) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects query).run before).IsQueryBoundP UniformRoute
      ((if Coin (.inr (.inl query)) then 1 else 0) + (if Install (.inr (.inl query)) then 64 else 0)) := by
  cases query with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      bind_pure_comp, isQueryBoundP_map_iff, Coin, Install, ite_true, ite_false, Nat.add_zero] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.forwarded (unifSpec.query coin : ProbComp _) 1
        (by exact ⟨Nat.zero_lt_succ 0, fun _ => trivial⟩)
  | inr query =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects, StateT.run,
      Coin, Install, ite_false, Nat.zero_add] using
      capability query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.chargeEffect (.inr query) before)

/-- Whole actual saved World callbacks retain the separate explicit-coin and attempted-installation allowances on every branch. -/
theorem handler (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route query).run before).run previous).IsQueryBoundP UniformRoute
      ((if Coin query then 1 else 0) + (if Install query then 64 else 0)) := by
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
        lift_apply, isQueryBoundP_map_iff] using effects effect before
    | inr record =>
      rcases record with (send | raw) | ⟨owner, send | raw⟩
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Coin, Install, ite_false, Nat.add_zero] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.server (E := E) setup codec route (.inl send) before previous
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Coin, Install, ite_false, Nat.add_zero] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.server (E := E) setup codec route (.inr raw) before previous
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Coin, Install, ite_false, Nat.add_zero] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.beacon (E := E) setup codec owner (.inl send) before previous
      · simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler, Coin, Install, ite_false, Nat.add_zero] using
          RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.beacon (E := E) setup codec owner (.inr raw) before previous

/-- Source refusal guards add no coin draws and preserve the actual saved callback's two-coordinate allowance. -/
theorem guarded (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route query).run before).run previous).IsQueryBoundP UniformRoute
      ((if Coin query then 1 else 0) + (if Install query then 64 else 0)) := by
  cases refused : CborRecordWorldClient.refusal query (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.shell before) with
  | some reply =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, StateT.run, refused,
      pure_apply, isQueryBoundP_pure]
  | none =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, StateT.run, refused] using
      handler (E := E) setup codec route query before previous

/-- Complete adaptive actual World programs preserve original explicit coin calls and pay 64 bytes per conservatively attempted seed installation. -/
theorem program (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (qCoins qInstall : Nat)
    (coins : work.IsQueryBoundP Coin qCoins) (installs : work.IsQueryBoundP Install qInstall) (before : State n × P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route).flattenStateT work).run before).IsQueryBoundP UniformRoute
      (qCoins + 64 * qInstall) := by
  induction work using OracleComp.inductionOn generalizing qCoins qInstall before with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, isQueryBoundP_pure]
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at coins installs
    rw [simulateQ_query_bind, StateT.run_bind]
    have step : ((((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route).flattenStateT query).run before)).IsQueryBoundP UniformRoute
        ((if Coin query then 1 else 0) + (if Install query then 64 else 0)) := by
      simpa only [QueryImpl.flattenStateT, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
        guarded (E := E) setup codec route query before.1 before.2
    apply (isQueryBoundP_bind step (fun result _ => ih result.1 _ _ (coins.2 result.1) (installs.2 result.1) result.2)).mono
    have hc := coins.1
    have hi := installs.1
    split_ifs at * <;> simp_all only [not_true_eq_false, false_or]
    all_goals omega

/-- The actual canonical executable World client has the same separated source-coin and internal seed-sampling bound. -/
theorem client (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (qCoins qInstall : Nat)
    (coins : work.IsQueryBoundP Coin qCoins) (installs : work.IsQueryBoundP Install qInstall) (before : State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before).IsQueryBoundP UniformRoute
      (qCoins + 64 * qInstall) := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, isQueryBoundP_map_iff] using
    program (P := Unit) (E := Unit) setup codec route work qCoins qInstall coins installs (before, ())

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.install_server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.install_server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.install_beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.install_beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.capability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.capability

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.effects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.guarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.guarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.client
