-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuildFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteAuthFront
/-! Leaf commutation for the Server Build (A-FA-16d, leaf part).

The entry Build (`LaterDisclosureEntryCallbacksBuild`, the Codex side) runs the root-reference frontend in the native monad `StateT Local (StateT P ProbComp)`: its leaves act on the complete Local World (record World, signing receipts, record-request journal, agreement state). The World-external mirror (`LaterDisclosureWorldInterpreterBuild`, the joint side) runs the same frontend in `StateT (receipts × P) (OracleComp (EnvEffects n))`: its leaves only see the signing receipts and the platform, and every World access is an EnvEffects request, answered here by the shared record World `PqxdhRecordLiftWorld.effects`.

`Sim α x₁ x₂` relates a native computation `x₁` and a World-external computation `x₂`: from every Local World `L` and platform `p`, the native outcome seen through the analysis view `maskLocal` (`WorldCommuteLocal`: the World's private uniform/native/coin accounting and the write-only record-request journal are forgotten) is the World-external outcome run on the record World of `L`, put back into `L` and seen through the same view. The relation carries no premise: in particular the agreement state and request log of `L` must be kept exactly, and every operational World coordinate (CTX cache, owners, kernels, seeds, raw counters, produced frames, hash and administrative effect counts) must agree. `Sim` implies that the native outcome depends only on the view of its input (`native_input`), and it is closed under `pure` and `bind` (`sim_relational`), so the generic frontend transport of `WorldCommuteBuildFrame` applies. This module proves `Sim` for the frontend leaves: every EnvEffects request against its native lens (`effect_sim`, hence `.peerPresent` and the capability hash), the AD transcript hash (`adHash_sim`), the dc5 stored pin (`pin_sim`), the platform peer reservation with EnvEffects coins (`reserve_sim`), and the source's two-KDF accounting prefix (`sim_precompose`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationServerRootCompiler (Local)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World maskW maskLocal maskW_idem coins_mask
  effects_program_input)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env M)
variable {n : Nat} {P : Type}

/-! ## The native/World-external relation -/

/-- The native Build monad of the entry Build: the complete Local World over the platform. -/
abbrev Native (n : Nat) (P : Type) := StateT (Local n) (StateT P ProbComp)

/-- Analysis view of a native outcome: value, viewed Local World, platform. -/
def nativeView {α : Type} (r : (α × Local n) × P) : α × Local n × P := (r.1.1, maskLocal r.1.2, r.2)

/-- Analysis view of a World-external outcome from the Local World `L`: the resulting record World and signing receipts are put back into `L`. -/
def publicView {α : Type} (L : Local n) (r : (α × RegistrationNativePlatformBoundCompiler.PublicState P) × World n) :
    α × Local n × P := (r.1.1, maskLocal { L with world := (r.2, r.1.2.1) }, r.1.2.2)

/-- `x₁` (native) and `x₂` (World-external, run against the shared record World) agree from every Local World and platform under the analysis view. -/
def Sim (α : Type) (x₁ : Native n P α) (x₂ : M n P α) : Prop :=
  ∀ (L : Local n) (p : P), nativeView <$> (x₁.run L).run p =
    publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects (x₂.run (L.world.2, p))).run L.world.1

/-- The World-external view does not depend on the private accounting of the resulting World. -/
theorem publicView_maskW {α : Type} (L : Local n) (r : (α × RegistrationNativePlatformBoundCompiler.PublicState P) × World n) :
    publicView L (Prod.map id maskW r) = publicView L r := by
  simp only [publicView, maskLocal, Prod.map, id_eq, maskW_idem]

/-- The World-external view of `L` only reads the viewed part of `L`. -/
theorem publicView_mask {α : Type} (L : Local n) :
    (publicView (α := α) (P := P) (maskLocal L)) = publicView L := by
  funext r
  simp only [publicView, maskLocal]

/-- The World-external view of any EnvEffects program depends only on the viewed record World. -/
theorem public_input {α : Type} (L : Local n) (work : Env n (α × RegistrationNativePlatformBoundCompiler.PublicState P)) (w : World n) :
    publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects work).run (maskW w) =
      publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects work).run w := by
  have viewed : (publicView (α := α) (P := P) L) = publicView L ∘ Prod.map id maskW :=
    funext fun r => (publicView_maskW L r).symm
  have masked := congrArg (fun distribution => publicView L <$> distribution) (effects_program_input work w)
  simp only [Functor.map_map] at masked
  rw [viewed]
  exact masked

/-- A native computation related to a World-external one depends only on the viewed Local World. -/
theorem native_input {α : Type} {x₁ : Native n P α} {x₂ : M n P α} (related : Sim α x₁ x₂) (L : Local n) (p : P) :
    nativeView <$> (x₁.run (maskLocal L)).run p = nativeView <$> (x₁.run L).run p := by
  rw [related (maskLocal L) p, related L p, publicView_mask]
  exact public_input L _ L.world.1

/-- Equal pure values are related. -/
theorem sim_pure {α : Type} (value : α) : Sim (n := n) (P := P) α (pure value) (pure value) := by
  intro L p
  simp only [StateT.run_pure, map_pure, simulateQ_pure]
  rfl

/-- Related computations with pointwise related continuations are related; the native continuation is used only through the viewed intermediate state (`native_input`). -/
theorem sim_bind {α β : Type} (x₁ : Native n P α) (x₂ : M n P α) (k₁ : α → Native n P β) (k₂ : α → M n P β)
    (first : Sim α x₁ x₂) (rest : ∀ value, Sim β (k₁ value) (k₂ value)) : Sim β (x₁ >>= k₁) (x₂ >>= k₂) := by
  intro L p
  calc nativeView <$> ((x₁ >>= k₁).run L).run p
      = (x₁.run L).run p >>= fun r => nativeView <$> ((k₁ r.1.1).run r.1.2).run r.2 := by
        simp only [StateT.run_bind, map_bind]
    _ = (nativeView <$> (x₁.run L).run p) >>= fun v => nativeView <$> ((k₁ v.1).run v.2.1).run v.2.2 := by
        rw [bind_map_left]
        exact bind_congr fun r => (native_input (rest r.1.1) r.1.2 r.2).symm
    _ = (publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects (x₂.run (L.world.2, p))).run L.world.1) >>=
          fun v => nativeView <$> ((k₁ v.1).run v.2.1).run v.2.2 := by rw [first L p]
    _ = (simulateQ PqxdhRecordLiftWorld.effects (x₂.run (L.world.2, p))).run L.world.1 >>= fun r =>
          publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects ((k₂ r.1.1).run r.1.2)).run r.2 := by
        rw [bind_map_left]
        apply bind_congr
        intro r
        simp only [publicView]
        rw [native_input (rest r.1.1), rest r.1.1]
        rfl
    _ = publicView L <$> (simulateQ PqxdhRecordLiftWorld.effects ((x₂ >>= k₂).run (L.world.2, p))).run L.world.1 := by
        simp only [StateT.run_bind, simulateQ_bind, map_bind]

/-- The relation is closed under `pure` and `bind`. -/
theorem sim_relational : Relational (Sim (n := n) (P := P)) :=
  ⟨sim_pure, sim_bind⟩

/-! ## Frontend leaves -/

/-- The platform coin interpreter of the native Build lifts a coin computation onto the platform state. -/
private theorem coins_lift {α : Type} (work : ProbComp α) :
    simulateQ (RegistrationNativePlatformMldsaProgram.coins (Platform := P)) work = StateT.lift work := by
  have coins : RegistrationNativePlatformMldsaProgram.coins (Platform := P) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT P ProbComp) := rfl
  rw [coins, simulateQ_liftTarget, simulateQ_ofLift_eq_self]
  rfl

/-- Every EnvEffects request: its native lens on the Local World (`PairedServerService.nativeEffects`) against the request itself. -/
theorem effect_sim (query : (EnvEffects n).Domain) :
    Sim (n := n) (P := P) _
      (RegistrationNativePlatformPairedServerService.nativeEffects (Auxiliary := RegistrationServerRoleBackend.State)
        RegistrationNativePlatformMldsaProgram.coins query)
      (StateT.lift ((EnvEffects n).query query)) := by
  intro L p
  change nativeView <$> (simulateQ RegistrationNativePlatformMldsaProgram.coins
    ((RegistrationServerPublicationWorldCompiler.effect query).run L)).run p = _
  rw [coins_lift, StateT.run_lift, StateT.run_lift, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_pure, bind_pure_comp, Functor.map_map]
  change (fun a => nativeView (a, p)) <$> ((fun result => (result.1, { L with world := (result.2, L.world.2) })) <$>
    (PqxdhRecordLiftWorld.effects query).run L.world.1) = _
  rw [StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- Every World capability of the native Server completion (`ServerCompletion.capability`) against its EnvEffects request. -/
theorem capability_sim (query : PqxdhRecordLiftInterface.Capability n) :
    Sim (n := n) (P := P) ((PqxdhRecordLiftInterface.CapabilitySpec n).Range query)
      (RegistrationNativePlatformServerCompletion.capability (Auxiliary := RegistrationServerRoleBackend.State)
        RegistrationNativePlatformMldsaProgram.coins query)
      (StateT.lift (((EnvEffects n).query (.inr query) : Env n _))) :=
  effect_sim (.inr query)

/-- The AD transcript hash through the shared World `.hash` capability (`ArchivalRootReferenceFrontendSource.adHash`) against its EnvEffects mirror (`WorldInterpreterBuild.adHashEnv`). -/
theorem adHash_sim (request : registration.HashRequest) :
    Sim (n := n) (P := P) _
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins request)
      (StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv request)) := by
  have lifted : (StateT.lift (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv (n := n) request) :
      M n P RegistrationServerAdHash.DigestReply) =
      StateT.lift (((EnvEffects n).query (.inr (.hash (BeaconcryptCore.Refinement.RegistrationInputs.hashBytes request))) :
        Env n _)) >>= fun digest => pure (core.option.Option.Some (RegistrationAuthenticationShared.digestArray digest)) := by
    apply StateT.ext
    intro s
    simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv, bind_assoc, pure_bind]
  rw [lifted]
  exact sim_bind _ _ _ _ (capability_sim _) (fun digest => sim_pure _)

/-- The dc5 stored pin: the native stored-pin selection (`ArchivalRootReferenceFrontendSource.pin`) returns the stored pin and keeps the Local World (`RegistrationNativeServerPinRecompute.native_exact`), exactly as its World-free mirror. -/
theorem pin_sim (current : session.ServerAuthenticationPin) :
    Sim (n := n) (P := P) _
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins current)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin current) := by
  have stored : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin (n := n)
      (RegistrationNativePlatformMldsaProgram.coins (Platform := P)) current = pure (.ok (.Some current)) := by
    funext before
    change (fun result => (result.1, { before with world := (result.2, before.world.2) })) <$>
      simulateQ RegistrationNativePlatformMldsaProgram.coins
        ((RegistrationNativeServerPinRecompute.native current.binding current.public_key).run before.world.1) =
      pure (.ok (.Some current), before)
    rw [RegistrationNativeServerPinRecompute.native_exact, simulateQ_pure, map_pure]
  rw [stored]
  exact sim_pure _

/-- The platform peer reservation: lifted onto the platform natively, run with EnvEffects coins World-externally; the coins only move the World's private accounting. -/
theorem reserve_sim (reservePeer : StateT P ProbComp Bool) :
    Sim (n := n) Bool (StateT.lift reservePeer) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve reservePeer) := by
  intro L p
  have key := coins_mask (n := n) (reservePeer.run p) L.world.1
  have lhs : nativeView <$> ((StateT.lift reservePeer : Native n P Bool).run L).run p =
      (fun r => (r.1, maskLocal L, r.2)) <$> reservePeer.run p := by
    rw [StateT.run_lift, StateT.run_bind]
    simp only [StateT.run_pure, bind_pure_comp, Functor.map_map]
    rfl
  have rhs : (simulateQ PqxdhRecordLiftWorld.effects
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve reservePeer).run (L.world.2, p))).run L.world.1 =
      Prod.map (fun result : Bool × P => (result.1, (L.world.2, result.2))) id <$>
        (simulateQ PqxdhRecordLiftWorld.effects
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (reservePeer.run p))).run L.world.1 := by
    change (simulateQ PqxdhRecordLiftWorld.effects ((fun result : Bool × P => (result.1, (L.world.2, result.2))) <$>
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (reservePeer.run p))).run L.world.1 = _
    rw [simulateQ_map, StateT.run_map]
    rfl
  rw [lhs, rhs, Functor.map_map]
  generalize (simulateQ PqxdhRecordLiftWorld.effects
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins (reservePeer.run p))).run L.world.1 = X at key ⊢
  have regroup : (fun a => publicView L (Prod.map (fun result : Bool × P => (result.1, (L.world.2, result.2))) id a)) <$> X =
      (fun a => publicView L (Prod.map (fun result : Bool × P => (result.1, (L.world.2, result.2))) id a)) <$>
        (Prod.map id maskW <$> X) := by
    rw [Functor.map_map]
    congr 1
    funext v
    exact (publicView_maskW L _).symm
  rw [regroup, key, Functor.map_map]
  congr 1
  funext r
  simp only [publicView, Prod.map, id_eq, maskLocal, maskW_idem]

/-- The source's operand-independent two-KDF accounting prefix (`PrivateKdfState.initialState`/`ratchetState`: two record-request kinds and the native KDF counter) is invisible to the analysis view. -/
theorem sim_precompose {α : Type} (x₁ : Native n P α) (x₂ : M n P α) (related : Sim α x₁ x₂) :
    Sim α (fun before => x₁.run (RegistrationNativePlatformPrivateKdfState.ratchetState
      (RegistrationNativePlatformPrivateKdfState.initialState before))) x₂ := by
  intro L p
  change nativeView <$> (x₁.run (RegistrationNativePlatformPrivateKdfState.ratchetState
    (RegistrationNativePlatformPrivateKdfState.initialState L))).run p = _
  rw [related]
  have same : publicView (α := α) (P := P) (RegistrationNativePlatformPrivateKdfState.ratchetState
      (RegistrationNativePlatformPrivateKdfState.initialState L)) = publicView L := rfl
  have world : maskW (RegistrationNativePlatformPrivateKdfState.ratchetState
      (RegistrationNativePlatformPrivateKdfState.initialState L)).world.1 = maskW L.world.1 := rfl
  rw [same, ← public_input L _ (RegistrationNativePlatformPrivateKdfState.ratchetState
      (RegistrationNativePlatformPrivateKdfState.initialState L)).world.1, world, public_input]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild

/-! ## Axiom dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.nativeView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.nativeView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publicView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publicView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.Sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publicView_maskW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publicView_maskW

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publicView_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.publicView_mask

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.public_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.public_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.native_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.native_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_relational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_relational

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.effect_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.effect_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.capability_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.capability_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.adHash_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.adHash_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.pin_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.pin_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.reserve_sim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.reserve_sim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteBuild.sim_precompose
