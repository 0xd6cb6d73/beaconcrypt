-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient
import BeaconcryptCore.Computational.RegistrationNativePrimitiveCosts
/-! The actual effectful slot startup forwards the constructor and Server signing-key samplers. Its real full-pin selection is pure. Failures retain their original initializer draws and optional results. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open PqxdhRecordLiftInterface (WorldSpec)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
private def Coin : (WorldSpec n).Domain → Prop
  | .inr (.inl (.inl _)) => True
  | _ => False
private instance : DecidablePred (Coin (n := n)) := fun query => by
  rcases query with created | ((coin | query) | query) <;> simp only [Coin] <;> infer_instance

private theorem coins_bound {X : Type} (work : ProbComp X) (q : Nat) (bounded : work.IsTotalQueryBound q) :
    (simulateQ (PqxdhRecordLiftInterface.coinLift (n := n)) work).IsQueryBoundP Coin q := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => True) _ work q ((isQueryBoundP_true_iff _ _).mpr bounded)
  intro query
  simp [PqxdhRecordLiftInterface.coinLift, Coin, isQueryBoundP_query_iff]

/-- The source startup counts the actual constructor, including its unused32-byte seed draw, and local ML generation. -/
private theorem source_uniform (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (qInit qGenerate : Nat)
    (initialization : (ensureInit.run ()).IsTotalQueryBound qInit)
    (generation : source.generate.IsTotalQueryBound qGenerate) :
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity).IsQueryBoundP
      Coin (qInit + 32 + qGenerate) := by
  have constructed : ((PqxdhLiveServerConstruction.construct (P := Std.Array U8 151#usize) setup.joint ensureInit identityIndex serverKeyId none).run ()).IsTotalQueryBound (qInit + 32) := by
    simpa only [Option.isNone_none, ite_true] using
      PqxdhLiveServerConstruction.construct_uniform (P := Std.Array U8 151#usize) setup.joint ensureInit qInit
        (fun state => by cases state; exact initialization) identityIndex serverKeyId none ()
  unfold RegistrationNativeHiddenStartup.start
  apply (isQueryBoundP_bind (coins_bound _ (qInit + 32) constructed) (m := qGenerate) ?_).mono (by omega)
  intro built _
  split
  · exact isQueryBoundP_pure _ _ _
  · apply (isQueryBoundP_bind (coins_bound _ qGenerate (RegistrationNativePrimitiveCosts.generation_bound source qGenerate generation)) (m := 0) ?_).mono (by omega)
    intro generated _
    split
    · exact isQueryBoundP_pure _ _ _
    · simp [Coin]

private theorem restricted_bound {ι' : Type} {spec : OracleSpec I} {spec' : OracleSpec ι'} {σ α : Type}
    {p allowed : I → Prop} [DecidablePred p] [DecidablePred allowed] {q : ι' → Prop} [DecidablePred q]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {oa : OracleComp spec α} {k : Nat}
    (bounded : oa.IsQueryBoundP p k) (restricted : oa.IsQueryBoundP (fun t => ¬ allowed t) 0)
    (step : ∀ t s, allowed t → ((impl t).run s).IsQueryBoundP q (if p t then 1 else 0)) (s : σ) :
    ((simulateQ impl oa).run s).IsQueryBoundP q k := by
  induction oa using OracleComp.inductionOn generalizing k s with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded restricted
    have permitted : allowed t := by
      rcases restricted.1 with h | h
      · exact not_not.mp h
      · exact absurd h (Nat.lt_irrefl 0)
    rw [simulateQ_query_bind, StateT.run_bind]
    have rest : ∀ x ∈ support ((impl t).run s),
        ((simulateQ impl (mx x.1)).run x.2).IsQueryBoundP q (if p t then k - 1 else k) := by
      intro x _
      exact ih x.1 (bounded.2 x.1) (by simpa [permitted] using restricted.2 x.1) x.2
    have joined := isQueryBoundP_bind (step t s permitted) rest
    refine joined.mono ?_
    rcases bounded.1 with h | h
    · simp [h]
    · by_cases hp : p t
      · simp only [hp, ite_true]
        omega
      · simp [hp]


private def startupQuery : (WorldSpec n).Domain → Bool
  | .inl _ => true
  | .inr (.inl (.inl _)) => true
  | .inr (.inl (.inr (.hash _))) => true
  | _ => false

private theorem coin_bound {α : Type} (p : (WorldSpec n).Domain → Prop) [DecidablePred p]
    (coin : ∀ q, ¬ p (.inr (.inl (.inl q)))) (work : ProbComp α) :
    (simulateQ PqxdhRecordLiftInterface.coinLift work : OracleComp (WorldSpec n) α).IsQueryBoundP p 0 := by
  induction work using OracleComp.inductionOn with
  | pure x => simp [simulateQ_pure]
  | query_bind t mx ih =>
    rw [simulateQ_query_bind]
    change IsQueryBoundP (liftM ((WorldSpec n).query (.inr (.inl (.inl t)))) >>= _) p 0
    rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (coin t), fun u => ?_⟩
    simpa [coin t] using ih u

/-- The current startup retains actual constructor and Server credential draws, then pure full-pin selection. The original hash allowance remains conservative. -/
private theorem start_bound (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (p : (WorldSpec n).Domain → Prop) [DecidablePred p] (k : Nat)
    (coin : ∀ q, ¬ p (.inr (.inl (.inl q)))) (created : ∀ c, ¬ p (.inl c))
    (_hashed : ∀ bytes, p (.inr (.inl (.inr (.hash bytes)))) → 0 < k) :
    (RegistrationNativeHiddenStartup.start (n := n) setup source ensureInit identityIndex serverKeyId identity).IsQueryBoundP p k := by
  unfold RegistrationNativeHiddenStartup.start
  refine (isQueryBoundP_bind (m := k) (coin_bound p coin _) fun constructed _ => ?_).mono (by omega)
  split
  · exact isQueryBoundP_pure _ _ _
  · refine (isQueryBoundP_bind (m := k) (coin_bound p coin _) fun generated _ => ?_).mono (by omega)
    split
    · exact isQueryBoundP_pure _ _ _
    · rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (created _), fun _ => ?_⟩
      simp only [created, ite_false]
      exact isQueryBoundP_pure _ _ _

private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun value => (value, before)) <$> work := bind_pure_comp _ _

private theorem client_step (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (t : (WorldSpec n).Domain)
    (s : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × Unit)
    (allowed : startupQuery t = true) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
        (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit)) route).flattenStateT t).run s).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.UniformRoute (if Coin t then 1 else 0) := by
  rcases t with c | (coinQuery | request) | record
  · simp only [QueryImpl.flattenStateT, StateT.run, StateT.mk, isQueryBoundP_map_iff,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.initializeWorld, Coin, ite_false]
    cases s.1.server <;> exact isQueryBoundP_pure _ _ _
  · simp [QueryImpl.flattenStateT, StateT.run, StateT.mk,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects,
      PqxdhServerAuthCtxAmbient.coin, lift_apply, AdaptiveCtxDynamicKnownBounds.UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, Coin]
  · cases request with
    | hash bytes =>
      simp [QueryImpl.flattenStateT, StateT.run, StateT.mk,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded, CborRecordWorldClient.refusal,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.privateWork,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.effects,
        RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.capability,
        PqxdhServerAuthCtxAmbient.hash, lift_apply, AdaptiveCtxDynamicKnownBounds.UniformRoute, AdaptiveCtxQueryBounds.SourceUniform, Coin]
    | _ => simp [startupQuery] at allowed
  · simp [startupQuery] at allowed


/-- The exact compiled slot startup derives its uniform bill from the initializer and ML generator alone. -/
theorem client_bound (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (identity : PqxdhJointIdentity.PublicIdentity) (qInit qGenerate : Nat)
    (initialization : (ensureInit.run ()).IsTotalQueryBound qInit)
    (generation : source.generate.IsTotalQueryBound qGenerate) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client (n := n)
      setup wire route source ensureInit identityIndex serverKeyId identity).IsQueryBoundP
      AdaptiveCtxDynamicKnownBounds.UniformRoute (qInit + 32 + qGenerate) := by
  have restricting := start_bound (n := n) setup source ensureInit identityIndex serverKeyId identity
    (fun t => ¬ startupQuery t = true) 0 (by simp [startupQuery]) (by simp [startupQuery]) (by simp [startupQuery])
  have transported := restricted_bound
    (source_uniform setup source ensureInit identityIndex serverKeyId identity qInit qGenerate initialization generation)
    restricting (client_step setup wire route)
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase PqxdhRecordLiftWorld.initial, ())
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, isQueryBoundP_map_iff] using transported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup.client_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotUniformStartup.client_bound
