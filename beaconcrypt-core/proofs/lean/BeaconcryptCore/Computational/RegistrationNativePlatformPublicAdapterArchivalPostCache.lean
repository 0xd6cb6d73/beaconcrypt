-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds
/-! The whole adaptive archival post client uses the same incoming Extract and BLAKE2b caches as its source and LQ primitive components. This component transport retains prior history and admitted touches and does not assert a correspondence between the earlier protocol runtimes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache
open PqxdhSecretInputKdf (HmacSha512 HmacBlock HmacOracle)
open RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation (Book service instrument)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalPost.Spec
abbrev State := CtxRomAuth.CtxRO.QueryCache × Book

/-- The existing uniform counter is an erased observation of the same exact primitive sample. -/
theorem counted_reply {Out : Type} (work : ProbComp Out) (count : Nat) :
    Prod.fst <$> (simulateQ PqxdhRecordLiftWorld.countCoin work).run count = work := by
  induction work using OracleComp.inductionOn generalizing count with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp only [PqxdhRecordLiftWorld.countCoin, StateT.run, bind_map_left]
    apply bind_congr
    intro reply
    exact ih reply (count + 1)

noncomputable def interpreter (hmac : HmacSha512)
    (extract : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp)) :
    QueryImpl Spec (StateT State ProbComp)
  | .inl coin => fun before => (fun reply => (reply, before)) <$> (unifSpec.query coin : ProbComp _)
  | .inr (.hmac key message) => fun before => (fun result => (result.1, (before.1, result.2))) <$>
      (instrument hmac extract key message).run before.2
  | .inr (.hash bytes) => fun before => (fun result => (result.1, (result.2, before.2))) <$>
      (CtxRomAuth.ctxRandomOracle ((), bytes)).run before.1

def project {n : Nat} {KemSK P : Type}
    (before : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Observed
      (n := n) (KemSK := KemSK) (P := P)) : State :=
  (before.1.1.world.primitive.2, before.2)

/-- Each actual source post query has exactly the same reply and both retained caches, at arbitrary incoming private histories. -/
theorem source_query {n : Nat} {I KemSK P : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (extract : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp))
    (selected : Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Observed
      (n := n) (KemSK := KemSK) (P := P)) :
    Prod.map id project <$> ((RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter
      setup checks representation created RegistrationNativePlatformMldsaProgram.coins extract selected).run before) =
      (interpreter setup.hmac extract selected).run (project before) := by
  cases selected with
  | inl coin =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
      RegistrationNativePlatformPublicAdapterArchivalPost.effects,
      RegistrationNativePlatformPublicAdapterEffectPhysical.leaf,
      RegistrationNativePlatformSdkReification.backendLeaf,
      RegistrationNativePlatformMldsaProgram.lift_coins,
      PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.sampled,
      PqxdhRecordLiftWorld.countCoin, simulateQ_spec_query,
      PqxdhRecordLiftWorld.chargeEffect, RegistrationNativePlatformSdkReification.worldBackend,
      StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq, project, interpreter]
    rfl
  | inr selected => cases selected with
    | hmac key message =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
        interpreter, StateT.run, Functor.map_map, project, Prod.map, id_eq]
    | hash bytes =>
      have erased := congrArg (fun computation =>
        (fun result : CtxRomAuth.CtxDigest × CtxRomAuth.CtxRO.QueryCache =>
          (result.1, (result.2, before.2))) <$> computation)
        (counted_reply ((CtxRomAuth.ctxRandomOracle ((), bytes)).run before.1.1.world.primitive.2)
          before.1.1.world.primitive.1.uniform)
      simpa only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
        RegistrationNativePlatformPublicAdapterArchivalPost.effects,
        RegistrationNativePlatformPublicAdapterEffectPhysical.leaf,
        RegistrationNativePlatformSdkReification.backendLeaf,
        RegistrationNativePlatformMldsaProgram.lift_coins, StateT.run_lift,
        PqxdhRecordLiftWorld.effects, PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.sampled,
        PqxdhRecordLiftWorld.chargeEffect, RegistrationNativePlatformSdkReification.worldBackend,
        StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq, project, interpreter] using erased

/-- An arbitrary adaptive source post client retains exactly its actual replies and both incoming shared caches. -/
theorem source_program {n : Nat} {I KemSK P Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (extract : QueryImpl HmacOracle (StateT HmacOracle.QueryCache ProbComp))
    (work : OracleComp Spec Out)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Observed
      (n := n) (KemSK := KemSK) (P := P)) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter
        setup checks representation created RegistrationNativePlatformMldsaProgram.coins extract) work).run before =
      (simulateQ (interpreter setup.hmac extract) work).run (project before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ project
    (source_query setup checks representation created extract) work before

def lqProject {KemSK : Type} (before : PqxdhServerAuthNative.NativeState KemSK) : State :=
  (before.2.ctx, ⟨before.1, before.2.ghost.touches⟩)

noncomputable def lqInterpreter {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) :
    QueryImpl Spec (PqxdhServerAuthNative.NativeGame KemSK)
  | .inl coin => fun before => (fun reply => (reply, before)) <$> (unifSpec.query coin : ProbComp _)
  | .inr (.hmac key message) => PqxdhServerAuthNative.nativeHmac setup seed scalar key message
  | .inr (.hash bytes) => PqxdhServerAuthNative.nativeHash bytes

/-- The existing LQ native public HMAC has exactly the same reply, Extract history/cache and touches; its incoming BLAKE2b cache is retained. -/
theorem lq_hmac {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (key : HmacBlock) (message : Pqxdh.Bytes) (before : PqxdhServerAuthNative.NativeState KemSK) :
    Prod.map id lqProject <$> (PqxdhServerAuthNative.nativeHmac setup seed scalar key message).run before =
      (interpreter setup.hmac HmacOracle.randomOracle (.inr (.hmac key message))).run (lqProject before) := by
  simp only [interpreter, instrument, StateT.run, Functor.map_map, lqProject]
  change (fun result => (result.1, (result.2.2.ctx,
      (⟨result.2.1, result.2.2.ghost.touches⟩ : Book)))) <$>
        (PqxdhServerAuthNative.nativeHmac setup seed scalar key message).run before =
    (fun result : HmacBlock × PqxdhJointDhExtractFamily.State => (result.1,
      (before.2.ctx, (⟨result.2,
        if RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Slice key message
          then before.2.ghost.touches ++ [.adversary message] else before.2.ghost.touches⟩ : Book)))) <$>
      (service setup.hmac HmacOracle.randomOracle key message).run before.1
  rw [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_rom
    setup.hmac setup.joint setup.dh seed scalar key message before.1]
  unfold PqxdhServerAuthNative.nativeHmac
  have forwarded := (PqxdhExtractRomFamily.rom_forward setup.hmac setup.joint setup.dh seed scalar).2.2 key message
  by_cases inside : key = PqxdhSecretInputKdf.zeroSalt ∧ message.length = 192
  · simp only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Slice, inside, and_self, ite_true]
    rw [StateT.run_bind]
    simp only [PqxdhServerAuthNative.nativeTouch, PqxdhServerAuthNative.localState,
      StateT.run, pure_bind]
    simp only [PqxdhServerRelatedRootConsumer.familyImpl, StateT.run, forwarded, Functor.map_map]
    rfl
  · simp only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Slice, inside, ite_false,
      PqxdhServerRelatedRootConsumer.familyImpl, StateT.run, forwarded, Functor.map_map]
    rfl

/-- All three legacy LQ primitive services agree with the same cache interpreter, without exposing any native protocol fields. -/
theorem lq_query {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (selected : Spec.Domain) (before : PqxdhServerAuthNative.NativeState KemSK) :
    Prod.map id lqProject <$> (lqInterpreter setup seed scalar selected).run before =
      (interpreter setup.hmac HmacOracle.randomOracle selected).run (lqProject before) := by
  cases selected with
  | inl coin =>
    simp only [lqInterpreter, interpreter, StateT.run, Functor.map_map, Prod.map, id_eq]
  | inr selected => cases selected with
    | hmac key message => exact lq_hmac setup seed scalar key message before
    | hash bytes =>
      simp only [lqInterpreter, interpreter, PqxdhServerAuthNative.nativeHash,
        StateT.run, Functor.map_map, lqProject, Prod.map, id_eq]

/-- The full adaptive post client has the exact same LQ component interpretation for arbitrary prior family/cache/history. -/
theorem lq_program {I KemSK Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp Spec Out) (before : PqxdhServerAuthNative.NativeState KemSK) :
    Prod.map id lqProject <$> (simulateQ (lqInterpreter setup seed scalar) work).run before =
      (simulateQ (interpreter setup.hmac HmacOracle.randomOracle) work).run (lqProject before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ lqProject
    (lq_query setup seed scalar) work before

/-- Instantiating a local LQ primitive adapter copies both actual incoming caches and the entire prior family/touch history. The protocol template is private and unused by post queries. -/
def install {KemSK : Type} (caches : State) (template : PqxdhServerAuthNative.NativeState KemSK) :
    PqxdhServerAuthNative.NativeState KemSK :=
  (caches.2.family,
    { template.2 with
      ctx := caches.1
      ghost := {template.2.ghost with touches := caches.2.touches} })

/-- Current-source and LQ primitive components run the same adaptive post client from the same actual incoming caches, constructed internally. This compares only the post components. -/
theorem component {n : Nat} {I KemSK P Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp Spec Out)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Observed
      (n := n) (KemSK := KemSK) (P := P))
    (template : PqxdhServerAuthNative.NativeState KemSK) :
    Prod.map id project <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter
        setup checks representation created RegistrationNativePlatformMldsaProgram.coins HmacOracle.randomOracle) work).run before =
      Prod.map id lqProject <$>
        (simulateQ (lqInterpreter setup seed scalar) work).run (install (project before) template) := by
  rw [source_program, lq_program]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.counted_reply' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.counted_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.source_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.source_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.source_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.lq_hmac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.lq_hmac

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.lq_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.lq_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.lq_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.lq_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostCache.component
