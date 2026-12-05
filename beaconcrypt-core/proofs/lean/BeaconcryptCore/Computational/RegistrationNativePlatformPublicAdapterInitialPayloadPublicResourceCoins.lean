-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorld
import BeaconcryptCore.Computational.CtxComputationalSecurity
/-! Original source coin programs retain their actual uniform-query allowance. The saved canonical World's internal frame reservation draws nothing, while a fresh persistent two-chain seed costs 64 byte queries. Logical seed-cache misses are not counted as single uniform-byte requests. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins
open PqxdhRecordLiftInterface
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {n : Nat} {P E ι KemSK Reader Response A : Type} {base : OracleSpec ι}

/-- The original source program's uniform calls are forwarded one for one, independently of any World effect counter. -/
theorem forwarded (work : ProbComp A) (budget : Nat) (bounded : work.IsTotalQueryBound budget) :
    (simulateQ PqxdhServerAuthCtxAmbient.coin work).IsQueryBoundP UniformRoute budget :=
  IsQueryBoundP.of_imp (fun _ _ => True.intro)
    ((isQueryBoundP_true_iff _ _).mpr (PqxdhServerAuthCtxAmbient.coin_bound work budget bounded))

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (before : S) :
    (pure value : StateT S m X) before = pure (value, before) := rfl

/-- The internal canonical frame reservation is pure, including oversized frames, so it adds no uniform request. -/
theorem native_query (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : RawCtxMixedOwner.NativeSpec.Domain) (before : P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := P) (E := E)) query).run before).IsQueryBoundP UniformRoute 0 := by
  have leaf (request : RawCtxMixedOwner.NativeSpec.Domain) :
      (PqxdhServerAuthCtxAmbient.native source (fun _ => none) request).IsQueryBoundP UniformRoute 0 := by
    simpa only [simulateQ_spec_query] using
      (PqxdhServerAuthCtxAmbient.native_other source (fun _ => none) (RawCtxMixedOwner.NativeSpec.query request)).2.2
  rcases query with request | (sealing | (opening | (bytes | frame)))
  case inr.inr.inr.inr =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      RegistrationNativePlatformOrdinaryWriter.write]
    cases capacity : RegistrationNativePlatformOrdinaryWriter.capacity frame with
    | none => simp only [StateT.run, pure_apply, simulateQ_pure, isQueryBoundP_pure]
    | some size =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve, pure_bind,
        StateT.run, pure_apply, simulateQ_pure, isQueryBoundP_pure]
  all_goals
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile,
      StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact leaf _

/-- Complete ordinary native controllers draw no internal source coins under the canonical reservation; the actual outer reservation is accounted separately. -/
theorem native_program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (work : OracleComp RawCtxMixedOwner.NativeSpec A) (before : P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownNative.compile source
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := P) (E := E))) work).run before).IsQueryBoundP UniformRoute 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_run_StateT_of_step
  exact native_query source

/-- The actual persistent post-initial seed has two 32-byte uniform chains and costs at most 64 internal uniform-byte queries. -/
theorem seed : ($ᵗ PqxdhRecordLiftSeed.Seed).IsTotalQueryBound 64 := by
  change (($ᵗ (PqxdhSecretInputKdf.RootOutput × PqxdhSecretInputKdf.RootOutput))).IsTotalQueryBound 64
  rw [SampleableType.uniformSample_prod_eq_bind]
  exact isTotalQueryBound_bind (n₁ := 32) (n₂ := 32) (CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)
    (fun _ => by
      simpa only [bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
        CtxComputationalSecurity.uniformFixedBytes_isTotalQueryBound 32)

/-- Every actual persistent seed lookup has the 64-byte miss bound; a cached lookup draws nothing. -/
theorem seed_lookup (slot : Slot n) (before : PqxdhRecordLiftLazyTable.State (PqxdhRecordLiftWorld.SeedSpec n)) :
    ((PqxdhRecordLiftLazyTable.impl slot).run before).IsTotalQueryBound 64 := by
  cases hit : before.1 slot with
  | none =>
    rw [PqxdhRecordLiftLazyTable.run_miss slot before hit]
    exact (isQueryBound_map_iff _ _ _ _ _).mpr seed
  | some value =>
    rw [PqxdhRecordLiftLazyTable.run_hit slot before value hit]
    trivial

/-- Actual known-reference resolution costs zero, and a hidden seed lookup has the explicit 64-byte allowance on every branch. -/
theorem resolve (role : Role) (reference : KernelRef n) (before : State n) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve role reference).run before).IsQueryBoundP UniformRoute 64 := by
  cases reference with
  | known kernel => simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run_pure, isQueryBoundP_pure]
  | hidden slot =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.resolve, StateT.run,
      bind_pure_comp, isQueryBoundP_map_iff] using
      forwarded ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds) 64 (seed_lookup slot before.seeds)

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

/-- The actual saved ordinary Server callback draws no additional coins internally, retaining all routed record and writer outcomes. -/
theorem server (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route query).run before).run previous).IsQueryBoundP UniformRoute 0 := by
  cases current : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep,
      StateT.run, current, pure_apply, isQueryBoundP_pure]
  | some server =>
    have bill := native_program (E := E) setup.source (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler PqxdhRefinement.absBytes
      (fun _ => server.sender) route codec.frameRead query).run server.records)) previous
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.serverStep, current, StateT.run,
      bind_apply, pure_apply, bind_pure_comp, isQueryBoundP_map_iff] using bill

/-- The actual saved ordinary Beacon callback likewise retains every phase and record result without internal coin draws. -/
theorem beacon (setup : Setup base KemSK) (codec : Codec Reader Response)
    (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State n) (previous : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) owner query).run before).run previous).IsQueryBoundP UniformRoute 0 := by
  cases current : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep,
      StateT.run, current, pure_apply, isQueryBoundP_pure]
  | some phase =>
    have bill := native_program (E := E) setup.source (PqxdhDeploymentNative.logged
      ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩)) previous
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.beaconStep, current, StateT.run,
      bind_apply, pure_apply, bind_pure_comp, isQueryBoundP_map_iff] using bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.forwarded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.forwarded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.native_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.native_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.native_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.native_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.seed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.seed_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.seed_lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.resolve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.resolve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceCoins.beacon
