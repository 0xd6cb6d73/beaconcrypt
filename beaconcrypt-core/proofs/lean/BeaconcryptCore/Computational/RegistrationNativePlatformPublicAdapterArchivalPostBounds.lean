-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxProgramBounds
import BeaconcryptCore.Computational.AdaptiveCtxFullOutputPlaintextBudgets
/-! Post-run resource coordinates count actual primitive uniform queries separately from the variable sizes of public HMAC/hash inputs. Each 64-byte lazy-table miss costs at most sixty-four individual uniform calls. The arbitrary-cardinality public coin service costs one uniform call; its cardinality is not renamed as a byte length. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds
open PqxdhSecretInputKdf (HmacSha512 HmacBlock HmacOracle)
open RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation (Book service instrument Slice)

/-- The existing World uniform counter forwards each same primitive draw exactly once. -/
theorem counted_uniform {A : Type} (work : ProbComp A) (bound count : Nat)
    (bounded : work.IsTotalQueryBound bound) :
    ((simulateQ PqxdhRecordLiftWorld.countCoin work).run count).IsTotalQueryBound bound := by
  induction work using OracleComp.inductionOn generalizing bound count with
  | pure value => simp only [simulateQ_pure, StateT.run_pure]; trivial
  | query_bind query next ih =>
    rw [OracleComp.isTotalQueryBound_query_bind_iff] at bounded
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    simp only [PqxdhRecordLiftWorld.countCoin, StateT.run, bind_map_left]
    rw [OracleComp.isTotalQueryBound_query_bind_iff]
    exact ⟨bounded.1, fun reply => ih reply _ _ (bounded.2 reply)⟩

/-- World sampling records its actual primitive draw count without adding another draw. -/
theorem sampled_uniform {n : Nat} {A : Type} (work : ProbComp A) (bound : Nat)
    (before : PqxdhRecordLiftWorld.State n) (bounded : work.IsTotalQueryBound bound) :
    ((PqxdhRecordLiftWorld.sampled work).run before).IsTotalQueryBound bound := by
  simpa only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp,
    IsTotalQueryBound, OracleComp.isQueryBound_map_iff] using
    counted_uniform work bound before.primitive.1.uniform bounded

/-- The actual public platform coin lift keeps every primitive draw and the same external state. -/
theorem coins_run {P A : Type} (work : ProbComp A) (previous : P) :
    (simulateQ RegistrationNativePlatformMldsaProgram.coins work).run previous =
      (fun result => (result, previous)) <$> work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp only [RegistrationNativePlatformMldsaProgram.coins, StateT.run_lift, bind_pure_comp, bind_map_left]
    apply bind_congr
    intro reply
    exact ih reply

def effectCost : RegistrationNativePlatformPublicAdapterEffects.Spec.Domain → Nat
  | .inl _ => 1
  | .inr _ => 64

/-- A direct public coin draw costs one primitive call; a shared BLAKE2b miss costs no more than its sixty-four-byte reply. -/
theorem world_effect_uniform {n : Nat} (selected : RegistrationNativePlatformPublicAdapterEffects.Spec.Domain)
    (before : PqxdhRecordLiftWorld.State n) :
    ((RegistrationNativePlatformPublicAdapterEffects.world selected).run before).IsTotalQueryBound (effectCost selected) := by
  cases selected with
  | inl coin =>
    exact sampled_uniform (unifSpec.query coin : ProbComp _) 1
      (PqxdhRecordLiftWorld.chargeEffect (.inl coin) before)
      (by simp [IsTotalQueryBound, OracleComp.isQueryBound_query_iff])
  | inr bytes =>
    simpa only [RegistrationNativePlatformPublicAdapterEffects.world, PqxdhRecordLiftWorld.effects,
      PqxdhRecordLiftWorld.capability, PqxdhRecordLiftWorld.chargeEffect, StateT.run, bind_pure_comp,
      IsTotalQueryBound, OracleComp.isQueryBound_map_iff, effectCost] using
      sampled_uniform ((CtxRomAuth.ctxRandomOracle ((), bytes)).run before.primitive.2) 64
        (PqxdhRecordLiftWorld.chargeEffect (.inr (.hash bytes)) before)
        (CtxComputationalSecurity.ctxRandomOracle_total_query_bound ((), bytes) before.primitive.2)

/-- The literal current backend coin/hash leaf forwards the same primitive draw budget. -/
theorem leaf_uniform {n : Nat} {I KemSK : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : RegistrationNativePlatformPublicAdapterEffects.Spec.Domain)
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK) :
    ((RegistrationNativePlatformPublicAdapterEffectPhysical.leaf setup checks representation created selected).run before).IsTotalQueryBound (effectCost selected) := by
  cases selected with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterEffectPhysical.leaf, RegistrationNativePlatformSdkReification.backendLeaf,
      RegistrationNativePlatformPublicAdapterEffects.world, StateT.run, IsTotalQueryBound,
      OracleComp.isQueryBound_map_iff, effectCost] using world_effect_uniform (.inl coin) before.world
  | inr bytes =>
    simpa only [RegistrationNativePlatformPublicAdapterEffectPhysical.leaf, RegistrationNativePlatformSdkReification.backendLeaf,
      RegistrationNativePlatformPublicAdapterEffects.world, StateT.run, IsTotalQueryBound,
      OracleComp.isQueryBound_map_iff, effectCost] using world_effect_uniform (.inr bytes) before.world

/-- The actual post service keeps the same terminal backend and platform coin implementation, so its direct effects have the literal primitive budget. -/
theorem effects_uniform {n : Nat} {I KemSK P : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : RegistrationNativePlatformPublicAdapterEffects.Spec.Domain)
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) :
    ((RegistrationNativePlatformPublicAdapterArchivalPost.effects setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins selected).run before).IsTotalQueryBound (effectCost selected) := by
  change ((fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ RegistrationNativePlatformMldsaProgram.coins
      ((RegistrationNativePlatformPublicAdapterEffectPhysical.leaf setup checks representation created selected).run before.1)).run before.2).IsTotalQueryBound _
  rw [coins_run]
  simpa only [Functor.map_map, IsTotalQueryBound, OracleComp.isQueryBound_map_iff] using
    leaf_uniform setup checks representation created selected before.1

/-- Existing R1 lazy sampling uses no more than sixty-four uniform-byte queries, including repeated/cache-hit requests. -/
theorem cache_uniform (message : Pqxdh.Bytes) (cache : HmacOracle.QueryCache) :
    ((HmacOracle.randomOracle message).run cache).IsTotalQueryBound 64 := by
  cases present : cache message with
  | none =>
    rw [QueryImpl.withCaching_run_none uniformSampleImpl present]
    unfold IsTotalQueryBound
    rw [OracleComp.isQueryBound_map_iff]
    exact PqxdhJointKdfGame.uniformFixedBytes_isTotalQueryBound 64
  | some value =>
    rw [QueryImpl.withCaching_run_some uniformSampleImpl present]
    trivial

/-- Real instrumentation makes no primitive randomness query, even on the admitted Extract slice. -/
theorem service_real_uniform (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes)
    (before : PqxdhJointDhExtractFamily.State) :
    ((service hmac (PqxdhJointDhExtractFamily.actualExtract hmac) key message).run before).IsTotalQueryBound 0 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.service_real]
  trivial

/-- The random-oracle post HMAC makes at most sixty-four primitive uniform calls and keeps outside-domain evaluations real. -/
theorem service_rom_uniform (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes)
    (before : PqxdhJointDhExtractFamily.State) :
    ((service hmac HmacOracle.randomOracle key message).run before).IsTotalQueryBound 64 := by
  by_cases inside : Slice key message
  · simp only [service, StateT.run, inside, ite_true]
    unfold IsTotalQueryBound
    rw [OracleComp.isQueryBound_map_iff]
    exact cache_uniform message before.cache
  · simp only [service, StateT.run, inside, ite_false]
    trivial

/-- The private touch bookkeeping does not add a random draw to the post HMAC component. -/
theorem instrument_rom_uniform (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes) (before : Book) :
    ((instrument hmac HmacOracle.randomOracle key message).run before).IsTotalQueryBound 64 := by
  simpa only [instrument, StateT.run, IsTotalQueryBound, OracleComp.isQueryBound_map_iff] using
    service_rom_uniform hmac key message before.family

/-- Real private history/cache/touch observation makes no additional uniform call. -/
theorem instrument_real_uniform (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes) (before : Book) :
    ((instrument hmac (PqxdhJointDhExtractFamily.actualExtract hmac) key message).run before).IsTotalQueryBound 0 := by
  simpa only [instrument, StateT.run, IsTotalQueryBound, OracleComp.isQueryBound_map_iff] using
    service_real_uniform hmac key message before.family

abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalPost.Spec

def uniformCost (rom : Bool) : Spec.Domain → Nat
  | .inl _ => 1
  | .inr (.hmac _ _) => if rom then 64 else 0
  | .inr (.hash _) => 64

/-- The concrete current post service charges one direct draw, at most sixty-four shared-hash draws, and only the oracle variant's HMAC cache-miss draws. -/
theorem query_uniform {n : Nat} {I KemSK P : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (rom : Bool) (selected : Spec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Observed (n := n) (KemSK := KemSK) (P := P)) :
    ((RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins
      (if rom then HmacOracle.randomOracle else PqxdhJointDhExtractFamily.actualExtract setup.hmac) selected).run before).IsTotalQueryBound (uniformCost rom selected) := by
  cases selected with
  | inl coin =>
    simpa only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
      StateT.run, IsTotalQueryBound, OracleComp.isQueryBound_map_iff, uniformCost, effectCost] using
      effects_uniform setup checks representation created (.inl coin) before.1
  | inr selected => cases selected with
    | hmac key message =>
      cases rom with
      | false =>
        simpa only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
          StateT.run, IsTotalQueryBound, OracleComp.isQueryBound_map_iff, uniformCost, Bool.false_eq_true, ite_false] using
          instrument_real_uniform setup.hmac key message before.2
      | true =>
        simpa only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
          StateT.run, IsTotalQueryBound, OracleComp.isQueryBound_map_iff, uniformCost, ite_true] using
          instrument_rom_uniform setup.hmac key message before.2
    | hash bytes =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter,
        StateT.run, IsTotalQueryBound, OracleComp.isQueryBound_map_iff, uniformCost, effectCost] using
        effects_uniform setup checks representation created (.inr bytes) before.1

/-- Unit-weight query accounting is exactly primitive uniform-call accounting. -/
theorem uniform_weighted_iff {Out : Type} (work : ProbComp Out) (bound : Nat) :
    PqxdhRecordLiftCtxProgramBounds.Weighted (fun _ => 1) work bound ↔ work.IsTotalQueryBound bound := by
  induction work using OracleComp.inductionOn generalizing bound with
  | pure value => exact ⟨fun _ => by trivial, fun _ => by trivial⟩
  | query_bind query next ih =>
    rw [PqxdhRecordLiftCtxProgramBounds.Weighted, OracleComp.isQueryBound_query_bind_iff,
      OracleComp.isTotalQueryBound_query_bind_iff]
    exact ⟨fun held => ⟨by omega, fun reply => (ih reply _).mp (held.2 reply)⟩,
      fun held => ⟨by omega, fun reply => (ih reply _).mpr (held.2 reply)⟩⟩

def queryClass : Spec.Domain → Fin 3
  | .inl _ => 0
  | .inr (.hmac _ _) => 1
  | .inr (.hash _) => 2

def Respects {Out : Type} (caps : Fin 3 → Nat) (work : OracleComp Spec Out) : Prop :=
  ∀ kind, work.IsQueryBoundP (fun query => queryClass query = kind) (caps kind)

def uniformBill (rom : Bool) (caps : Fin 3 → Nat) : Nat :=
  caps 0 + (if rom then 64 else 0) * caps 1 + 64 * caps 2

/-- The three actual public post classes combine additively on every adaptive reply path. -/
theorem weighted_uniform {Out : Type} (rom : Bool) (caps : Fin 3 → Nat) (work : OracleComp Spec Out)
    (bounded : Respects caps work) :
    PqxdhRecordLiftCtxProgramBounds.Weighted (uniformCost rom) work (uniformBill rom caps) := by
  have coins := PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    (fun query => queryClass query = 0) 1 work (caps 0) (bounded 0)
  have hmac := PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    (fun query => queryClass query = 1) (if rom then 64 else 0) work (caps 1) (bounded 1)
  have hashes := PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    (fun query => queryClass query = 2) 64 work (caps 2) (bounded 2)
  have both := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _ coins hmac
  have all := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _ both hashes
  have costs : uniformCost rom = (fun query =>
      (if queryClass query = 0 then 1 else 0) +
      (if queryClass query = 1 then (if rom then 64 else 0) else 0) +
      (if queryClass query = 2 then 64 else 0)) := by
    funext query
    rcases query with coin | (⟨key, message⟩ | bytes) <;> simp [uniformCost, queryClass]
  rw [costs]
  simpa only [uniformBill, Nat.one_mul] using all

/-- Whole adaptive post execution on the same terminal backend has the exact real/oracle primitive-uniform allowance. -/
theorem program_uniform {n : Nat} {I KemSK P Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (rom : Bool) (caps : Fin 3 → Nat)
    (work : OracleComp Spec Out) (bounded : Respects caps work)
    (before : RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.Observed (n := n) (KemSK := KemSK) (P := P)) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins
      (if rom then HmacOracle.randomOracle else PqxdhJointDhExtractFamily.actualExtract setup.hmac)) work).run before).IsTotalQueryBound (uniformBill rom caps) := by
  apply (uniform_weighted_iff _ _).mp
  exact PqxdhRecordLiftCtxProgramBounds.weighted_run (uniformCost rom) (fun _ => 1) _ work _ before
    (weighted_uniform rom caps work bounded)
    (fun query current => (uniform_weighted_iff _ _).mpr
      (query_uniform setup checks representation created rom query current))

@[instance_reducible] private noncomputable def replyFintype (selected : Spec.Domain) : Fintype (Spec.Range selected) := by
  cases selected with
  | inl coin => change Fintype (Fin (coin + 1)); infer_instance
  | inr selected => cases selected with
    | hmac key message => change Fintype HmacBlock; infer_instance
    | hash bytes => change Fintype CtxRomAuth.CtxDigest; infer_instance

open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_mono)

/-- Every fixed post program has a finite weighted query bill on all typed reply branches. This supplies a witness from its syntax rather than inferring byte size from a query count. -/
theorem exists_weighted {Out : Type} (cost : Spec.Domain → Nat) (work : OracleComp Spec Out) :
    ∃ bound, Weighted cost work bound := by
  classical
  induction work using OracleComp.inductionOn with
  | pure value => exact ⟨0, by trivial⟩
  | query_bind query next ih =>
    let _ := replyFintype query
    choose bills bounded using ih
    refine ⟨cost query + Finset.univ.sup bills, ?_⟩
    rw [Weighted, OracleComp.isQueryBound_query_bind_iff]
    refine ⟨by omega, fun reply => ?_⟩
    have enough : bills reply ≤ Finset.univ.sup bills := Finset.le_sup (Finset.mem_univ reply)
    exact weighted_mono cost (next reply) _ _ (bounded reply) (by omega)

/-- A proved finite all-reply allowance for this exact post query syntax. It is a resource witness, not a minimum or a bound on pure local computation. -/
noncomputable def syntaxBill {Out : Type} (cost : Spec.Domain → Nat) (work : OracleComp Spec Out) : Nat :=
  Classical.choose (exists_weighted cost work)

theorem syntax_billed {Out : Type} (cost : Spec.Domain → Nat) (work : OracleComp Spec Out) :
    Weighted cost work (syntaxBill cost work) := Classical.choose_spec (exists_weighted cost work)

/-- Submitted HMAC key/message and BLAKE2b message bytes; arbitrary-cardinality uniform draws remain in their separate call-count coordinate. -/
def inputCost : Spec.Domain → Nat
  | .inl _ => 0
  | .inr (.hmac _ message) => 64 + message.length
  | .inr (.hash bytes) => bytes.length

theorem input_billed {Out : Type} (work : OracleComp Spec Out) :
    Weighted inputCost work (syntaxBill inputCost work) := syntax_billed inputCost work

def Sized (hmacBytes hashBytes : Nat) : Spec.Domain → Prop
  | .inl _ => True
  | .inr (.hmac _ message) => message.length ≤ hmacBytes
  | .inr (.hash bytes) => bytes.length ≤ hashBytes

/-- Concrete input-size caps give a useful numeric byte bill; no query-count cap is silently treated as a byte cap. -/
theorem input_bound_of_sizes {Out : Type} (caps : Fin 3 → Nat) (work : OracleComp Spec Out)
    (bounded : Respects caps work) (hmacBytes hashBytes : Nat)
    (sizes : work.AllQueriesSatisfy (Sized hmacBytes hashBytes)) :
    Weighted inputCost work ((64 + hmacBytes) * caps 1 + hashBytes * caps 2) := by
  have hmac := PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    (fun query => queryClass query = 1) (64 + hmacBytes) work (caps 1) (bounded 1)
  have hashes := PqxdhRecordLiftCtxProgramBounds.weighted_indicator
    (fun query => queryClass query = 2) hashBytes work (caps 2) (bounded 2)
  have counted := PqxdhRecordLiftCtxProgramBounds.weighted_add _ _ work _ _ hmac hashes
  have pointwise : ∀ query, Sized hmacBytes hashBytes query → inputCost query ≤
      (if queryClass query = 1 then 64 + hmacBytes else 0) +
      (if queryClass query = 2 then hashBytes else 0) := by
    intro query size
    rcases query with coin | (⟨key, message⟩ | bytes)
    · simp [inputCost, queryClass]
    · simpa [Sized, inputCost, queryClass] using size
    · simpa [Sized, inputCost, queryClass] using size
  exact AdaptiveCtxFullOutputPlaintextBudgets.weighted_of_sizes _ _ work
    (sizes.mono pointwise) _ counted

/-- The actual current post interpreter uses at most qCoin + 64*qHash primitive uniform calls; real public HMAC introduces none. -/
theorem actual_program_uniform {n : Nat} {I KemSK P Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (caps : Fin 3 → Nat)
    (work : OracleComp Spec Out) (bounded : Respects caps work)
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins) work).run before).IsTotalQueryBound (caps 0 + 64 * caps 2) := by
  let observed := (before, (⟨PqxdhJointDhExtractFamily.empty, []⟩ : Book))
  have billed := program_uniform setup checks representation created false caps work bounded observed
  have erased := RegistrationNativePlatformPublicAdapterArchivalPostInstrumentation.program_erase
    setup checks representation created RegistrationNativePlatformMldsaProgram.coins work observed
  rw [← erased]
  simpa only [IsTotalQueryBound, OracleComp.isQueryBound_map_iff, uniformBill,
    Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.add_zero] using billed

/-- The actual post execution exposes separate uniform-call and submitted-input-byte certificates for its same exact adversary. -/
def Resources {n : Nat} {I KemSK P Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (caps : Fin 3 → Nat)
    (work : OracleComp Spec Out) (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) : Prop :=
    ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalPost.interpreter setup checks representation created
      RegistrationNativePlatformMldsaProgram.coins) work).run before).IsTotalQueryBound (caps 0 + 64 * caps 2) ∧
      Weighted inputCost work (syntaxBill inputCost work)

theorem resources {n : Nat} {I KemSK P Out : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (caps : Fin 3 → Nat)
    (work : OracleComp Spec Out) (bounded : Respects caps work)
    (before : RegistrationNativePlatformSdkReification.Backend n KemSK × P) :
    Resources setup checks representation created caps work before :=
  ⟨actual_program_uniform setup checks representation created caps work bounded before, input_billed work⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.counted_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.counted_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.sampled_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.sampled_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.coins_run' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.coins_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.world_effect_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.world_effect_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.leaf_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.leaf_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.effects_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.effects_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.cache_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.cache_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.service_real_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.service_real_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.service_rom_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.service_rom_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.instrument_rom_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.instrument_rom_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.instrument_real_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.instrument_real_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.query_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.query_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniform_weighted_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniform_weighted_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.weighted_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.weighted_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.program_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.program_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.exists_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.exists_weighted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.syntax_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.syntax_billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.input_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.input_billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.input_bound_of_sizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.input_bound_of_sizes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.actual_program_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.actual_program_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds.resources
