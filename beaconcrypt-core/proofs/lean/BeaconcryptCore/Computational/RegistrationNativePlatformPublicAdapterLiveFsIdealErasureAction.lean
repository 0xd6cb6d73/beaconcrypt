-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureFactory
/-! Fold the original free action through its internally established per-query restriction. Every step keeps one joint original reply and reached state; the final Create action obtains its restriction from the existing premise-free program theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- Evaluate the same original free syntax with a handler for its proven actual query forms. -/
noncomputable def evalAllowed {ι A : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] (allowed : ι → Prop)
    (handler : (query : ι) → allowed query → m (spec query))
    (work : OracleComp spec A) : AllQueriesSatisfy work allowed → m A :=
  OracleComp.recOn (motive := fun work => AllQueriesSatisfy work allowed → m A) work
    (fun value _ => pure value)
    (fun query next ih good =>
      let facts := (allQueriesSatisfy_query_bind_iff query next allowed).mp good
      handler query facts.1 >>= fun reply => ih reply (facts.2 reply))

/-- The restricted fold keeps the original pure value. -/
theorem evalAllowed_pure {ι A : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] (allowed : ι → Prop)
    (handler : (query : ι) → allowed query → m (spec query))
    (value : A) (good : AllQueriesSatisfy (pure value : OracleComp spec A) allowed) :
    evalAllowed allowed handler (pure value) good = pure value := rfl

/-- A query step consumes that same query's reply and recurses on its actual continuation. -/
theorem evalAllowed_query {ι A : Type} {spec : OracleSpec ι}
    {m : Type → Type} [Monad m] (allowed : ι → Prop)
    (handler : (query : ι) → allowed query → m (spec query))
    (query : ι) (next : spec query → OracleComp spec A)
    (good : AllQueriesSatisfy (liftM (spec.query query) >>= next) allowed) :
    evalAllowed allowed handler (liftM (spec.query query) >>= next) good =
      handler query ((allQueriesSatisfy_query_bind_iff query next allowed).mp good).1 >>= fun reply =>
        evalAllowed allowed handler (next reply)
          (((allQueriesSatisfy_query_bind_iff query next allowed).mp good).2 reply) := rfl

/-- Concrete leaf equations compose through one original free action and its complete reached state. -/
theorem evalAllowed_run_map {ι A J σ τ : Type} {spec : OracleSpec ι} {base : OracleSpec J}
    (allowed : ι → Prop) (projection : σ → τ)
    (original : QueryImpl spec (StateT σ (OracleComp base)))
    (erased : (query : ι) → allowed query → StateT τ (OracleComp base) (spec query))
    (leaf : ∀ query proof before,
      Prod.map id projection <$> (original query).run before = (erased query proof).run (projection before))
    (work : OracleComp spec A) (good : AllQueriesSatisfy work allowed) (before : σ) :
    Prod.map id projection <$> (simulateQ original work).run before =
      (evalAllowed allowed erased work good).run (projection before) := by
  revert good before
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro good before
      rfl
  | query_bind query next ih =>
      intro good before
      have facts := (allQueriesSatisfy_query_bind_iff query next allowed).mp good
      have query_run : ((spec.query query).cont <$> original (spec.query query).input).run before =
          (original query).run before := by
        change (id <$> original query).run before = (original query).run before
        rw [id_map]
      rw [evalAllowed_query]
      simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, map_bind]
      rw [query_run, ← leaf query facts.1 before]
      simp only [bind_map_left]
      congr 1
      funext result
      exact ih result.1 (facts.2 result.1) result.2



/-- A concrete same-result leaf field law is threaded through the original action's supported continuations. -/
theorem allowed_run_preserves_field {ι A J σ F : Type} {spec : OracleSpec ι} {base : OracleSpec J}
    (allowed : ι → Prop) (field : σ → F)
    (original : QueryImpl spec (StateT σ (OracleComp base)))
    (leaf : ∀ query, allowed query → ∀ before result,
      result ∈ support ((original query).run before) → field result.2 = field before)
    (work : OracleComp spec A) (good : AllQueriesSatisfy work allowed)
    (before : σ) (result : A × σ) (supported : result ∈ support ((simulateQ original work).run before)) :
    field result.2 = field before := by
  revert good before result supported
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro good before result supported
      simp only [simulateQ_pure, StateT.run_pure] at supported
      have same : result = (value, before) := by simpa using supported
      cases same
      rfl
  | query_bind query next ih =>
      intro good before result supported
      have facts := (allQueriesSatisfy_query_bind_iff query next allowed).mp good
      have query_run : ((spec.query query).cont <$> original (spec.query query).input).run before =
          (original query).run before := by
        change (id <$> original query).run before = (original query).run before
        rw [id_map]
      simp only [simulateQ_bind, simulateQ_query, StateT.run_bind] at supported
      rw [query_run] at supported
      obtain ⟨step, step_supported, remaining⟩ := mem_support_bind_peel _ _ supported
      exact (ih step.1 (facts.2 step.1) step.2 result remaining).trans
        (leaf query facts.1 before step step_supported)



/-- The concrete world lens preserves the actual frontend owner list for every complete supported result. -/
theorem world_work_beacons {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.RecordState n)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec) A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork work).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.worldWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.nativeWork, StateT.run, Functor.map_map] at supported
  obtain ⟨raw, _, same⟩ := mem_support_map_peel _ _ supported
  cases same
  rfl

/-- The real runtime mask leaves the frontend list intact on the same world-query result. -/
theorem world_masked_beacons {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : (PqxdhRecordLiftInterface.EnvEffects n) query ×
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.World.maskedQueries,
    finish_native_run] at supported
  obtain ⟨raw, raw_supported, same⟩ := mem_support_map_peel _ _ supported
  cases same
  change raw.2.1.1.beacons = before.1.1.beacons
  exact world_work_beacons (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.effects query) before raw raw_supported

/-- The original provider lens preserves the frontend list on its same complete supported result. -/
theorem provider_work_beacons {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : A × RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork
        (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork work)).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.cellWork,
    RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.providerWork, StateT.run,
    simulateQ_map] at supported
  obtain ⟨raw, _, same⟩ := mem_support_map_peel _ _ supported
  cases same
  rfl


section CreateGeneration
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P I KemSK : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
variable (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

/-- Fold the actual original Create generation with its query restriction supplied internally. -/
noncomputable def erasedCreateGeneration (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64) :
    StateT (SlotViewType n source P KemSK)
      (OracleComp RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.ServiceSpec)
      (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) :=
  evalAllowed
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed edPin keyId)
    (erasedCreateAllowed (source := source) setup selected pairs publicKey challenge edPin keyId)
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
      (n := n) (source := source) setup edPin mlPin keyId [])
    (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries setup edPin mlPin keyId [])

/-- The actual entire Create generation keeps one original result and full projected reached state, without a caller restriction. -/
theorem create_generation_view
    (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) (position : Nat)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK) :
    Prod.map id (slotView direction position) <$>
        (simulateQ
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
            setup checks representation created selected pairs publicKey challenge)
          (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
            (n := n) (source := source) setup edPin mlPin keyId [])).run before =
      (erasedCreateGeneration (source := source) setup selected pairs publicKey challenge edPin mlPin keyId).run
        (slotView direction position before) := by
  unfold erasedCreateGeneration
  exact evalAllowed_run_map _ _ _ _
    (fun query proof current => trusted_create_allowed_view setup selected pairs publicKey challenge
      checks representation created edPin keyId query proof direction position current) _ _ before

/-- Every concrete allowed Create leaf retains the actual frontend list on the same returned state. -/
theorem trusted_create_beacons (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (keyId : U64)
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.QueryAllowed edPin keyId query)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK) query ×
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
        setup checks representation created selected pairs publicKey challenge query).run before)) :
    result.2.1.1.beacons = before.1.1.beacons := by
  rcases allowed with ⟨coin, rfl⟩ | rfl | rfl
  · exact world_masked_beacons (.inl coin) before result supported
  · exact provider_work_beacons
      (RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
        (.inr (.inl .create))) before result supported
  · exact world_masked_beacons (.inr (.appendOwner keyId edPin .fresh)) before result supported

/-- The whole actual Create generation retains its old frontend list, with all local restrictions discharged internally. -/
theorem create_generation_beacons (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) ×
      RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.trusted
        setup checks representation created selected pairs publicKey challenge)
      (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program
        (n := n) (source := source) setup edPin mlPin keyId [])).run before)) :
    result.2.1.1.beacons = before.1.1.beacons :=
  allowed_run_preserves_field _
    (fun current : RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.State n source P KemSK => current.1.1.beacons) _
    (fun query proof current actual support_actual => trusted_create_beacons setup selected pairs publicKey challenge
      checks representation created edPin keyId query proof current actual support_actual)
    _ (RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries
      setup edPin mlPin keyId []) before result supported

end CreateGeneration

#guard_full_output_values evalAllowed includes [OracleComp.recOn]
#guard_full_output_values erasedCreateGeneration includes [evalAllowed, erasedCreateAllowed, RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_pure' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_pure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_query' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_run_map' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.evalAllowed_run_map
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCreateGeneration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.erasedCreateGeneration
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.allowed_run_preserves_field' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.allowed_run_preserves_field
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_work_beacons
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_masked_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.world_masked_beacons
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.provider_work_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.provider_work_beacons
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.trusted_create_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.trusted_create_beacons
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_beacons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.create_generation_beacons
