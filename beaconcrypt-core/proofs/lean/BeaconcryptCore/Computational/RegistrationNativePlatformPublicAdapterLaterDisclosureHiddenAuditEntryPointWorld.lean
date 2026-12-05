-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointEnvironment

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! Named complete entry draws sit beside the unchanged private World interface. Startup, record traffic, gates and post work keep their original capabilities; only actual entry misses reach the point sampler. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (EnvEffects WorldSpec Slot effectLift coinLift)
variable {n : Nat}

/-- The complete original World interface with a private named full-output draw for actual entry misses. -/
abbrev EntryWorldPointSpec (n : Nat) := WorldSpec n + (Pqxdh.Bytes →ₒ PqxdhServerAuthKeySchedule.Output)

/-- Restricted entry effects retain their exact original World route, while named misses retain the same point coordinate. -/
noncomputable def entryPointWorld : QueryImpl (EntryPointSpec n) (OracleComp (EntryWorldPointSpec n))
  | .inl query => OracleComp.lift ((EntryWorldPointSpec n).query (.inl (.inr (.inl query))))
  | .inr point => OracleComp.lift ((EntryWorldPointSpec n).query (.inr point))

/-- The original miss semantics in the complete World: one full Output draw, with every original capability untouched. -/
noncomputable def entryWorldUniform : QueryImpl (EntryWorldPointSpec n) (OracleComp (WorldSpec n))
  | .inl query => OracleComp.lift ((WorldSpec n).query query)
  | .inr _ => simulateQ coinLift ($ᵗ PqxdhServerAuthKeySchedule.Output)

/-- The same first-touch service beside the complete original World, retaining the whole allocator/cache and concrete overflow output. -/
noncomputable def entryWorldLazy : QueryImpl (EntryWorldPointSpec n) (StateT (EntryPointAux n) (OracleComp (WorldSpec n)))
  | .inl query => StateT.lift (OracleComp.lift ((WorldSpec n).query query))
  | .inr point => fun before => simulateQ coinLift ((RegistrationNativeG3FirstTouch.lazySlots (.inr point)).run before)

private theorem point_coins_world {A : Type} (work : ProbComp A) :
    simulateQ (effectLift (n := n)) (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins work) =
      simulateQ coinLift work := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, ← QueryImpl.simulateQ_compose]
  congr 1

/-- The restricted named-miss compiler commutes with the literal original embedding into the complete World. -/
theorem entry_point_world_source {A : Type} (work : OracleComp (EntryPointSpec n) A) :
    simulateQ entryWorldUniform (simulateQ entryPointWorld work) = simulateQ effectLift (simulateQ entryPointUniform work) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  congr 1
  funext query
  rcases query with query | point
  · rfl
  · simp only [QueryImpl.apply_compose, entryPointWorld, simulateQ_spec_query, entryWorldUniform, entryPointUniform]
    exact (point_coins_world ($ᵗ PqxdhServerAuthKeySchedule.Output)).symm

/-- The complete-World lazy interpretation is exactly the original restricted interpretation on the same entire allocator/cache state. -/
theorem entry_point_world_lazy {A : Type} (work : OracleComp (EntryPointSpec n) A) (before : EntryPointAux n) :
    (simulateQ entryWorldLazy (simulateQ entryPointWorld work)).run before =
      simulateQ effectLift ((simulateQ entryPointLazy work).run before) := by
  rw [← QueryImpl.simulateQ_compose]
  symm
  apply simulateQ_StateT_compose entryPointLazy effectLift (entryWorldLazy ∘ₛ entryPointWorld)
  intro query current
  rcases query with query | point
  · simp only [entryPointLazy, entryPointWorld, QueryImpl.apply_compose, simulateQ_spec_query, entryWorldLazy,
      StateT.run_lift, simulateQ_bind, simulateQ_pure]
    rfl
  · simp only [QueryImpl.apply_compose, entryPointWorld, simulateQ_spec_query, entryWorldLazy, entryPointLazy,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.liftLocal, StateT.run]
    exact point_coins_world _

/-- Every original World request is forwarded literally without access to the private point allocator. -/
noncomputable def entryWorldOriginal : QueryImpl (WorldSpec n) (OracleComp (EntryWorldPointSpec n)) :=
  fun query => OracleComp.lift ((EntryWorldPointSpec n).query (.inl query))

/-- An original stateful World program forwards its entire result and reached state through the enlarged oracle. -/
noncomputable def entryWorldLift {S A : Type} (work : StateT S (OracleComp (WorldSpec n)) A) :
    StateT S (OracleComp (EntryWorldPointSpec n)) A := fun before => simulateQ entryWorldOriginal (work.run before)

/-- A point-naming entry program retains its original state and point identities when placed beside the complete World. -/
noncomputable def entryPointLiftWorld {S A : Type} (work : StateT S (OracleComp (EntryPointSpec n)) A) :
    StateT S (OracleComp (EntryWorldPointSpec n)) A := fun before => simulateQ entryPointWorld (work.run before)

/-- Uniform interpretation leaves every arbitrary original World program literally unchanged. -/
theorem entry_world_original_source {A : Type} (work : OracleComp (WorldSpec n) A) :
    simulateQ entryWorldUniform (simulateQ entryWorldOriginal work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryWorldOriginal, entryWorldUniform]
    exact bind_congr ih

/-- Every arbitrary original World program retains the entire private allocator/cache while preserving its exact original effects, replies and adaptive continuation. -/
theorem entry_world_original_lazy {A : Type} (work : OracleComp (WorldSpec n) A) (before : EntryPointAux n) :
    (simulateQ entryWorldLazy (simulateQ entryWorldOriginal work)).run before =
      (fun result => (result, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryWorldOriginal, entryWorldLazy, StateT.run_bind,
      StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
    exact bind_congr fun reply => ih reply before

/-- The stateful World-point interpreter retains the full original state next to the private allocator/cache. -/
noncomputable def entryWorldRunHandler {ι S : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) :
    QueryImpl spec (StateT (S × EntryPointAux n) (OracleComp (WorldSpec n))) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ entryWorldLazy ((impl query).run before.1)).run before.2

/-- Combining the state and private World-point sampler one query at a time equals the nested interpretation of the complete original free program. -/
theorem entry_world_run_nested {ι S A : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n))))
    (work : OracleComp spec A) (before : S) (aux : EntryPointAux n) :
    (simulateQ (entryWorldRunHandler impl) work).run (before, aux) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ entryWorldLazy ((simulateQ impl work).run before)).run aux := by
  induction work using OracleComp.inductionOn generalizing before aux with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    have head : (entryWorldRunHandler impl query).run (before, aux) =
        (fun result => (result.1.1, (result.1.2, result.2))) <$>
          (simulateQ entryWorldLazy ((impl query).run before)).run aux := rfl
    rw [head, bind_map_left]
    apply bind_congr
    intro result
    exact ih result.1.1 result.1.2 result.2

/-- The stateful named-entry handler commutes with the literal World embedding, retaining the entire semantic and private sampler state. -/
theorem entry_point_world_handler {ι S : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryPointSpec n)))) (query : spec.Domain)
    (before : S) (aux : EntryPointAux n) :
    (entryWorldRunHandler (fun query => entryPointLiftWorld (impl query)) query).run (before, aux) =
      simulateQ effectLift ((entryPointRunHandler impl query).run (before, aux)) := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryWorldLazy (simulateQ entryPointWorld ((impl query).run before))).run aux =
    simulateQ effectLift ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryPointLazy ((impl query).run before)).run aux)
  rw [entry_point_world_lazy, simulateQ_map]

/-- Removing the private World-point sampler from a combined-state query is exactly its nested first projection. -/
theorem entry_world_projection {ι S : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) (query : spec.Domain)
    (before : S × EntryPointAux n) :
    Prod.map id Prod.fst <$> (entryWorldRunHandler impl query).run before =
      Prod.fst <$> (simulateQ entryWorldLazy ((impl query).run before.1)).run before.2 := by
  simp only [entryWorldRunHandler, StateT.run, Functor.map_map]
  rfl

/-- An unchanged original stateful World program has its exact full result and state after private sampler projection. -/
theorem entry_world_lift_projection {A S : Type} (work : StateT S (OracleComp (WorldSpec n)) A)
    (before : S) (aux : EntryPointAux n) :
    Prod.fst <$> (simulateQ entryWorldLazy ((entryWorldLift work).run before)).run aux = work.run before := by
  change Prod.fst <$> (simulateQ entryWorldLazy (simulateQ entryWorldOriginal (work.run before))).run aux = _
  rw [entry_world_original_lazy]
  simp only [Functor.map_map]
  exact id_map _

/-- Literal probability coins inside the existing first-touch interface. -/
noncomputable def entryWorldPointCoins : QueryImpl unifSpec (OracleComp RegistrationNativeG3FirstTouch.Spec) :=
  fun coin => OracleComp.lift (RegistrationNativeG3FirstTouch.Spec.query (.inl coin))

/-- The uniform named-point interpretation retains the full original output distribution. -/
noncomputable def entryWorldPointUniform : QueryImpl RegistrationNativeG3FirstTouch.Spec ProbComp
  | .inl coin => unifSpec.query coin
  | .inr _ => $ᵗ PqxdhServerAuthKeySchedule.Output

/-- Interpret the complete original World with its whole reached state beside named point requests. No accounting projection is hidden in this generic lift. -/
noncomputable def entryWorldPointInterpret {S : Type} (world : QueryImpl (WorldSpec n) (StateT S ProbComp)) :
    QueryImpl (EntryWorldPointSpec n) (StateT S (OracleComp RegistrationNativeG3FirstTouch.Spec))
  | .inl query => entryWorldPointCoins.mapStateTBase world query
  | .inr point => StateT.lift (OracleComp.lift (RegistrationNativeG3FirstTouch.Spec.query (.inr point)))

private theorem world_point_coin_source {A : Type} (work : ProbComp A) :
    simulateQ entryWorldPointUniform (simulateQ entryWorldPointCoins work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryWorldPointCoins, entryWorldPointUniform]
    exact bind_congr ih

/-- The generic probability-to-point lift preserves the literal entire reached World state on original World programs, before any accounting normalization. -/
theorem entry_world_original_interpretation {S A : Type}
    (world : QueryImpl (WorldSpec n) (StateT S ProbComp)) (work : OracleComp (WorldSpec n) A) (before : S) :
    simulateQ entryWorldPointUniform ((simulateQ (entryWorldPointInterpret world)
      (simulateQ entryWorldOriginal work)).run before) = (simulateQ world work).run before := by
  rw [← QueryImpl.simulateQ_compose]
  have same : entryWorldPointInterpret world ∘ₛ entryWorldOriginal = entryWorldPointCoins.mapStateTBase world := by
    funext query
    simp only [QueryImpl.apply_compose, entryWorldOriginal, simulateQ_spec_query, entryWorldPointInterpret]
  rw [same, ← QueryImpl.simulateQ_mapStateTBase_run, world_point_coin_source]

private theorem world_coin_program {A : Type} (work : ProbComp A) :
    RegistrationNativeG3MetricCoins.program (n := n) work = simulateQ coinLift work := by
  rw [RegistrationNativeG3MetricCoins.program, ← QueryImpl.simulateQ_compose]
  congr 1

private theorem world_point_fresh_source {S : Type} (point : Pqxdh.Bytes) (before : S) :
    simulateQ entryWorldPointUniform (do
      let output ← OracleComp.lift (RegistrationNativeG3FirstTouch.Spec.query (.inr point))
      pure (output, before)) = (fun output => (output, before)) <$> ($ᵗ PqxdhServerAuthKeySchedule.Output) := by
  simp only [bind_pure_comp, simulateQ_map, simulateQ_spec_query, entryWorldPointUniform]
  rfl

private theorem world_point_metric_step {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (EntryWorldPointSpec n).Domain)
    (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        ((CborRecordWorldSimulation.guarded setup codec route ∘ₛ entryWorldUniform) query).run before =
      simulateQ entryWorldPointUniform ((entryWorldPointInterpret
        (RegistrationNativeG3MetricWorld.handler setup codec route) query).run (RegistrationNativeG3MetricWorld.mask before)) := by
  rcases query with query | point
  · simp only [QueryImpl.apply_compose, entryWorldUniform, simulateQ_spec_query, entryWorldPointInterpret,
      QueryImpl.mapStateTBase, StateT.run_mk]
    rw [world_point_coin_source]
    simpa only [simulateQ_spec_query] using RegistrationNativeG3MetricWorld.program_source setup codec route
      (OracleComp.lift ((WorldSpec n).query query)) before
  · simp only [QueryImpl.apply_compose, entryWorldUniform, entryWorldPointInterpret, StateT.run_lift]
    have law := RegistrationNativeG3MetricCoins.program_source setup codec route ($ᵗ PqxdhServerAuthKeySchedule.Output) before
    rw [← RegistrationNativeG3MetricWorld.program_source, world_coin_program] at law
    exact law.trans (world_point_fresh_source point (RegistrationNativeG3MetricWorld.mask before)).symm

/-- The uniform named-point program is the original World execution after the explicit approved accounting projection. The entire semantic World and arbitrary client output remain in the result. -/
theorem entry_world_point_metric_source {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route) (simulateQ entryWorldUniform work)).run before =
      simulateQ entryWorldPointUniform ((simulateQ (entryWorldPointInterpret
        (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run (RegistrationNativeG3MetricWorld.mask before)) := by
  have law := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (CborRecordWorldSimulation.guarded setup codec route ∘ₛ entryWorldUniform)
    (entryWorldPointUniform.mapStateTBase (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)))
    RegistrationNativeG3MetricWorld.mask (world_point_metric_step setup codec route) work before
  simpa only [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_mapStateTBase_run] using law

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryWorldPointSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryWorldPointSpec

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.EntryWorldPointSpec excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorld excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldUniform

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldUniform includes [BeaconcryptCore.Computational.PqxdhRecordLiftInterface.coinLift]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLazy includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouch.lazySlots]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_source excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldOriginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldOriginal

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldOriginal excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLift

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLift includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldOriginal]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLiftWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLiftWorld

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointLiftWorld includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorld]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_source excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_lazy excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldRunHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldRunHandler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldRunHandler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldLazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_run_nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_run_nested

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_run_nested includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldRunHandler]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_handler

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_handler includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_world_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_projection excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_lift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_lift_projection

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_lift_projection includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointCoins' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointCoins

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointCoins excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointUniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointUniform

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointUniform excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointInterpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointInterpret

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldPointInterpret includes [QueryImpl.mapStateTBase]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_source includes [BeaconcryptCore.Computational.RegistrationNativeG3MetricWorld.program_source, BeaconcryptCore.Computational.RegistrationNativeG3MetricCoins.program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_interpretation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_original_interpretation includes [QueryImpl.simulateQ_mapStateTBase_run]
