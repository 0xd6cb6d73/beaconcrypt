-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersBuild

/-! Source frontend owner-index preservation and allocation footprints compose through the actual Beacon state transformers. These local facts will be transported through the World-only restriction used by the external Finish callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativeBeaconFrontend (M Owner Trusted State)
open RegistrationWorldAgreementCompiler (EnvState)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK Auxiliary α β : Type}

private def frontIndices (owners : State mlSource) : List Nat := owners.map (·.worldOwner)

/-- A source World request that appends no owner; private primitive queries have no World allocation effect. -/
def SourceFrozen : (Trusted n KemSK).Domain → Prop
  | .inl effect => Frozen effect
  | .inr _ => True

/-- A source frontend computation preserves its owner-index list and emits no World-owner allocation request. -/
def FrontKeeps (work : M n KemSK mlSource Auxiliary α) : Prop :=
  ∀ owners env, (∀ r ∈ support ((work.run owners).run env), frontIndices r.1.2 = frontIndices owners) ∧
    ((work.run owners).run env).AllQueriesSatisfy (SourceFrozen (KemSK := KemSK))

/-- A literal source reply preserves the frontend allocation invariant. -/
theorem front_pure (value : α) : FrontKeeps (pure value : M n KemSK mlSource Auxiliary α) := by
  intro owners env
  refine ⟨?_, allQueriesSatisfy_pure _ _⟩
  intro r reached
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  cases reached
  rfl

/-- Sequential source computations preserve the frontend allocation invariant. -/
theorem front_bind (work : M n KemSK mlSource Auxiliary α) (next : α → M n KemSK mlSource Auxiliary β)
    (first : FrontKeeps work) (rest : ∀ value, FrontKeeps (next value)) : FrontKeeps (work >>= next) := by
  intro owners env
  constructor
  · intro r reached
    simp only [StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, called, continued⟩ := reached
    exact ((rest middle.1.1 middle.1.2 middle.2).1 r continued).trans ((first owners env).1 middle called)
  · simp only [StateT.run_bind]
    exact allQueriesSatisfy_bind (first owners env).2 (fun middle => (rest middle.1.1 middle.1.2 middle.2).2)

/-- Mapping a source reply preserves the frontend allocation invariant. -/
theorem front_map (f : α → β) (work : M n KemSK mlSource Auxiliary α) (kept : FrontKeeps work) : FrontKeeps (f <$> work) := by
  rw [map_eq_bind_pure_comp]
  exact front_bind _ _ kept (fun value => front_pure (f value))

/-- Simulating any source program with locally preserved leaves preserves the frontend allocation invariant. -/
theorem front_simulate {κ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (M n KemSK mlSource Auxiliary)) (kept : ∀ query, FrontKeeps (impl query))
    (work : OracleComp spec α) : FrontKeeps (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact front_pure value
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact front_bind _ _ (kept query) ih

/-- A source environment computation cannot update the owner list; its own footprint supplies the remaining allocation fact. -/
theorem front_lift (work : StateT (EnvState Auxiliary) (OracleComp (Trusted n KemSK)) α)
    (safe : ∀ env, (work.run env).AllQueriesSatisfy (SourceFrozen (KemSK := KemSK))) :
    FrontKeeps (StateT.lift work : M n KemSK mlSource Auxiliary α) := by
  intro owners env
  constructor
  · intro r reached
    simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at reached
    obtain ⟨inner, _called, rfl⟩ := reached
    rfl
  · simp only [StateT.run_lift, bind_pure_comp, StateT.run_map]
    exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (safe env)

/-- Forwarded nonallocating World effects preserve the source owner-index list. -/
theorem front_effect (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) (frozen : Frozen query) :
    FrontKeeps (RegistrationNativeBeaconFrontend.effect query : M n KemSK mlSource Auxiliary _) := by
  apply front_lift
  intro env
  simp only [StateT.run_lift]
  exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr frozen) (fun _ => allQueriesSatisfy_pure _ _)

/-- Updating the actual environment journal preserves the source owner-index list and performs no World request. -/
theorem front_env (change : EnvState Auxiliary → EnvState Auxiliary) :
    FrontKeeps (RegistrationNativeBeaconFrontend.updateEnv change : M n KemSK mlSource Auxiliary Unit) := by
  apply front_lift
  intro env
  exact allQueriesSatisfy_pure _ _

/-- Changing a source phase preserves each owner's immutable World index. -/
theorem front_phase (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    FrontKeeps (RegistrationNativeBeaconFrontend.updatePhase index phase : M n KemSK mlSource Auxiliary Unit) := by
  intro owners env
  constructor
  · intro r reached
    simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at reached
    cases reached
    cases found : owners[index]? with
    | none => rfl
    | some owner =>
      simp only [frontIndices, List.map_set]
      have below := (List.getElem?_eq_some_iff.mp found).1
      have same : (owners.map (·.worldOwner))[index]? = some owner.worldOwner := by simp only [List.getElem?_map, found, Option.map_some]
      exact (List.getElem?_eq_some_iff.mp same).2 ▸ List.set_getElem_self (by simpa only [List.length_map] using below)
  · exact allQueriesSatisfy_pure _ _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.SourceFrozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.SourceFrozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.FrontKeeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.FrontKeeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_simulate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_env' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_env

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.front_phase
