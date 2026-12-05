-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenanceRead
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClientCore
/-! Generic initial-client maps retain the captured pre-Build view, source clock and public transcript. Naturality keeps the same original callbacks and the complete reached client state while changing only root and observation coordinates. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- A captured dispatch maps its exact saved view and root table without changing its public fields. -/
def mapDispatchGI {A B : Type} (f : A → B) (held : DispatchH A) : DispatchH B :=
  ⟨held.session, held.left, held.right, mapViewG f held.view, mapRootsG f held.roots,
    held.publicBefore, held.apiPosition, held.sourceOrdinal⟩

/-- Initial mapping retains the complete lower client and the same optional captured dispatch. -/
def mapStateGI {A B : Type} (f : A → B) (before : StateGI A source KemSK) : StateGI B source KemSK :=
  ⟨mapClientG f before.core, before.selected.map (mapDispatchGI f), before.transcript,
    before.application, before.sourceOrdinal⟩

/-- Mapping captured roots to bytes is the canonical initial dispatch realization. -/
theorem mapDispatchGI_realize {A : Type} (f : A → ratchet.RatchetChain) (held : DispatchH A) :
    mapDispatchGI f held = mapDispatchH f held := rfl

/-- The complete generic map specializes to the canonical initial byte projection. -/
theorem mapStateGI_realize {A : Type} (f : A → ratchet.RatchetChain) (before : StateGI A source KemSK) :
    mapStateGI f before = projCI f before := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Both the ordinary reply and actual pre-call view follow the same root map. -/
theorem lowViewG_naturalG {A B ObsA ObsB : Type} (f : A → B) (g : ObsA → ObsB)
    (lastA : ObsA → Option A) (lastB : ObsB → Option B)
    (compat : ∀ obs, lastB (g obs) = (lastA obs).map f)
    (scope : Option Scope) (query : Low.Domain) (before : StateG A source KemSK) :
    simulateQ (tauG f g) ((lowViewG lastB scope query).run (mapClientG f before)) =
      Prod.map (Prod.map id (mapViewG f)) (mapClientG f) <$>
        (lowViewG lastA scope query).run before := by
  simp only [lowViewG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, simulateQ_pure, map_bind, map_pure, tauG, bind_map_left]
  congr 1
  funext view
  congr 1
  funext result
  simp only [Prod.map_apply, id_eq, after_mapG f g lastA lastB compat]

local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec
  (source := source) (KemSK := KemSK)

set_option backward.isDefEq.respectTransparency false in
/-- Every original initial query retains its full captured metadata under the same coordinate map. -/
theorem initialG_naturalG {A B ObsA ObsB : Type} (f : A → B) (g : ObsA → ObsB)
    (lastA : ObsA → Option A) (lastB : ObsB → Option B)
    (compat : ∀ obs, lastB (g obs) = (lastA obs).map f)
    (refused : Option Nat) (bit : Bool) (query : (Combined).Domain)
    (before : StateGI A source KemSK) :
    simulateQ (tauG f g) ((initialG lastB refused bit query).run (mapStateGI f before)) =
      Prod.map id (mapStateGI f) <$> (initialG lastA refused bit query).run before := by
  rcases query with ((query | challenge) | request)
  · simp only [initialG, mapStateGI, StateT.run, simulateQ_bind, simulateQ_pure]
    erw [low_naturalG f g lastA lastB compat]
    simp only [bind_map_left, map_bind, map_pure]
    rfl
  · cases challenge with
    | build session left right =>
      by_cases allowed : !before.selected.isSome ∧
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
      · simp only [initialG, mapStateGI, Option.isSome_map, ite_eq_left allowed,
          StateT.run, simulateQ_bind, simulateQ_pure]
        erw [lowViewG_naturalG f g lastA lastB compat]
        simp only [bind_map_left, map_bind, map_pure]
        rfl
      · simp only [initialG, mapStateGI, Option.isSome_map, ite_eq_right allowed,
          StateT.run, simulateQ_pure, map_pure]
        rfl
  · simp only [initialG, mapStateGI, StateT.run, simulateQ_bind, simulateQ_pure]
    erw [readT_naturalG f g]
    simp only [bind_map_left, map_bind, map_pure]
    rfl

#guard_full_output_values mapDispatchGI includes [mapViewG, mapRootsG]
#guard_full_output_values mapStateGI includes [mapClientG, mapDispatchGI]
#guard_full_output_values initialG_naturalG includes [low_naturalG, lowViewG_naturalG, readT_naturalG]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapDispatchGI' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapDispatchGI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapStateGI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapStateGI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapDispatchGI_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapDispatchGI_realize
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapStateGI_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.mapStateGI_realize
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.lowViewG_naturalG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.lowViewG_naturalG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialG_naturalG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance.initialG_naturalG
