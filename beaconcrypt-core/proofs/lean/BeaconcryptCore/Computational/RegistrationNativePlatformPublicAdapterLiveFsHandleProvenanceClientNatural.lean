-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceClientUpdateMap
/-! Pure generic client naturality transports complete low/read/ledger ASTs between arbitrary root and observation types. The two concrete observer maps will discharge selector compatibility internally, with the original public callbacks and poststates retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (Info Roots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (Snapshot)

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)

noncomputable def tauG {A B ObsA ObsB : Type} (f : A → B) (g : ObsA → ObsB) :
    QueryImpl (VSpec B ObsB source KemSK) (OracleComp (VSpec A ObsA source KemSK))
  | .view => mapViewG f <$> (VSpec A ObsA source KemSK).query .view
  | .low parsed query => (fun result => (result.1, g result.2)) <$> (VSpec A ObsA source KemSK).query (.low parsed query)
  | .read transcript request => (VSpec A ObsA source KemSK).query (.read transcript request)
  | .kem handle => (VSpec A ObsA source KemSK).query (.kem handle)

variable {A B ObsA ObsB : Type} (f : A → B) (g : ObsA → ObsB)
variable (lastA : ObsA → Option A) (lastB : ObsB → Option B)
variable (compat : ∀ obs, lastB (g obs) = (lastA obs).map f)
include compat

theorem low_naturalG (currentScope : Option Scope) (query : Low.Domain) (state : StateG A source KemSK) :
    simulateQ (tauG f g) ((lowG lastB currentScope query).run (mapClientG f state)) =
      Prod.map id (mapClientG f) <$> (lowG lastA currentScope query).run state := by
  simp only [lowG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    simulateQ_pure, map_bind, map_pure, tauG, bind_map_left]
  congr 1
  funext view
  congr 1
  funext result
  simp only [Prod.map_apply, id_eq, after_mapG f g lastA lastB compat]

omit compat in
theorem read_naturalG (refused : Option Nat) (request : Request) (state : StateG A source KemSK) :
    simulateQ (tauG (source := source) (KemSK := KemSK) f g)
      ((readG (ObsT := ObsB) refused request).run (mapClientG f state)) =
      Prod.map id (mapClientG f) <$> (readG (ObsT := ObsA) refused request).run state := by
  simp only [readG, StateT.run, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    map_bind, tauG]
  congr 1
  funext decided
  cases decided with
  | policy => simp [readK, mapClientG]
  | stopped => simp [readK, mapClientG]
  | value reply => simp [readK, mapClientG]
  | kem handle =>
      cases handle with
      | none => simp [readK, mapClientG]
      | some handle =>
          by_cases same : refused = some handle
          · simp [readK, mapClientG, same]
          · simp [readK, mapClientG, same, tauG]

local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

theorem ledger_naturalG (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
      (source := source) (KemSK := KemSK) .P).Domain) (state : StateG A source KemSK) :
    simulateQ (tauG f g) ((ledgerG lastB crypto serverKid bounds refused query).run (mapClientG f state)) =
      Prod.map id (mapClientG f) <$> (ledgerG lastA crypto serverKid bounds refused query).run state := by
  cases query with
  | inr request => exact read_naturalG f g refused request state
  | inl query =>
      have lift := OracleComp.map_run_simulateQ_eq_of_query_map_eq
        (lowG (source := source) (KemSK := KemSK) lastA (scopeG query state))
        ((tauG f g).mapStateTBase (lowG lastB (scopeG query state))) (mapClientG f)
        (fun request current => (low_naturalG f g lastA lastB compat _ request current).symm)
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run state.ledger) state
      rw [← QueryImpl.simulateQ_mapStateTBase_run] at lift
      show simulateQ (tauG f g) ((simulateQ (lowG lastB (scopeG query state))
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run state.ledger)).run
          (mapClientG f state) >>= fun result => pure (result.1.1, {result.2 with ledger := result.1.2})) =
        Prod.map id (mapClientG f) <$> ((simulateQ (lowG lastA (scopeG query state))
          (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto codecP serverKid bounds .P) query).run state.ledger)).run state >>=
            fun result => pure (result.1.1, {result.2 with ledger := result.1.2}))
      rw [simulateQ_bind, ← lift, map_bind, bind_map_left]
      simp only [simulateQ_pure, map_pure]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tauG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tauG
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_naturalG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.low_naturalG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.read_naturalG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.read_naturalG

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ledger_naturalG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.ledger_naturalG
