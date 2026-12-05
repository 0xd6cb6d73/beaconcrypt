-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourcePhysical
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorWitness

/-! The existing joined source/root execution, restricted to actual production commands, projects forward to the complete initial/read/clock model. This projection retains the literal current and frozen source carriers, event tape, read history and dispatch ordinal while dropping only the additional high ledger and root proof metadata. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log Spec)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential


local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)
local notation "HighSpec" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Spec (source := source) (KemSK := KemSK)
local notation "Ledger" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "Knowledge" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.State (n := n) configuration created credential
local notation "ClockState" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.State (n := n) configuration created credential

/-- Production commands and current reads retain their exact operands when embedded in the joined high interface. -/
def production : QueryImpl Combined (OracleComp HighSpec)
  | .inl query => (HighSpec).query (.inl (.inl query))
  | .inr request => (HighSpec).query (.inr request)

/-- Dropping only the high secrecy ledger retains the full actual current/frozen source carriers and clocks. -/
def ledgerToClock (before : Ledger) : ClockState :=
  (((before.1, before.2.1.initial, before.2.2), (before.2.1.history, before.2.1.reads)), before.2.1.clock)

/-- The root-aware companion projects through its exact actual source carrier, never through an inverse of native state. -/
noncomputable def toClock (before : Knowledge) : ClockState :=
  ledgerToClock configuration created credential
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential before.1)

/-- Each production wrapper keeps precisely the original initial/read query, source tape, frozen prestate and dispatch timing. -/
theorem ledger_query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : Ledger) :
    Prod.map id (ledgerToClock configuration created credential) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration created credential
        serverKid bounds bit) (production (source := source) (KemSK := KemSK) query)).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration created credential bit query).run
      (ledgerToClock configuration created credential before) := by
  cases query with
  | inr request => rfl
  | inl query => cases query with
    | inl ordinary =>
      simp only [production, simulateQ_spec_query,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.ordinary,
        StateT.run, Functor.map_map]
      rfl
    | inr selected => cases selected with
      | build session left right =>
        by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
        · simp only [production, simulateQ_spec_query,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge,
            ledgerToClock, StateT.run, ite_eq_left admitted, Functor.map_map]
          rw [nextClock_challenge]
          simp only [ite_eq_left admitted]
          rfl
        · simp only [production, simulateQ_spec_query,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialReadModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.handler,
            RegistrationNativePlatformPublicAdapterLiveDisclosureInitialModel.challenge,
            ledgerToClock, StateT.run, ite_eq_right admitted, map_pure]
          rw [nextClock_challenge]
          simp only [ite_eq_right admitted]
          rfl

/-- Every joined root-knowledge production query projects forward to the same complete actual source/clock query. -/
theorem joined_query (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (query : (Combined).Domain) (before : Knowledge) :
    Prod.map id (toClock configuration created credential) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration created credential
        correct serverKid bounds bit) (production (source := source) (KemSK := KemSK) query)).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration created credential bit query).run
      (toClock configuration created credential before) := by
  have knowledge := RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.program_erase
    configuration created credential correct serverKid bounds bit (production (source := source) (KemSK := KemSK) query) before
  have source := RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_erase
    configuration created credential correct serverKid bounds bit (production (source := source) (KemSK := KemSK) query) before.1
  have first := congrArg (fun action => Prod.map id (fun high => ledgerToClock configuration created credential
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.erase configuration created credential high)) <$> action) knowledge
  have second := congrArg (fun action => Prod.map id (ledgerToClock configuration created credential) <$> action) source
  simp only [Functor.map_map] at first second
  exact first.trans (second.trans (ledger_query configuration created credential serverKid bounds bit query _))

/-- Every adaptive joined production program preserves the exact actual frozen carrier, physical source tape and dispatch clock under the forward projection. -/
theorem joined_program {Value : Type} (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp Combined Value) (before : Knowledge) :
    Prod.map id (toClock configuration created credential) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel.handler configuration created credential
        correct serverKid bounds bit) (simulateQ (production (source := source) (KemSK := KemSK)) work)).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClockModel.handler configuration created credential bit) work).run
      (toClock configuration created credential before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (toClock configuration created credential)
    (joined_query configuration created credential correct serverKid bounds bit) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.production

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.ledgerToClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.ledgerToClock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.toClock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.ledger_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.ledger_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.joined_program
