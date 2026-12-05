-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! An erasable callback-state history executes the named concrete current Word frontend and original initial-payload monitor. The concrete actual selective-hidden backend retains original service replies and complete World state. Every snapshot and original ledger entry is derived from that same supported source run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ)
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (budget : PqxdhDeploymentInterface.Budget) (t : Target budget) (p : Prefix KemSK)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "input" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh p.seed p.scalar
local notation "inside" => RegistrationNativeSecretWordProtection.inside (setup.joint.staticDh p.seed (setup.dh.publicKey p.scalar))
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "native" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.handler (n := n) setup canonical route sign p.seed p.scalar p.candidate (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "State" => (RegistrationNativePlatformSecretWordOrdinary.State source Platform × RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.State n KemSK)

local notation "actualTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed (n := n)
  setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
local notation "FullState" => RegistrationNativeLedger.State × State
local notation "full" => RegistrationNativeFullCompiler.handler setup.source.crypto canonical
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step Executed entry)
/-- Execute the actual closed Word source and original monitor while recording complete callback snapshots. -/
noncomputable def run (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State) :
    ProbComp ((A × Monitor) × (FullState × List (Step FullState))) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler (full serverKid bounds actualTyped))
    (RegistrationNativeInterface.asModeO .P (compile bit work {}))).run ((RegistrationNativeLedger.empty, before), [])
/-- Only erasable snapshot metadata distinguishes this constructor from the original complete native source. -/
theorem run_erases (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State) :
    Prod.map id Prod.fst <$> run setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before =
    RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds actualTyped .P (compile bit work {}) before :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases
    (full serverKid bounds actualTyped) (RegistrationNativeInterface.asModeO .P (compile bit work {})) (RegistrationNativeLedger.empty, before) []
/-- The concrete snapshot output is the same supported actual callback history. -/
theorem run_executed (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State)
    (result : (A × Monitor) × (FullState × List (Step FullState)))
    (supported : result ∈ support (run setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before)) :
    Executed (full serverKid bounds actualTyped) (RegistrationNativeLedger.empty, before) result.2.2 result.2.1 := by
  obtain ⟨added, appended, actual⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_executed
    (full serverKid bounds actualTyped) (RegistrationNativeInterface.asModeO .P (compile bit work {})) (RegistrationNativeLedger.empty, before) [] result supported
  exact appended.symm ▸ actual

/-- The recorded callback data erases to exactly the same complete native ledger transcript. -/
theorem run_records (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State)
    (result : (A × Monitor) × (FullState × List (Step FullState)))
    (supported : result ∈ support (run setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before)) :
    result.2.2.map entry = result.2.1.1.transcript := by
  have recorded := RegistrationNativeSecretWordTargetPath.records (full serverKid bounds actualTyped)
    (fun current => current.1.transcript)
    (fun query current next reached => RegistrationNativeLedgerJournal.handler_records _ setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) serverKid bounds query current next reached)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.executed_path _
      (run_executed setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
        serverKid bounds bit work before result supported))
  simpa only [RegistrationNativeLedger.empty, List.nil_append] using recorded.symm

/-- The snapshot's erased outcome belongs to the actual original source, with no caller execution equation. -/
theorem run_supported (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State)
    (result : (A × Monitor) × (FullState × List (Step FullState)))
    (supported : result ∈ support (run setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before)) :
    (result.1, result.2.1) ∈ support
      (RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds actualTyped .P (compile bit work {}) before) := by
  rw [← run_erases setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before, support_map]
  exact Set.mem_image_of_mem (Prod.map id Prod.fst) supported

#guard_full_output_values run includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile, RegistrationNativeFullCompiler.handler]
#guard_full_output_values run_erases includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases]
#guard_full_output_values run_executed includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_executed]
#guard_full_output_values run_records includes [run_executed, RegistrationNativeLedgerJournal.handler_records]
#guard_full_output_values run_supported includes [run_erases]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_executed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_executed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run_supported
