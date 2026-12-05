-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistoryCuts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenReadyAt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenHistoryReady
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemand
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceDemandEmpty
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSessions
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceProfile
import BeaconcryptCore.Computational.RegistrationNativePlatformLorSourceAcceptedCall
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The same original native hidden execution is recorded with exact callback snapshots. Its source equation derives the symbolic preimages needed for before-success native material protection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory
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
local notation "nativeTyped" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped
  (n := n) setup checks canonical source sign (Fin.val (Prod.snd t)) (Fin.val (Prod.fst t)) (setup.dh.publicKey p.scalar)
  view failure allocation reserveRegistration reservePeer reserveFrame erased helper
  (RegistrationNativePlatformConcreteSource.writer reservePackets) p.candidate p.seed p.scalar route
  (Fin.val (Prod.snd t)) p.profile.pairs p.profile.publicKey p.profile.challenge
local notation "NativeFullState" => RegistrationNativeLedger.State × (RegistrationNativePlatformPublicFrontend.State source Platform ×
  (RegistrationNativeSelectiveHiddenInterpreter.State n KemSK RegistrationNativeKemSwitchSource.Phase × PqxdhRecordLiftWorld.State n))
/-- Record the actual native callback states without changing the original monitored hidden execution. -/
noncomputable def run (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
    (full serverKid bounds nativeTyped)) (RegistrationNativeInterface.asModeO .P (compile bit work {}))).run
      ((RegistrationNativeLedger.empty,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source p.candidate before), [])
/-- Erasing only callback snapshots restores the original complete monitored native hidden run. -/
theorem run_erases (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State) :
    Prod.map id Prod.fst <$> run setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKid bounds bit work before =
    RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds nativeTyped .P (compile bit work {})
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source p.candidate before) := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases
    (full serverKid bounds nativeTyped) (RegistrationNativeInterface.asModeO .P (compile bit work {}))
    (RegistrationNativeLedger.empty,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source p.candidate before) []
/-- The native snapshot run retains exactly the evaluated same-run symbolic callback snapshots. -/
theorem run_source (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) (before : State) :
    Prod.map id (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.snapshotProject source p.candidate) <$>
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run
        setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
        serverKid bounds bit work before =
    run setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKid bounds bit work before := by
  unfold run RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenConcreteHistory.run
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenCall.typed
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.program_source
    setup checks canonical source sign t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper (RegistrationNativePlatformConcreteSource.writer reservePackets)
    p.candidate p.seed p.scalar route t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
    serverKid bounds (RegistrationNativeInterface.asModeO .P (compile bit work {})) ((RegistrationNativeLedger.empty, before), [])
/-- Each actual native selected-session Build has only protected material messages, including histories that later fail. -/
theorem native_selected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (before : State) (ownersEmpty : before.1.1.beacons = []) (keysEmpty : before.2.kem.1.keys = []) (initialCounter : before.1.1.parsedAccepts = 0) (initialMarker : before.2.kem.2 = none)
    (result : (A × Monitor) × (NativeFullState × List (Step NativeFullState)))
    (supported : result ∈ support (run
      setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work before))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∀ snapshot ∈ result.2.2, ∀ application : Option Pqxdh.Bytes,
      snapshot.query = .inl (.inr (.build designation.session application)) →
      ∀ previous : RegistrationNativePlatformBoundCompiler.PublicState Platform,
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source view failure allocation
        erased helper sign (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer)
        ((RegistrationNativePlatformServerFrontendProgram.program designation.session (RegistrationNativeRawAdapter.application application)).run
          snapshot.before.2.1.1.server)).run previous).AllQueriesSatisfy
        (fun query => match query with
          | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate message
          | .inr _ => True) := by
  rw [← run_source setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    serverKid bounds bit work before, support_map] at supported
  obtain ⟨symbolicResult, symbolicSupported, rfl⟩ := supported
  intro snapshot member application queried previous
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.snapshotProject, Prod.map_def, id_eq] at member
  obtain ⟨wordSnapshot, wordMember, rfl⟩ := List.mem_map.mp member
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild.history_selected
    setup checks source sign budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    drawn serverKid bounds bit work bounded before ownersEmpty keysEmpty initialCounter initialMarker symbolicResult symbolicSupported
    designation stored eligible unchanged picked wordSnapshot wordMember application queried previous
#guard_full_output_values run includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler, RegistrationNativeFullCompiler.handler, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual]
#guard_full_output_values run excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values run_erases includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases]
#guard_full_output_values run_erases excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values run_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.program_source]
#guard_full_output_values run_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values native_selected includes [run_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeBuild.history_selected]
#guard_full_output_values native_selected excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.native_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.native_selected
