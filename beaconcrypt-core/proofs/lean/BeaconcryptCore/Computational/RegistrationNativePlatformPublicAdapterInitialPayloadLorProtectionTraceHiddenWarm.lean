-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup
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
/-! The actual warm native hidden run uses the same successful startup credential, eager material table and reached World. Before-success selection derives its cold invariants internally from that startup receipt. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor compile)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ)
variable {n : Nat} {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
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
local notation "NativeFullState" => RegistrationNativeLedger.State × (RegistrationNativePlatformPublicFrontend.State source Platform ×
  (RegistrationNativeSelectiveHiddenInterpreter.State (budget.cap 4 + budget.cap 5) KemSK RegistrationNativeKemSwitchSource.Phase ×
    PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)))
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step)
/-- Record the literal native hidden warm run after actual startup, retaining its full material cache and World. -/
noncomputable def warm (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :=
  let sign := RegistrationNativeMldsa.owned source started.credential
  let typed := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped
    (n := budget.cap 4 + budget.cap 5) setup checks canonical source sign t.2.val t.1.val (setup.dh.publicKey p.scalar)
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) p.candidate p.seed p.scalar route
    t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
    (RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKid bounds typed))
    (RegistrationNativeInterface.asModeO .P (compile bit work {}))).run
      ((RegistrationNativeLedger.empty, ((started.frontend, previous),
        (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK)
          (none : RegistrationNativeKemSwitchSource.Phase) budget materials, reached))), [])
/-- Dropping only snapshot metadata restores the actual complete original native hidden runner. -/
theorem warm_erases (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    Prod.map id Prod.fst <$> warm setup checks source budget t p view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work materials previous started reached =
  let sign := RegistrationNativeMldsa.owned source started.credential
  let typed := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.nativeTyped
    (n := budget.cap 4 + budget.cap 5) setup checks canonical source sign t.2.val t.1.val (setup.dh.publicKey p.scalar)
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper
    (RegistrationNativePlatformConcreteSource.writer reservePackets) p.candidate p.seed p.scalar route
    t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
  RegistrationNativeFullCompiler.run setup.source.crypto canonical serverKid bounds typed .P (compile bit work {})
    ((started.frontend, previous),
      (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK)
        (none : RegistrationNativeKemSwitchSource.Phase) budget materials, reached)) := by
  unfold warm
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases _ _ _ []
/-- The actual successful startup identifies this native warm run with the constructed same-history symbolic projection. -/
theorem warm_source (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (before reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (supported : (some started, reached) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
        (setup.joint.publicKeys p.seed)).run before)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run
      setup checks source (RegistrationNativeMldsa.owned source started.credential) budget t p view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKeyId bounds bit work
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold
        (KemSK := KemSK) source budget materials previous started reached) =
    warm setup checks source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
      serverKeyId bounds bit work materials previous started reached := by
  unfold warm RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.run
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_native
    setup source ensureInit identityIndex serverKeyId (setup.joint.publicKeys p.seed) budget materials previous
    before reached started supported p.candidate]
/-- Frozen eligible challenge Builds in the actual warm native source have only protected material queries, without any initial-state or later-success premise. -/
theorem warm_selected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (startup : (some started, reached) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKid
        (setup.joint.publicKeys p.seed)).run PqxdhRecordLiftWorld.initial))
    (result : (A × Monitor) × (NativeFullState × List (Step NativeFullState)))
    (supported : result ∈ support (warm setup checks source budget t p view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work materials previous started reached))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t) :
    ∀ snapshot ∈ result.2.2, ∀ application : Option Pqxdh.Bytes,
      snapshot.query = .inl (.inr (.build designation.session application)) →
      ∀ frame : RegistrationNativePlatformBoundCompiler.PublicState Platform,
      ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := budget.cap 4 + budget.cap 5) setup.source view failure allocation
        erased helper (RegistrationNativeMldsa.owned source started.credential) (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer)
        ((RegistrationNativePlatformServerFrontendProgram.program designation.session (RegistrationNativeRawAdapter.application application)).run
          snapshot.before.2.1.1.server)).run frame).AllQueriesSatisfy
        (fun query => match query with
          | .inl message => RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate message
          | .inr _ => True) := by
  obtain ⟨ownersEmpty, keysEmpty, initialCounter, initialMarker⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_conditions
      setup source ensureInit identityIndex serverKid (setup.joint.publicKeys p.seed) budget materials previous
      PqxdhRecordLiftWorld.initial reached started startup
  rw [← warm_source setup checks source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    ensureInit identityIndex serverKid bounds bit work materials previous started PqxdhRecordLiftWorld.initial reached startup] at supported
  have selectedBuilds := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.native_selected (n := budget.cap 4 + budget.cap 5)
    setup checks source (RegistrationNativeMldsa.owned source started.credential) budget t p view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper reservePackets drawn serverKid bounds bit work bounded
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold
      (KemSK := KemSK) source budget materials previous started reached)
    ownersEmpty keysEmpty initialCounter initialMarker result supported designation stored eligible unchanged picked
  intro snapshot member application queried frame
  apply (selectedBuilds snapshot member application queried frame).mono
  intro query selectedQuery
  cases query <;> exact selectedQuery
#guard_full_output_values warm includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeSource.actual, RegistrationNativeMldsa.owned, RegistrationNativePlatformG3UniformOpaqueNative.privateState, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile]
#guard_full_output_values warm excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values warm_erases includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases]
#guard_full_output_values warm_erases excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values warm_source includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_native]
#guard_full_output_values warm_source excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values warm_selected includes [warm_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_conditions, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.native_selected]
#guard_full_output_values warm_selected excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_selected
