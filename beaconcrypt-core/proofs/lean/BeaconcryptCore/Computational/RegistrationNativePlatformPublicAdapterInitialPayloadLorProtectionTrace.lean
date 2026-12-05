-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation
/-! Every reached material demand of the frozen selected challenge Build in the actual native warm hidden source has the protected static-DH head and genuine selected KEM word, before any service or publication success. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace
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
/-- A material request actually reached by the selected challenge Build is protected even if its reply or a later source operation fails. -/
theorem challenge_selected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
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
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks source budget t p view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit work materials previous started reached))
    (designation : PublicTarget) (stored : result.1.2.selected = some designation)
    (eligible : PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (unchanged : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation)
    (picked : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t)
    (snapshot : Step NativeFullState) (inHistory : snapshot ∈ result.2.2)
    (application : Option Pqxdh.Bytes)
    (queried : snapshot.query = .inl (.inr (.build designation.session application)))
    (output : ((RustM (Option (U64 × Pqxdh.Bytes)) × RegistrationNativePlatformPublicFrontend.State source Platform) ×
      List RegistrationNativeRelatedFamily.Message) ×
      (RegistrationNativeSelectiveHiddenInterpreter.State (budget.cap 4 + budget.cap 5) KemSK RegistrationNativeKemSwitchSource.Phase ×
        PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)))
    (observed : output ∈ support
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.observed
        setup canonical route (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
        t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge view failure allocation erased helper
        (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer source designation.session
        (RegistrationNativeRawAdapter.application application) snapshot.before.2))
    (message : RegistrationNativeRelatedFamily.Message) (demanded : message ∈ output.1.2) :
    RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate message := by
  have nativeSafe := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_selected
    setup checks source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
    drawn ensureInit identityIndex serverKid bounds bit work bounded materials previous started reached startup
    result supported designation stored eligible unchanged picked snapshot inHistory application queried
    (snapshot.before.2.1.1.environment.receipts, snapshot.before.2.1.2)
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.body_source,
    support_map] at observed
  obtain ⟨bodyOutput, bodySupported, returned⟩ := observed
  cases returned
  refine RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs.selected
    (RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate) _ ?_ _
    snapshot.before.2.2 bodyOutput bodySupported message demanded
  apply nativeSafe.mono
  intro query selectedQuery
  cases query <;> exact selectedQuery
#guard_full_output_values challenge_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_selected, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.body_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenDemandLogs.selected]
#guard_full_output_values challenge_selected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBackend.contract, RegistrationNativePlatformLorSourceAcceptFrontend.typed_retained, RegistrationNativePlatformSecretWordBuild.body_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenSnapshotSource.program_source, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold_conditions]
#guard_full_output_values challenge_selected excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values challenge_selected excludes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.closed, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceCall.typed, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.sourceTyped]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace.challenge_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace.challenge_selected
