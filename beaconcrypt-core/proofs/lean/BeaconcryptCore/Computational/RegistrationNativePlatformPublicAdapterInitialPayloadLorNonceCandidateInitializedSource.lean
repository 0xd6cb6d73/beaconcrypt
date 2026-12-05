-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaqueGame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedAudit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitialized
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownRepeatStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordInitializedAlias
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaque
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicRecordOpaqueInitialized
import BeaconcryptCore.Computational.RegistrationNativeG3NativeRepeatUniformBound
import BeaconcryptCore.Computational.RegistrationNativeG3NativeStartupFields
import BeaconcryptCore.Computational.RegistrationNativeG3NativeUniformAuditBound
/-! The actual initialized Server-repeat event retains its law when independent profile/candidate/material draws precede public startup. The unused original prior table is removed only by the exact lossless sampler law, including failed startup. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordServiceCaps (Kind Counted)
open RegistrationNativeSuffixKeyPrf (Secret)
open RegistrationNativePlatformPublicRecordOpaqueInitialized (Context prior)
variable {I KemSK Platform E Value : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) (selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativeInterface.ModeSpec mode) Value)

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)


/-- Actual native hidden Server repetition with independent private draws before the genuine public startup. -/
noncomputable def game (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) : ProbComp Bool := do
  let seed ← PqxdhJointIdentity.sampleSeed
  let scalar ← PqxdhJointGapDh.sampleScalar
  let profile ← RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected
  let candidate ← $ᵗ Secret
  let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
  let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
    (setup.joint.publicKeys seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
  RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork
      setup checks wire source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
      adversary budget selected previous seed scalar profile candidate materials initialized.1) initialized.2


private theorem after_source (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (context : Context source (budget.cap 4 + budget.cap 5))
    (profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK) (candidate : Secret) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hiddenAfter
      setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous context profile candidate =ᵈ
    (do
      let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork
          setup checks wire source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
          adversary budget selected previous context.1 context.2.1 profile candidate materials context.2.2.2.1) context.2.2.2.2) := by
  cases startup : context.2.2.2.1 with
  | some started =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hiddenAfter,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork,startup,
        RegistrationNativeG3GuardedCoupling.hidden,bind_pure_comp,simulateQ_map,StateT.run_map,Functor.map_map]
      exact .rfl
  | none =>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hiddenAfter,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork,startup,
        RegistrationNativeG3GuardedCoupling.hidden,simulateQ_pure,StateT.run_pure,map_pure] using
        (OracleComp.EvalDistEq.bind_const ($ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
          (pure false : ProbComp Bool)).symm

/-- The original initialized native Server-repeat event has exactly the source law with its independent draws before startup; optional failure and the unused original prior table are handled internally. -/
theorem hidden_source (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1)) (previous : Platform) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden
      setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous =ᵈ
    game setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget selected previous := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden,
    RegistrationNativePlatformPublicRecordOpaqueInitialized.prior,game,bind_assoc,pure_bind]
  refine _root_.EvalDistEq.bind_right _ fun seed => _root_.EvalDistEq.bind_right _ fun scalar => ?_
  refine (_root_.EvalDistEq.bind_right _ fun unused => ?_).trans
    (OracleComp.EvalDistEq.bind_const ($ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) _)
  let start := (RegistrationNativePublicStartupFrame.startup (n := budget.cap 4 + budget.cap 5) setup source ensureInit identityIndex serverKeyId
    (setup.joint.publicKeys seed)).run PqxdhRecordLiftWorld.initial
  let nextWork := fun (initialized : Option (RegistrationNativePublicStartup.Started source) × PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
      (sample : RegistrationNativeSecretWordAliasOuter.Profile KemSK × Secret × RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) =>
    RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork
        setup checks wire source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode
        adversary budget selected previous seed scalar sample.1 sample.2.1 sample.2.2 initialized.1) initialized.2
  have normalized := _root_.EvalDistEq.bind_right start fun initialized =>
    _root_.EvalDistEq.bind_right (RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create selected) fun profile =>
    _root_.EvalDistEq.bind_right ($ᵗ Secret) fun candidate =>
      after_source setup checks wire route source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget selected previous (seed,scalar,unused,initialized) profile candidate
  have reordered := OracleComp.EvalDistEq.bind_bind_swap start
    (RegistrationNativePlatformG3UniformOpaqueGame.draws setup budget selected) nextWork
  simp only [RegistrationNativePlatformG3UniformOpaqueGame.draws,bind_assoc,pure_bind,nextWork] at reordered
  simpa only [start] using normalized.trans reordered


/-- Twice the same original recovery loss bounds the source-normalized initialized native Server-repeat event under the original native adversary budget. -/
theorem game_bound (budget : PqxdhDeploymentInterface.Budget)
    (bounded : ∀ publication, RegistrationNativeInterface.Respects budget (adversary publication))
    (selected : Fin (budget.create + 1)) (previous : Platform) :
    Pr{let flag ← (game setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous)}[flag = true] ≤
      2 * RegistrationNativePlatformG3UniformOpaque.recoveryLoss setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous := by
  simpa only [← (hidden_source setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer bounds mode adversary budget selected previous).prEvent_eq (fun flag => flag = true)] using
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden.hidden_bound
      setup checks wire route source ensureInit identityIndex serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer bounds mode adversary budget bounded selected previous

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.hidden_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.hidden_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedSource.game_bound
