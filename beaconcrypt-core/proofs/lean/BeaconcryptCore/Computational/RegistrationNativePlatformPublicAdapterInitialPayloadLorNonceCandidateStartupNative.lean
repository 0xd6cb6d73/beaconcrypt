-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateInitializedHidden
import BeaconcryptCore.Computational.RegistrationNativePlatformG3RecordAccounting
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
/-! The actual native Server-repeat test is an explicit World client. Its full returned event is preserved between the genuine interpreted constructor and the public startup by the existing source-derived accounting law. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative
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

/-- The literal native callback-block repeat test as a World client, before its World interpretation. Failed startup returns false. -/
noncomputable def nativeWork (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK) (candidate : Secret)
    (cells : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (initialized : Option (RegistrationNativePublicStartup.Started source)) :
    OracleComp (PqxdhRecordLiftInterface.WorldSpec (budget.cap 4 + budget.cap 5)) Bool := by
  classical
  exact match initialized with
  | none => pure false
  | some started => do
      let result ← ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
          (RegistrationNativeMldsa.owned source started.credential) seed scalar candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selected.val profile.pairs profile.publicKey profile.challenge candidate))
          ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks
            setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source started.credential)
            selected.val selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
            (RegistrationNativeFullCompiler.compile setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
              serverKeyId bounds mode (adversary ⟨setup.joint.publicKeys seed,started.credential.publicKey,serverKeyId⟩))).run ((started.frontend,previous),[]))).run
                (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) none budget cells))
      pure (decide (DemandRepeated (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
        (RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))) candidate
        (serverLog result.1.2.2)))


/-- The literal native repeated-Server callback test has the same law after the genuine interpreted constructor and the actual public startup. Only independent accounting coordinates are normalized internally. -/
theorem startup_source (budget : PqxdhDeploymentInterface.Budget) (selected : Fin (budget.create + 1))
    (previous : Platform) (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK) (candidate : Secret)
    (cells : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
    (do let initialized ← RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked
          (n := budget.cap 4 + budget.cap 5) setup wire route source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed)
        RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
          (nativeWork setup checks wire source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
            erased helper writer bounds mode adversary budget selected previous seed scalar profile candidate cells
            (initialized.1.map RegistrationNativeHiddenStartup.Started.native)) initialized.2) =
    (do let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
          (setup.joint.publicKeys seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
        RegistrationNativeG3GuardedCoupling.hidden setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
          (nativeWork setup checks wire source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
            erased helper writer bounds mode adversary budget selected previous seed scalar profile candidate cells initialized.1) initialized.2) := by
  have compared := congrArg (Functor.map Prod.fst)
    (RegistrationNativePlatformG3RecordAccounting.startup_source setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) route
      source ensureInit identityIndex serverKeyId (setup.joint.publicKeys seed)
      (nativeWork setup checks wire source serverKeyId selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds mode adversary budget selected previous seed scalar profile candidate cells)
      PqxdhRecordLiftWorld.initial)
  have codecSource : RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) =
      CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire) := rfl
  simpa only [map_bind,Functor.map_map,codecSource,RegistrationNativeG3GuardedCoupling.hidden,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked] using compared

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.nativeWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.startup_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupNative.startup_source
