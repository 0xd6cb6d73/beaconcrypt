-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmStartMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
/-! The literal warm Server-demand repetition test is exactly the hidden native callback-block repetition test. All source/state/table/log projections are derived internally and every native refusal is retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther (tracked native tracked_unfold tracked_program)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK : Type} {base : OracleSpec ι}
variable {ProviderState Platform E : Type} [primitive : AdapterSealPrimitive.Operations]

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


variable (placeholder : ratchet.RatchetMaterial) (budget : PqxdhDeploymentInterface.Budget)
variable (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (slot : PqxdhRecordLiftInterface.Slot (budget.cap 4 + budget.cap 5))
    (started : RegistrationNativePublicStartup.Started source) (previous : Platform) (providerState : ProviderState)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
local notation "actualSign" => RegistrationNativeMldsa.owned source started.credential
local notation "actualKey" => Prod.fst (materials slot)
local notation "knownKeys" => RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.knownOf (fun cell => Prod.fst (materials cell))
local notation "nonces" => fun cell => Prod.snd (materials cell)
local notation "bw" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "inputOf" => RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
local notation "insideOf" => RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (frontBefore closeBefore initialComponent trackedStart)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences (DemandRepeated)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)

/-- The repeated warm Server demands are exactly the actual native hidden-side Server demands at the same full startup World. -/
theorem repeat_source {A : Type}
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A) :
    Pr{let result ← ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks.masked
      setup (RegistrationNativeWire.ledgerCodec wire) route bw actualSign seed scalar candidate provider actualKey checks source
      selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      slot.val knownKeys placeholder)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run
        ((frontBefore started previous,RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal.embed materials
          (closeBefore providerState reached,initialComponent reached)),[]))}[
      DemandRepeated inputOf insideOf candidate (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.serverDemands result.2.2)] =
    Pr{let result ← (RegistrationNativeG3GuardedCoupling.hidden setup
      (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route
      ((simulateQ (RegistrationNativeSelectiveHiddenInterpreter.handler setup bw actualSign seed scalar candidate provider)
        ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks setup checks bw source actualSign
          selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
          (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)).run ((started.frontend,previous),[]))).run
            (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) providerState budget materials)) reached)}[
      DemandRepeated inputOf insideOf candidate (serverLog result.1.2.2)] := by
  have warmLog := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.program_source (n := budget.cap 4 + budget.cap 5)
    setup (RegistrationNativeWire.ledgerCodec wire) route bw actualSign seed scalar candidate provider actualKey checks source
    selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    slot.val knownKeys placeholder converted length nonces (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)
    (frontBefore started previous) (closeBefore providerState reached,initialComponent reached) []
  have joined := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.program_source
    setup checks wire route source started.credential seed scalar candidate provider actualKey selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)
    false (trackedStart budget providerState started previous materials reached,[])
  simp only [← RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient.table_self materials slot] at warmLog
  have sameSource := warmLog.trans joined.symm
  have sameMass := congrArg (fun program : ProbComp (A ×
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State (budget.cap 4 + budget.cap 5) KemSK ProviderState Platform source ×
        List RegistrationNativeRelatedFamily.Message)) =>
    Pr{let result ← program}[DemandRepeated inputOf insideOf candidate result.2.2]) sameSource
  simp only [prEvent_map, Prod.map_def, id_eq,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource.logProject,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog.logProject] at sameMass
  have nativeSource := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource.program_source
    setup checks wire route source started.credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)
    (trackedStart budget providerState started previous materials reached,[])
  have nativeMass := congrArg (fun program : ProbComp (A ×
      (TState (budget.cap 4 + budget.cap 5) KemSK ProviderState Platform source ×
        List RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.NativeBlock)) =>
    Pr{let result ← program}[DemandRepeated inputOf insideOf candidate (serverLog result.2.2)]) nativeSource
  simp only [prEvent_map,trackedStart] at nativeMass
  simpa only [RegistrationNativeG3GuardedCoupling.hidden,prEvent_map,trackedStart] using sameMass.trans nativeMass
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource.repeat_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmHiddenSource.repeat_source
