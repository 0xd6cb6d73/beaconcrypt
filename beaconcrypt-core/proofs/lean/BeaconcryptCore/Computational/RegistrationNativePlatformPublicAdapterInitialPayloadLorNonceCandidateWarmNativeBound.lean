-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmTrackedMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmStartMass
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateJoinServerLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmServerLogSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBuildSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePlatformBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin
/-! The real post-startup nonce failure is bounded by the actual known-side repeated Server-demand event plus the original guarded audit. Every source and state correspondence is derived from checked current callbacks. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound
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

local notation "nativeCodec" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)
local notation "nativeBackend" => RegistrationNativeSelectiveHiddenInterpreter.handler setup bw actualSign seed scalar candidate provider
local notation "nativeBlocks" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks
  setup checks bw source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "controller" => RegistrationNativePlatformPublicFrontend.handler
  setup checks bw source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "frame" => RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) providerState budget materials

/-- The genuine known-side guarded source of the current native callback blocks at the same actual startup state. -/
noncomputable def knownRun {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) :=
  RegistrationNativeG3GuardedCoupling.knownGame setup nativeCodec route
    ((simulateQ nativeBackend ((simulateQ nativeBlocks work).run ((started.frontend,previous),[]))).run frame) reached

/-- The original uninstrumented guarded-World audit, with the same actual startup, native work, material cache and sampled seed overlay. -/
noncomputable def auditRun {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) : ProbComp Bool := do
  let seeds ← $ᵗ RegistrationNativeG3AuditedWorld.Seeds (budget.cap 4 + budget.cap 5)
  let result ← RegistrationNativeG3GuardedCoupling.audit setup nativeCodec route
    (RegistrationNativeG3GuardedCoupling.overlay reached seeds)
    ((simulateQ nativeBackend
      (simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed ((simulateQ controller work).run (started.frontend,previous)))).run frame) reached
  pure result.2.2

/-- Actual post-startup nonce bad mass pays only known-side repeated actual Server demands plus the original audit. Source state, table and event correspondences are derived internally. -/
theorem bad_le_known_audit {A : Type}
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed A) :
    Pr{let result ← (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNonceErasure.originalRun (n := budget.cap 4 + budget.cap 5)
      setup (RegistrationNativeWire.ledgerCodec wire) route bw actualSign seed scalar candidate provider actualKey checks source selectedOwner selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer slot.val knownKeys placeholder nonces work
      (frontBefore started previous) (closeBefore providerState reached) {} (initialComponent reached,false))}[result.2.2 = true] ≤
    Pr{let result ← (knownRun setup checks wire route source seed scalar candidate provider selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer budget materials started previous providerState reached
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work))}[
      DemandRepeated inputOf insideOf candidate (serverLog result.1.2.2)] +
    Pr{let flag ← (auditRun setup checks wire route source seed scalar candidate provider selectedOwner selectedAccept view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer budget materials started previous providerState reached
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work))}[flag = true] := by
  have warmMass := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmTrackedMass.bad_le_tracked
    setup checks wire route source seed scalar candidate provider selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer placeholder budget materials slot started previous providerState reached converted length work
  have nativeSource := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateTrackedNativeSource.program_source
    setup checks wire route source started.credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work)
    (trackedStart budget providerState started previous materials reached,[])
  have paid := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCoupling.event_bound
    setup checks bw source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer nativeCodec route seed scalar candidate provider
    (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.forget work) ((started.frontend,previous),[]) frame reached
    (fun result => DemandRepeated inputOf insideOf candidate (serverLog result.2.2))
  have sameMass := congrArg (fun program : ProbComp (A ×
      (TState (budget.cap 4 + budget.cap 5) KemSK ProviderState Platform source ×
        List RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks.NativeBlock)) =>
    Pr{let result ← program}[DemandRepeated inputOf insideOf candidate (serverLog result.2.2)]) nativeSource
  simp only [RegistrationNativeG3GuardedCoupling.hidden, prEvent_map, trackedStart] at paid sameMass
  exact warmMass.trans (sameMass.trans_le paid)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.auditRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.auditRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.bad_le_known_audit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.bad_le_known_audit
