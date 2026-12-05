-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps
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
/-! Genuine startup with an empty seed cache and the original full adversary budget yield the retained lazy byte-table law of the actual known-side callback-block compiler. No caller material-demand or source-law premise is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup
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

/-- The actual known-side complete compiler, averaged over its genuine material table, has the original retained lazy byte-table law. The demand cap is derived from all original adversary budget coordinates; empty seed cache is supplied by actual startup. -/
theorem known_source {A : Type} (serverKeyId : Aeneas.Std.U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (bounded : RegistrationNativeInterface.Respects budget work)
    (empty : reached.seeds = PqxdhRecordLiftLazyTable.initial) :
    LazyOracleDiscard.LawEq (do
      let cells ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      Prod.fst <$> RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun
        setup checks wire route source seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer budget cells started previous providerState reached
        (RegistrationNativeFullCompiler.compile setup.source.crypto bw serverKeyId bounds mode work))
      ((simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((simulateQ (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins provider)
          (RegistrationNativeG3MaterializedRetainedLazy.client setup bw route actualSign seed scalar
            ((simulateQ nativeBlocks
              (RegistrationNativeFullCompiler.compile setup.source.crypto bw serverKeyId bounds mode work)).run ((started.frontend,previous),[]))
            (RegistrationNativeHiddenInterpreter.initial providerState) reached)).run' (PqxdhLiveKemBirth.empty,providerState))).run' ∅) := by
  have bill := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockCaps.run_bound (n := budget.cap 4 + budget.cap 5)
    setup checks wire source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work budget bounded ((started.frontend,previous),[])
  have compared := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockKnownLazy.sampled_source
    (setup := setup) (route := route) (wire := bw) (sign := actualSign) (seed := seed) (scalar := scalar)
    (candidate := candidate) (provider := provider) (checks := checks) (source := source)
    (selectedOwner := selectedOwner) (selectedAccept := selectedAccept) (publicPrekey := setup.dh.publicKey scalar)
    (view := view) (failure := failure) (allocation := allocation) (reserveRegistration := reserveRegistration)
    (reservePeer := reservePeer) (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer)
    (work := RegistrationNativeFullCompiler.compile setup.source.crypto bw serverKeyId bounds mode work)
    (front := ((started.frontend,previous),[])) (bounded := bill)
    (frame := RegistrationNativeHiddenInterpreter.initial providerState) (world := reached)
  have overlay (seeds : RegistrationNativeG3AuditedWorld.Seeds (budget.cap 4 + budget.cap 5)) :
      RegistrationNativeG3GuardedCoupling.overlay reached seeds = seeds := by
    funext cell
    simp [RegistrationNativeG3GuardedCoupling.overlay, empty, PqxdhRecordLiftLazyTable.initial, OracleComp.completeTable]
  have frameSource (cells : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) :
      (RegistrationNativeG3LocalMaterialCompletion.put
        (RegistrationNativeG3AuditTraceRun.cold (RegistrationNativeHiddenInterpreter.initial providerState,∅) ∅,reached)
        (RegistrationNativeG3LocalMaterialCompletedSource.cache cells)).1 =
      RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK) providerState budget cells := rfl
  have codecSource : RegistrationNativeWire.ledgerCodec bw = nativeCodec := rfl
  have providerSource :
      ((RegistrationNativeHiddenInterpreter.initial (n := budget.cap 4 + budget.cap 5) (KemSK := KemSK) providerState).pool,
        (RegistrationNativeHiddenInterpreter.initial (n := budget.cap 4 + budget.cap 5) (KemSK := KemSK) providerState).provider) =
      (PqxdhLiveKemBirth.empty,providerState) := rfl
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun,
    RegistrationNativeG3GuardedCoupling.knownGame, map_bind, overlay, frameSource, codecSource, providerSource] using compared
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup.known_source
