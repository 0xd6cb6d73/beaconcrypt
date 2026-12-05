-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks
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
/-! The genuine known native callback-block source at literal cold startup is exactly the byte-view Word source with the real early-KEM provider. Actual tags and demand positions are retained through all source equations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownWordStartup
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

variable (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "earlyProvider" => RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selectedOwner pairs publicKey challenge candidate
local notation "wordBefore" => (RegistrationNativeG3NativeStartupFields.word started.frontend,previous)

omit primitive in
private theorem reference_values {X P : Type}
    (provider : RegistrationNativeSecretWordNativePlain.NativeProvider KemSK P)
    (work : OracleComp (RegistrationNativeOpenKey.Spec KemSK) X) (state : P)
    (table : RegistrationNativeOpenKeyKemGame.Table) :
    (simulateQ ((PqxdhRegistrationJointKemSecondEntry.lazyImpl.mapStateTBase
        (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins provider)).flattenStateT) work).run' (state, table) =
      (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        ((simulateQ (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins provider) work).run' state)).run' table := by
  have actual := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT PqxdhRegistrationJointKemSecondEntry.lazyImpl
    (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins provider) work state table
  have observed := congrArg (Functor.map (fun result => result.1.1)) actual
  simpa only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map] using observed.symm

/-- The actual known-side source with its real early KEM provider has the byte-view law of the same initialized Word callback blocks. Only original budget and actual cold-start fields are used. -/
theorem known_word_source {A : Type} (serverKeyId : Aeneas.Std.U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (mode : PqxdhDeploymentInterface.Mode) (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (bounded : RegistrationNativeInterface.Respects budget work)
    (emptySeeds : reached.seeds = PqxdhRecordLiftLazyTable.initial)
    (emptySessions : started.frontend.server.sessions = []) :
    LazyOracleDiscard.LawEq (do
      let cells ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
      Prod.fst <$> RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmNativeBound.knownRun
        setup checks wire route source seed scalar candidate earlyProvider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer budget cells started previous none reached
        (RegistrationNativeFullCompiler.compile setup.source.crypto bw serverKeyId bounds mode work))
      ((fun result => (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.observation source candidate result).1) <$>
        (simulateQ (RegistrationNativeSecretWordRecoveryBound.bytes setup.source candidate)
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordRun (n := budget.cap 4 + budget.cap 5)
            setup checks wire source actualSign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer route seed scalar serverKeyId bounds mode work wordBefore
            (RegistrationNativeG3NativeUniformAuditBound.ordinary reached) (RegistrationNativeSecretWordKemPool.empty,none)
            pairs publicKey challenge)).run' ∅) := by
  have emptyWord : (RegistrationNativeG3NativeStartupFields.word started.frontend).server.sessions = [] := by
    simp only [RegistrationNativeG3NativeStartupFields.word,emptySessions,List.map_nil]
  have lazySource := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownLazyStartup.known_source
    (setup := setup) (checks := checks) (wire := wire) (route := route) (source := source) (seed := seed) (scalar := scalar)
    (candidate := candidate) (provider := earlyProvider) (selectedOwner := selectedOwner) (selectedAccept := selectedAccept)
    (view := view) (failure := failure) (allocation := allocation) (reserveRegistration := reserveRegistration)
    (reservePeer := reservePeer) (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer)
    (budget := budget) (started := started) (previous := previous) (providerState := none) (reached := reached)
    serverKeyId bounds mode work bounded emptySeeds
  have bytesSource := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.fixed_source (n := budget.cap 4 + budget.cap 5)
    (setup := setup) (checks := checks) (wire := wire) (source := source) (sign := actualSign)
    (selectedOwner := selectedOwner) (selectedAccept := selectedAccept) (publicPrekey := setup.dh.publicKey scalar)
    (view := view) (failure := failure) (allocation := allocation) (reserveRegistration := reserveRegistration)
    (reservePeer := reservePeer) (reserveFrame := reserveFrame) (erased := erased) (helper := helper) (writer := writer)
    (route := route) (seed := seed) (scalar := scalar) (serverKeyId := serverKeyId) (bounds := bounds) (mode := mode) (work := work)
    (before := wordBefore) (ordinary := RegistrationNativeG3NativeUniformAuditBound.ordinary reached)
    (kem := (RegistrationNativeSecretWordKemPool.empty,none)) (pairs := pairs) (publicKey := publicKey) (challenge := challenge)
    (candidate := candidate) emptyWord
  rw [← bytesSource]
  have ordinarySource : RegistrationNativeG3MaterializedRetainedSource.ordinary
      (RegistrationNativeHiddenInterpreter.initial (KemSK := KemSK) (none : RegistrationNativeKemSwitchSource.Phase),∅) reached =
      RegistrationNativeG3NativeUniformAuditBound.ordinary reached := rfl
  have kemSource : RegistrationNativeSecretWordKemProvider.evalState (KemSK := KemSK) candidate
      (RegistrationNativeSecretWordKemPool.empty,none) = (PqxdhLiveKemBirth.empty,none) := rfl
  simpa only [RegistrationNativeOpenKeyKemEarlySource.reference, reference_values,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.openProgram,
    RegistrationNativeG3MaterializedRetainedLazy.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.nativeTree,
    RegistrationNativePlatformSecretWordOrdinary.evaluate, Prod.map_apply, id_eq,
    RegistrationNativeG3NativeStartupFields.word_eval, ordinarySource, kemSource] using lazySource
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownWordStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownWordStartup.known_word_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateKnownWordStartup.known_word_source
