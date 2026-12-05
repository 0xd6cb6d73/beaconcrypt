-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasSource
/-! The complete current raw compiler carries actual typed callback tags and demand sublogs through checked preparation, the real early KEM provider and the concrete full-input byte table. The corresponding Word client has no mathematical candidate argument. Its checked preparation is derived internally from the existing empty-roster source initialization. Native observations retain the complete reached native frame and evaluated callback metadata; only the analysis preparation flags and the final material-table cache are projected as in the existing recovery interface. All transcript AD hashing, mutable platform effects and optional failures remain in their actual source positions. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordCheckedFrontend (erase implementation native)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordCheckedClosure (drop plain)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock NativeBlock evaluate)
variable {n : Nat} {KemSK A : Type}
abbrev WordResult (source : RegistrationNativeMldsa.Source) (A Platform : Type) :=
  (A × RegistrationNativeLedger.State) × (RegistrationNativePlatformSecretWordOrdinary.State source Platform × List WordBlock)
abbrev NativeResult (source : RegistrationNativeMldsa.Source) (A Platform : Type) :=
  (A × RegistrationNativeLedger.State) × (RegistrationNativePlatformPublicFrontend.State source Platform × List NativeBlock)
open PqxdhServerAuthExperiment (Setup Checks)
variable {I Platform E : Type} {base : OracleSpec I}
variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
    (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))



variable (route : RawCtxServerRouting.SenderDecoder) (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) A)
    (before : RegistrationNativePlatformSecretWordOrdinary.State source Platform)
    (ordinary : RegistrationNativePublicInterpreter.State n KemSK) (kem : RegistrationNativeSecretWordKemProvider.State KemSK)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "target" => setup.joint.staticDh seed (setup.dh.publicKey scalar)
local notation "protected" => RegistrationNativeSecretWordProtection.inside target
local notation "formedInput" => RegistrationNativeSecretWordMessage.input setup.joint setup.dh seed scalar
local notation "early" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selectedOwner pairs publicKey challenge
local notation "initial" => RegistrationNativeSecretWordInterpreter.initial ordinary kem
local notation "compiled" => RegistrationNativeFullCompiler.compile setup.source.crypto canonical serverKeyId bounds mode work
noncomputable def wordTree : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) (WordResult source A Platform) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks (n := n)
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer) compiled).run (before, [])
noncomputable def wordRun : OracleComp Combined (WordResult source A Platform × RegistrationNativeSecretWordInterpreter.State n KemSK) :=
  (simulateQ (RegistrationNativeSecretWordInterpreter.handler setup canonical route sign formedInput protected early)
    (wordTree setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      serverKeyId bounds mode work before)).run initial
variable (candidate : PqxdhKemIndCca.MlKemSharedSecret)
noncomputable def nativeTree : OracleComp (RegistrationNativePublicFrontend.Spec n KemSK) (NativeResult source A Platform) :=
  (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.nativeRawBlocks (n := n)
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer) compiled).run (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate before, [])

omit primitive in
def observation (result : WordResult source A Platform × RegistrationNativeSecretWordInterpreter.State n KemSK) :
    NativeResult source A Platform × RegistrationNativeSecretWordNativePlain.NativeFrame n KemSK
      (PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase) :=
  Prod.map (Prod.map id (evaluate candidate))
    (RegistrationNativeSecretWordNativePlainProvider.embed candidate ∘ drop) result
noncomputable def nativeRun : OracleComp RegistrationNativeKeyCompiler.KeySpec
    (NativeResult source A Platform × RegistrationNativeSecretWordNativePlain.NativeFrame n KemSK
      (PqxdhLiveKemBirth.Pool KemSK × RegistrationNativeKemSwitchSource.Phase)) :=
  (simulateQ (RegistrationNativeSecretWordNativePlain.native setup canonical route sign seed scalar target
    (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selectedOwner pairs publicKey challenge candidate))
    (nativeTree setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer serverKeyId bounds mode work before candidate)).run
    (RegistrationNativeSecretWordNativePlainProvider.embed candidate (drop initial))

/-- The tagged current native source has the concrete checked closure of the same actual Word client, with preparation derived internally. -/
theorem plain_source (empty : before.1.server.sessions = []) :
    (simulateQ (plain setup canonical route sign formedInput protected early candidate)
      (simulateQ (erase ∘ₛ native setup.source protected candidate formedInput)
        (nativeTree setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer serverKeyId bounds mode work before candidate))).run (drop initial) =
      simulateQ (RegistrationNativeSecretWordServiceSource.realize setup.source candidate)
        (Prod.map (Prod.map id (evaluate candidate)) drop <$>
          wordRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge) := by
  have tagged := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.tagged_source (n := n)
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer candidate seed scalar compiled (before, [])
  have closed := congrArg (fun tree =>
    (simulateQ (plain setup canonical route sign formedInput protected early candidate) tree).run (drop initial)) tagged
  simp only [simulateQ_map, StateT.run_map] at closed
  rw [← RegistrationNativeSecretWordCheckedClosure.program] at closed
  have prepared := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap.source_checked
    setup checks wire source route sign formedInput protected early selectedOwner selectedAccept publicPrekey view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before empty ordinary kem
  rw [prepared] at closed
  simpa only [simulateQ_map, Functor.map_map, nativeTree, wordTree, wordRun, evaluate, List.map_nil,
    Prod.map_def, id_eq, StateT.run] using closed
/-- The actual early-provider native source preserves every tagged callback and complete reached native frame in the same real-suffix Word client. -/
theorem native_source (empty : before.1.server.sessions = []) :
    nativeRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate =
      simulateQ (RegistrationNativeSecretWordServiceSource.realize setup.source candidate)
        (observation source candidate <$>
          wordRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge) := by
  unfold nativeRun
  rw [← RegistrationNativeSecretWordNativePlainProvider.program_source, ← RegistrationNativeSecretWordNativePlain.program_source]
  rw [plain_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty]
  simp only [simulateQ_map, Functor.map_map, Prod.map_def, id_eq]
  rfl
omit primitive in
private theorem bytes_handler (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (chosen : PqxdhKemIndCca.MlKemSharedSecret) :
    PqxdhRegistrationJointKemSecondEntry.lazyImpl ∘ₛ RegistrationNativeSecretWordServiceSource.realize kdf chosen =
      RegistrationNativeSecretWordRecoveryBound.bytes kdf chosen := by
  funext query previous
  rcases query with (coin | key) | head
  all_goals simp only [QueryImpl.compose, RegistrationNativeSecretWordServiceSource.realize,
    simulateQ_spec_query, simulateQ_pure, RegistrationNativeSecretWordRecoveryBound.bytes,
    RegistrationNativeSecretWordSource.byteSource, PqxdhRegistrationJointKemSecondEntry.lazyImpl,
    QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
  all_goals rfl
/-- Closing the actual full-input key table retains the same tagged native observation in the concrete byte-view Word client. -/
theorem bytes_source (empty : before.1.server.sessions = []) :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (nativeRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate)).run' ∅ =
      observation source candidate <$>
        (simulateQ (RegistrationNativeSecretWordRecoveryBound.bytes setup.source candidate)
          (wordRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge)).run' ∅ := by
  rw [native_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty,
    ← QueryImpl.simulateQ_compose, bytes_handler]
  simp only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.WordResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.WordResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.NativeResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.NativeResult

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordTree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.nativeTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.nativeTree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.observation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.nativeRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.nativeRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.plain_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.plain_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.native_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.bytes_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.bytes_source
