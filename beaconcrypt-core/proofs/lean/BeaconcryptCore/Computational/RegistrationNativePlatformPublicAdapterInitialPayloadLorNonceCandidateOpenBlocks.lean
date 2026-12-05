-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource
import BeaconcryptCore.Computational.RegistrationNativePlatformG3CheckedActual
import BeaconcryptCore.Computational.RegistrationNativeG3NativeCheckedUniformSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasSource
/-! Actual tagged native callback source closes through the existing open-retained early-KEM dictionary. Preparation cleanliness is derived by literal metadata erasure to the already proved actual current source, with every failure retained. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWordCheckedFrontend (erase implementation native)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativeSecretWordCheckedClosure (drop plain)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateAuditBlocks (WordBlock NativeBlock evaluate)
variable {n : Nat} {KemSK A : Type}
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
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource (nativeTree nativeRun NativeResult)
variable (candidate : PqxdhKemIndCca.MlKemSharedSecret)
local notation "nativeAST" => nativeTree (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before candidate
local notation "nativeEarly" => RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem selectedOwner pairs publicKey challenge candidate
local notation "nativeImpl" => RegistrationNativeSecretWordNativePlain.native setup canonical route sign seed scalar target nativeEarly
local notation "nativeInitial" => RegistrationNativeSecretWordNativePlainProvider.embed candidate (drop initial)

/-- The candidate-independent native logger erases to the original literal native frontend query tree. -/
theorem tree_erases :
    Prod.map id Prod.fst <$> nativeAST =
      simulateQ RegistrationNativePlatformPublicCoinEmbedding.embed
        (RegistrationNativePlatformPublicFrontend.run (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work
          (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate before)) := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateNativeBlocks.program_erases
    setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    compiled (RegistrationNativePlatformSecretWordOrdinary.evaluate candidate before, [])

noncomputable def traceRun :=
  (simulateQ nativeImpl (RegistrationNativeG2Trace.program nativeAST)).run nativeInitial

/-- The global native chronology and complete private frame survive exact callback metadata erasure. -/
theorem trace_source :
    Prod.map (Prod.map (Prod.map id Prod.fst) id) id <$>
      traceRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate =
      RegistrationNativePlatformG3CheckedActual.nativeRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer route candidate seed scalar serverKeyId bounds mode work before ordinary kem target selectedOwner pairs publicKey challenge := by
  have equality := congrArg (fun ast => (simulateQ nativeImpl (RegistrationNativeG2Trace.program ast)).run nativeInitial)
    (tree_erases (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      serverKeyId bounds mode work before candidate)
  simpa only [RegistrationNativeG2Trace.program, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq,
    traceRun, RegistrationNativePlatformG3CheckedActual.nativeRun] using equality

/-- Every reached real tagged native path retains its actual preparation cleanliness; metadata cannot create a new unprepared demand. -/
theorem no_bad (empty : before.1.server.sessions = []) (result)
    (supported : result ∈ support (traceRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate)) :
    (RegistrationNativeSecretWordNativeReadinessTrace.readNative setup seed scalar result.1.2.events).bad = false := by
  have projected := Set.mem_image_of_mem (Prod.map (Prod.map (Prod.map id Prod.fst) id) id) supported
  rw [← support_map, trace_source] at projected
  exact RegistrationNativePlatformG3CheckedActual.no_bad setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route candidate seed scalar serverKeyId bounds mode work before ordinary kem target selectedOwner pairs publicKey challenge empty _ projected

noncomputable def client :=
  RegistrationNativePlatformG3OpenClosure.client setup canonical route sign seed scalar target nativeEarly nativeAST ordinary
    (RegistrationNativeSecretWordKemProvider.evalState candidate kem)

/-- The actual tagged frontend closes through the real open-retained dictionary without an externally supplied cleanliness law. -/
theorem client_source (empty : before.1.server.sessions = []) :
    client (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate =
    Prod.fst <$> traceRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate := by
  apply RegistrationNativePlatformG3OpenClosure.client_source
  intro result supported
  have clean := no_bad setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty result supported
  have same := congrArg Prod.snd (RegistrationNativeG3NativeCheckedTrace.read_native setup seed scalar result.1.2.events)
  exact same.symm.trans clean

/-- Erasing only the additional global observer preserves all local callback metadata and the complete native frame. -/
theorem observer_erases :
    Prod.map Prod.fst id <$>
      traceRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate =
      nativeRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate := by
  have equality := congrArg (fun ast => (simulateQ nativeImpl ast).run nativeInitial)
    (RegistrationNativeG2Trace.program_erase nativeAST RegistrationNativeG2Trace.initial)
  simpa only [traceRun, nativeRun, RegistrationNativeG2Trace.program, simulateQ_map, StateT.run_map,
    Prod.map_def, id_eq] using equality

/-- The actual open-retained key client preserves each typed demand block after discarding only its separate global observer. -/
theorem retained_source (empty : before.1.server.sessions = []) :
    Prod.fst <$>
      client (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate =
    Prod.fst <$>
      nativeRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate := by
  rw [client_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty]
  have equality := congrArg (Functor.map Prod.fst)
    (observer_erases setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate)
  simpa only [Functor.map_map, Prod.map_def, id_eq] using equality

/-- Erasing the separate global observer also erases it in the literal open key client, while retaining callback metadata. -/
theorem open_source :
    Prod.fst <$>
      client (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate =
    (simulateQ (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins nativeEarly)
      (RegistrationNativeOpenKey.client setup.source (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
        (RegistrationNativeKeyFamilyPreparation.inside target)
        (RegistrationNativeOpenRetained.client setup canonical route sign nativeAST ordinary))).run'
      (RegistrationNativeSecretWordKemProvider.evalState candidate kem) := by
  have equality := congrArg (fun ast =>
    (simulateQ (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins nativeEarly)
      (RegistrationNativeOpenKey.client setup.source (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
        (RegistrationNativeKeyFamilyPreparation.inside target)
        (RegistrationNativeOpenRetained.client setup canonical route sign ast ordinary))).run'
          (RegistrationNativeSecretWordKemProvider.evalState candidate kem))
    (RegistrationNativeG2Trace.program_erase nativeAST RegistrationNativeG2Trace.initial)
  simpa only [client, RegistrationNativePlatformG3OpenClosure.client, RegistrationNativeG2Trace.program,
    RegistrationNativeOpenKey.client, RegistrationNativeOpenKey.phaseClient, RegistrationNativeOpenRetained.client, simulateQ_map, StateT.run'_eq,
    StateT.run_map, Functor.map_map] using equality

/-- Actual cold initialization makes the native callback tree independent of the mathematical challenge candidate. -/
theorem cold_tree (empty : before.1.server.sessions = []) :
    nativeAST = nativeTree (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before RegistrationNativeSecretWordMessage.zero := by
  have same : RegistrationNativePlatformSecretWordOrdinary.evaluate candidate before =
      RegistrationNativePlatformSecretWordOrdinary.evaluate RegistrationNativeSecretWordMessage.zero before :=
    congrArg (fun front => (front, before.2)) (RegistrationNativeG3NativeCheckedUniformSource.cold_eval before.1 empty candidate)
  unfold nativeTree
  rw [same]

noncomputable def openProgram : OracleComp (RegistrationNativeOpenKey.Spec KemSK) (NativeResult source A Platform) :=
  RegistrationNativeOpenKey.client setup.source (RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar)
    (RegistrationNativeKeyFamilyPreparation.inside target)
    (RegistrationNativeOpenRetained.client setup canonical route sign
      (nativeTree (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds mode work before RegistrationNativeSecretWordMessage.zero) ordinary)

/-- Closing the candidate-free tagged open key program is its exact actual native execution, with all callback metadata retained. -/
theorem key_source (empty : before.1.server.sessions = []) :
    (simulateQ (RegistrationNativeOpenCompile.close RegistrationNativeKeyCompiler.coins nativeEarly)
      (openProgram (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary)).run'
      (RegistrationNativeSecretWordKemProvider.evalState candidate kem) =
    Prod.fst <$> nativeRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate := by
  have original := retained_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty
  rw [open_source, cold_tree setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    serverKeyId bounds mode work before candidate empty] at original
  simpa only [openProgram] using original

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

/-- The real early-KEM open key source has the same actual typed demand metadata as the concrete byte-view Word client. -/
theorem fixed_source (empty : before.1.server.sessions = []) :
    (simulateQ (RegistrationNativeOpenKeyKemEarlySource.reference setup.baseImpl setup.kem selectedOwner pairs publicKey challenge candidate)
      (openProgram (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        route seed scalar serverKeyId bounds mode work before ordinary)).run'
      (RegistrationNativeSecretWordKemProvider.evalState candidate kem, ∅) =
    (fun result => (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.observation source candidate result).1) <$>
      (simulateQ (RegistrationNativeSecretWordRecoveryBound.bytes setup.source candidate)
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.wordRun setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge)).run' ∅ := by
  rw [RegistrationNativeOpenKeyKemEarlySource.reference, reference_values,
    key_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty]
  have observed := congrArg (Functor.map Prod.fst)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource.bytes_source setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge candidate empty)
  simpa only [simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.tree_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.tree_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.traceRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.traceRun

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.trace_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.trace_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.no_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.no_bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.client_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.client_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.observer_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.observer_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.retained_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.retained_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.open_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.open_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.cold_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.cold_tree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.openProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.openProgram

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.key_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.key_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.fixed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateOpenBlocks.fixed_source
