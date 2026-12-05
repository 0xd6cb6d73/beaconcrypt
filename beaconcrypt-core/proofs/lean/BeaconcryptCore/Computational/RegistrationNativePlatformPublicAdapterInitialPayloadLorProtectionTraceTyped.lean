-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative
/-! The actual corrected warm Word frontend is the named stateful source controller used by accepted-token provenance. Query-level closing preserves the whole frontend/platform/private poststate, and full-support sampling changes only reachability interpretation, never a security-game probability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (Message)
open RegistrationNativeSecretWord (Key)
open RegistrationNativeSecretWordService (Combined)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative (fullOuter closed full_support)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit (State)
variable {n : Nat} {I KemSK Platform E : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (source : RegistrationNativeMldsa.Source)
    (route : RawCtxServerRouting.SenderDecoder) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (input : Message → Option Key) (inside : RegistrationNativeSuffixKeyPrf.Prefix → Bool)
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))


local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "provider" => RegistrationNativeSecretWordKemEarly.early setup.baseImpl setup.kem selected pairs publicKey challenge
local notation "native" => RegistrationNativeSecretWordInterpreter.handler (n := n) setup canonical route sign input inside provider
local notation "controller" => RegistrationNativePlatformSecretWordFrontend.handler (n := n) setup checks canonical source sign
  selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
local notation "actual" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateCredit.typed (n := n) setup checks wire source route sign input inside
  selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- The named actual source controller for pre-publication accepted-token provenance. -/
noncomputable def sourceTyped : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (State n KemSK Platform source) ProbComp) :=
  RegistrationNativePlatformLorStatefulSupport.typed (closed setup canonical route sign input inside provider) controller

/-- Closing each literal corrected frontend callback preserves every source output and original state field. -/
theorem query_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State n KemSK Platform source) :
    simulateQ fullOuter ((actual query).run before) =
      (sourceTyped setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before := by
  unfold sourceTyped
  rw [RegistrationNativePlatformLorStatefulSupport.typed_run]
  change simulateQ fullOuter ((fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ native ((controller query).run before.1)).run before.2) =
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (fullOuter.mapStateTBase native) ((controller query).run before.1)).run before.2
  rw [simulateQ_map, QueryImpl.simulateQ_mapStateTBase_run]

/-- Closing the complete actual adaptive typed frontend follows from its proved query-level equality. -/
theorem program_source {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source) :
    simulateQ fullOuter ((simulateQ actual work).run before) =
      (simulateQ (sourceTyped setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  have same : fullOuter.mapStateTBase actual =
      sourceTyped (n := n) setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer := by
    funext query state
    exact query_source setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query state
  rw [same]

/-- The named stateful source keeps exactly every actual warm Word frontend outcome and private state. -/
theorem program_support {A : Type} (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (before : State n KemSK Platform source) :
    support ((simulateQ (sourceTyped setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer) work).run before) =
      support ((simulateQ actual work).run before) := by
  rw [← program_source setup checks wire source route sign input inside selected pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer work before, full_support]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.sourceTyped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.sourceTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.program_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.program_support
