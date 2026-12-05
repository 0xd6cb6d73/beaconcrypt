-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidatePreparedMap
import BeaconcryptCore.Computational.RegistrationNativePlatformSecretWordAliasSource
/-! Repeated selected full-input demands at distinct actual Server positions yield a literal recovery receipt. The actual moved-token credit supplies the atom bound internally, including failures after token take. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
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
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateByteSource (wordTree wordRun WordResult)
local notation "interpreted" => RegistrationNativeSecretWordInterpreter.handler setup canonical route sign formedInput protected early
local notation "tree" => wordTree (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  serverKeyId bounds mode work before
local notation "actual" => wordRun (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge

open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure (serverLog)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateBlockTrace (blockLog)
omit primitive in
private theorem server_mem (blocks : List WordBlock) (message : Message) (member : message ∈ serverLog blocks) :
    message ∈ blockLog blocks := by
  obtain ⟨entries, selected, hit⟩ := List.mem_flatten.mp member
  obtain ⟨block, inBlocks, equal⟩ := List.mem_map.mp selected
  cases equal
  have own : message ∈ block.2 := by
    split at hit
    · exact hit
    · cases hit
  exact List.mem_flatten.mpr ⟨block.2, List.mem_map.mpr ⟨block, inBlocks, rfl⟩, own⟩

local notation "raw" => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawBlocks.rawBlocks (n := n)
  setup checks canonical source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer

/-- The complete actual metadata-bearing Word client has at most one opaque Server atom demand, including every failed callback. -/
theorem atom_bound (empty : before.1.server.sessions = []) (parsed : before.1.parsedAccepts = 0)
    (result : WordResult source A Platform × RegistrationNativeSecretWordInterpreter.State n KemSK)
    (supported : result ∈ support actual) :
    RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra.atomCount (serverLog result.1.2.2) ≤ 1 := by
  have same := simulateQ_mapStateTBase_run_eq_map_flattenStateT interpreted raw compiled (before, []) initial
  change actual = _ at same
  rw [same, support_map] at supported
  obtain ⟨reached, passed, equal⟩ := supported
  cases equal
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRawClosure.initialized
    setup checks wire source route sign formedInput protected selectedOwner pairs publicKey challenge selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer compiled (before, initial) empty parsed reached passed

omit primitive in
/-- Two distinct real Server-demand positions have the same selected complete input. -/
def Repeated (candidate : RegistrationNativeSuffixKeyPrf.Secret) (result : WordResult source A Platform) : Prop :=
  ∃ earlier middle later first second bytes,
    serverLog result.2.2 = earlier ++ [first] ++ middle ++ [second] ++ later ∧
    RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
      (RegistrationNativeSecretWordMessage.eval candidate first) = some bytes ∧
    RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
      (RegistrationNativeSecretWordMessage.eval candidate second) = some bytes ∧
    RegistrationNativeSelectiveHiddenService.selected
      (RegistrationNativeKeyFamilyPreparation.inside target) candidate bytes = true

/-- The actual corrected-platform credit discharges the two-atom case internally and the remaining literal has its own same-run recovery receipt. -/
theorem repeat_logged (empty : before.1.server.sessions = []) (parsed : before.1.parsedAccepts = 0)
    (candidate : RegistrationNativeSuffixKeyPrf.Secret)
    (result : (WordResult source A Platform × RegistrationNativeSecretWordInterpreter.State n KemSK) × RegistrationNativeSecretWordRecoveryCompiler.State)
    (supported : result ∈ support (RegistrationNativeSecretWordRecoveryBound.logged setup.source candidate actual))
    (repeated : Repeated setup source seed scalar candidate result.1.1) : candidate ∈ result.2.2 := by
  have possible : result.1 ∈ support actual := by
    apply OracleComp.support_simulateQ_run'_subset
      (RawCtxSelectedQueryTrace.recorded (RegistrationNativeSecretWordRecoveryCompiler.closed setup.source candidate)
        RegistrationNativeSecretWordRecoveryCompiler.literals) _ (∅, [])
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst supported
  have credit := atom_bound setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge empty parsed result.1 possible
  obtain ⟨earlier, middle, later, first, second, bytes, shape, firstInput, secondInput, selected⟩ := repeated
  obtain ⟨message, key, member, formed, protectedInput, literal⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadDemandAlgebra.repeat_literal setup.joint setup.dh seed scalar candidate target
      (serverLog result.1.1.2.2) credit earlier middle later first second bytes shape firstInput secondInput selected
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRecoveryLog.demand_logged
    setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge empty candidate result supported
    message key (server_mem _ _ member) formed protectedInput literal


/-- The concrete byte execution's repeated Server demand event pays the original recovery advantage and original source bills. -/
theorem repeat_bound (empty : before.1.server.sessions = []) (parsed : before.1.parsedAccepts = 0)
    (budget : PqxdhDeploymentInterface.Budget) (bounded : RegistrationNativeInterface.Respects budget work) :
    Pr{let pair ← (RegistrationNativeSecretWordRecoveryBound.bytesView setup.source
      (fun candidate result => (candidate, result.1)) actual)}[Repeated setup source seed scalar pair.1 pair.2.1] ≤
    2 * (ENNReal.ofReal (RegistrationNativeSuffixKeyPrf.advantage setup.source
      (RegistrationNativeSuffixKeyRecovery.adversary setup.source (RegistrationNativeSecretWordRecoveryCompiler.guesses actual))) +
      (budget.cap 4 + budget.cap 5) * (256 ^ 160 : ℝ≥0∞)⁻¹ + (budget.cap 4 + budget.cap 5) * (256 ^ 32 : ℝ≥0∞)⁻¹) := by
  simpa only [Nat.cast_add] using RegistrationNativeSecretWordAliasPriorBound.bytes_bound setup.source actual (budget.cap 4 + budget.cap 5)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_bound setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge budget bounded .suffix)
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateClientErasure.run_bound setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge budget bounded .key)
    (fun candidate result => Repeated setup source seed scalar candidate result.1)
    (repeat_logged setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      route seed scalar serverKeyId bounds mode work before ordinary kem pairs publicKey challenge empty parsed)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.atom_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.atom_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.Repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.Repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.repeat_logged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.repeat_logged

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.repeat_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateRepeat.repeat_bound
