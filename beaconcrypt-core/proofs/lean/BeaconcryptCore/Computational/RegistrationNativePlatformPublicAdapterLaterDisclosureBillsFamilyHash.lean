-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsQuiet
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFinish
/-! Actual archival World callback hash allowances are derived from each concrete source leaf. Raw pin and packet parsing, every missing owner, authentication failure and source refusal remain part of the same family. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.accept
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Source-derived actual callback hash allowances: Accept1, Build5, Finish3, and the original quiet source allowance. -/
def LowHashCost : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Nat
  | .inl (.inr (.accept _)) => 1
  | .inl (.inr (.build _ _)) => 5
  | .inl (.inr (.finish _ _)) => 3
  | query => QuietHashCost query

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
variable [primitive : AdapterSealPrimitive.Operations]
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n source KemSK P →
      RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n)) (exposed : Bool)

/-- The complete actual low World callback family has the derived hash allowance on every typed request and incoming state, including malformed raw packets. -/
theorem family_hash (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family setup checks representation
      created selected pairs publicKey challenge writer credential view failure allocation reserveRegistration reservePeer
      erased helper hide exposed query) (LowHashCost query) := by
  intro before
  rcases query with (coin | command) | oversized
  · exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inl coin)) trivial before
  · cases command with
    | create edPin mlPin keyId =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.create edPin mlPin keyId))) trivial before
    | bundle owner => exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.bundle owner))) trivial before
    | accept raw =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family, LowHashCost]
      split
      · trivial
      · simp only [StateT.run_map, isQueryBoundP_map_iff]
        exact accept_hash setup checks representation created.seed selected pairs publicKey challenge exposed
          setup.source setup.hmac setup.source.crypto source.verify reserveRegistration _ before
    | build handle payload =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family,
        StateT.run_map, isQueryBoundP_map_iff, LowHashCost]
      exact build_hash hide setup credential view failure allocation erased reservePeer helper writer setup.hmac handle _ before
    | finish owner raw =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family,
        StateT.run_map, isQueryBoundP_map_iff, LowHashCost]
      exact finish_hash hide setup setup.hmac selected pairs publicKey challenge exposed _ owner _ before
    | hmac key message =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.hmac key message))) trivial before
    | hash bytes =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.hash bytes))) trivial before
    | serverSend keyId plaintext =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.serverSend keyId plaintext))) trivial before
    | serverRaw raw =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.serverRaw raw))) trivial before
    | beaconSend owner plaintext =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.beaconSend owner plaintext))) trivial before
    | beaconRaw owner raw =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inl (.inr (.beaconRaw owner raw))) trivial before
  · cases oversized with
    | serverSend keyId bytes over =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inr (.serverSend keyId bytes over)) trivial before
    | beaconSend owner bytes over =>
      exact quiet_hash setup checks representation created selected pairs publicKey challenge writer (.inr (.beaconSend owner bytes over)) trivial before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LowHashCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.LowHashCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.family_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.family_hash
