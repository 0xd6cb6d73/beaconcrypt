-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBundle
/-! The actual archival quiet callbacks count one Init bundle digest or one literal public hash. Constructor pins and HMAC are local; record commands bypass this environment in the native record interpreter. Malformed pin paths and all refusal replies remain. -/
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
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- Actual hash allowances of the quiet low source requests; direct record operations use the separate native World path. -/
def QuietHashCost : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain → Nat
  | .inl (.inr (.bundle _)) | .inl (.inr (.hash _)) => 1
  | _ => 0

/-- The complete actual quiet low callback has its source-derived hash cost, with raw pin parsing and every original failure retained. -/
theorem quiet_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.QuietQuery query) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet
      (n := n) (mlSource := source) setup checks representation created selected pairs publicKey challenge writer query quiet)
      (QuietHashCost query) := by
  intro before
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom_run, isQueryBoundP_map_iff]
  rcases query with (coin | command) | oversized
  · simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore, StateT.run_lift,
      bind_pure_comp, Hash, QuietHashCost]
  · cases command with
    | create edPin mlPin keyId =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet]
      split
      · simp only [StateT.run_map, isQueryBoundP_map_iff, QuietHashCost]
        exact create_core_hash (source := source) setup checks representation created selected pairs publicKey challenge _ _ _ _
      · trivial
    | bundle owner =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
        StateT.run_map, isQueryBoundP_map_iff, QuietHashCost]
      exact bundle_core_hash (source := source) setup checks representation created selected pairs publicKey challenge writer owner _ _
    | accept raw | build handle payload | finish owner raw => exact False.elim quiet
    | hmac key message => trivial
    | hash bytes =>
      simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet,
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.worldCore, StateT.run_lift,
      bind_pure_comp, Hash, QuietHashCost]
    | serverSend keyId plaintext | serverRaw raw | beaconSend owner plaintext | beaconRaw owner raw => trivial
  · cases oversized <;> trivial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.QuietHashCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.QuietHashCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.quiet_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.quiet_hash
