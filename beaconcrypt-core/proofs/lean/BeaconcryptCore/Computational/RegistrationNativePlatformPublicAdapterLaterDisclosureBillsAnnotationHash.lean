-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFamilyHash
/-! Pure archival capture and ordinal annotation preserve each actual low callback hash count. Lowering the native environment command then retains every admission failure and uses the original conservative ledger hash cells. -/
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
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.family
variable {n : Nat} {I E KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual archive annotation makes exactly the selected low callback requests; both boundary snapshots and archive updates are pure. -/
theorem annotated_hash (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    HashBound (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA (n := n) setup checks representation
      writer credential view failure allocation reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared query)
      (LowHashCost query) := by
  intro before
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.annotatedA,
    StateT.run_bind, StateT.run_map, StateT.run_get, StateT.run_modify, map_pure, pure_bind, bind_pure_comp]
  simp only [isQueryBoundP_map_iff,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.serviceA,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.zoom,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.templateService,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.shadow,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.withGet,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.lowPost, StateT.run]
  exact family_hash setup checks representation before.created selected prepared.pairs prepared.publicKey prepared.challenge
    writer credential view failure allocation reserveRegistration reservePeer erased helper
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) _ query before.entry

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.annotated_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.annotated_hash
