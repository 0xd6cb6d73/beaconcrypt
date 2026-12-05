-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootService
/-! Exact private reached root-service receipts generate finite reconstruction rules for the original source preimage. The receipt is analysis state only; normalization of an actual live root-input read still uses that read's literal retained, possibly cleared bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction (rootValue wholeInput components)
open RegistrationNativePlatformPublicAdapterArchivalRootService (Read SourceReceipt)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

noncomputable def rootRules (crypto : Pqxdh.Crypto) (book : List Read) : List (Rule source KemSK) :=
  book.flatMap (fun read => [wholeInput crypto ⟨read.request.input⟩, components crypto ⟨read.request.input⟩])

/-- A reached private original root receipt supplies both finite dependency rules, without making that preimage a live disclosure. -/
theorem root_rules (crypto : Pqxdh.Crypto) (book : List Read) (read : Read) (present : read ∈ book) :
    wholeInput crypto ⟨read.request.input⟩ ∈ rootRules (source := source) (KemSK := KemSK) crypto book ∧
      components crypto ⟨read.request.input⟩ ∈ rootRules (source := source) (KemSK := KemSK) crypto book := by
  constructor
  · exact List.mem_flatMap.mpr ⟨read, present, by simp⟩
  · exact List.mem_flatMap.mpr ⟨read, present, by simp⟩

/-- The finite recipe's root equals the actual reached source root, with the original pending getter's PQXDH domain derived internally. -/
theorem root_value (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (pending : agreement.RootKdfPending) (request : agreement.RootKdfRequest) (requested : pending.request = .ok request)
    (read : Read) (actual : SourceReceipt crypto request read) :
    rootValue crypto.crypto ⟨read.request.input⟩ = ⟨PqxdhRootTableInitialization.rootArray read.root⟩ := by
  obtain ⟨asked, called, _input, info⟩ := KeyAgreement.root_request_refines pending
  have same : asked = request := by simpa only [called, RustM.ok.injEq] using requested
  subst asked
  unfold rootValue
  rw [actual.1]
  apply congrArg RatchetChain.mk
  rw [← info]
  exact actual.2.symm

/-- Components known from several real replies reconstruct the same actual source root named by its private reached receipt. -/
theorem root_components (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (pending : agreement.RootKdfPending) (request : agreement.RootKdfRequest) (requested : pending.request = .ok request)
    (book : List Read) (read : Read) (present : read ∈ book) (actual : SourceReceipt crypto request read)
    (known : List (Value source KemSK))
    (inputs : ∀ index : Fin 6, Derivable (rootRules crypto.crypto book) known
      (Value.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock ⟨read.request.input⟩ index))) :
    Derivable (rootRules crypto.crypto book) known (Value.bytes ⟨PqxdhRootTableInitialization.rootArray read.root⟩) := by
  rw [← root_value crypto pending request requested read actual]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_derived crypto.crypto
    ⟨read.request.input⟩ (rootRules crypto.crypto book) known (root_rules crypto.crypto book read present).2 inputs

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_rules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_rules

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_value

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_components
