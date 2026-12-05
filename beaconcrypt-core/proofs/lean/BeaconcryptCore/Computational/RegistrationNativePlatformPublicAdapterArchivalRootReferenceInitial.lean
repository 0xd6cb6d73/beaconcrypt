-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup
import BeaconcryptCore.Computational.RegistrationServerAdHash
/-! Actual completion admission produces a root-free PublicAd descriptor before the real transcript hash. Its callback receives only HashRequest; every optional reply passes through the owned core continuation and retains the actual completed binding or abort state. Private restoration alone supplies root bytes. The exact Server-role initializer law and all monadic poststates are derived internally, without a caller AD or success premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup (Lookup)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)

def native (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) : registration.ServerInitialKdf :=
  ⟨initial.candidate, initial.binding, initial.application,
    PqxdhInitialRatchetComplementarity.serverPending (roots reference)⟩

def nativeAd (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (pending : RegistrationBoundKeySchedule.PublicAd) : registration.ServerAdHash :=
  RegistrationBoundKeySchedule.restoreAd pending
    (RegistrationBoundSource.rootValue (roots reference))

private theorem admission_public (control : pqxdh.ServerState)
    (pin : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreement : RegistrationBoundGate.PublicAgreement) (application : Slice U8)
    (root : Array U8 32#usize) :
    RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
      registration.begin_server_completion control pin availability
        ⟨agreement.pending, agreement.binding, ⟨root⟩⟩ application =
      RegistrationBoundGate.gate control pin availability agreement application := by
  simpa only [RegistrationBoundGate.atRoot, RegistrationBoundSource.root_value_array] using
    RegistrationBoundGate.gate_root control pin availability agreement application
      (RegistrationBoundSource.rootValue root)

private theorem admission_source (control : pqxdh.ServerState)
    (pin : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreement : RegistrationBoundGate.PublicAgreement) (application : Slice U8)
    (root : Array U8 32#usize) :
    registration.begin_server_completion control pin availability
        ⟨agreement.pending, agreement.binding, ⟨root⟩⟩ application =
      RegistrationPublicationKernelErasure.mapOk
        (fun pending => RegistrationBoundKeySchedule.restoreAd pending (RegistrationBoundSource.rootValue root)) <$>
      RegistrationBoundGate.gate control pin availability agreement application := by
  simpa only [RegistrationBoundGate.atRoot, RegistrationBoundSource.root_value_array] using
    RegistrationBoundGate.gate_source control pin availability agreement application
      (RegistrationBoundSource.rootValue root)

private theorem mapped (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (action : RustM (core.result.Result RegistrationBoundKeySchedule.PublicAd pqxdh.ServerState)) :
    RegistrationPublicationKernelErasure.mapOk (nativeAd roots reference) <$> action =
      rust (nativeAd roots reference) action := by
  cases action with
  | fail error | div => rfl
  | ok outcome => cases outcome <;> rfl

/-- Actual occupancy admission restores only the private root of its pre-hash continuation. -/
theorem resume_source (roots : Roots) (lookup : Lookup) (occupied : Bool) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native roots lookup).resume occupied =
      rust (nativeAd roots lookup.ready.reference)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied) := by
  cases occupied
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume,
    peer.CompletionLookup.resume, Bool.false_eq_true, ite_false, ite_true, bind_tc_ok,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native]
  all_goals rw [admission_public, admission_source]
  all_goals exact mapped roots lookup.ready.reference _


abbrev Hash (m : Type → Type) :=
  registration.HashRequest → m RegistrationServerAdHash.DigestReply

def resume (pending : RegistrationBoundKeySchedule.PublicAd)
    (reply : RegistrationServerAdHash.DigestReply) :
    RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState) :=
  RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$>
    (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).resume reply

/-- Hashing receives only the actual transcript request; all optional replies go through the owned core continuation. -/
def derive {m : Type → Type} [Monad m] (hash : Hash m)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    m (RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState)) :=
  let selected := RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero
  match selected.request with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok request => do
      let reply ← hash request
      pure (resume pending reply)

private theorem pending_exact (candidate : pqxdh.ServerRegistrationCandidate) (bytes : Array U8 32#usize) :
    pqxdh.concrete.start_server_candidate_ratchet_kdf candidate bytes =
      .ok (PqxdhInitialRatchetComplementarity.serverPending bytes) := by
  simpa only [pqxdh.concrete.start_server_candidate_ratchet_kdf,
    pqxdh.ServerRegistrationCandidate.ratchet_initialization, pqxdh.concrete.start_server_ratchet_kdf,
    PqxdhInitialRatchetComplementarity.serverPending] using pqxdh.concrete.start_server_ratchet_kdf_exact bytes

/-- Every consumed optional digest produces the exact native initializer or original abort outcome under private root restoration. -/
theorem ad_resume_source (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (pending : RegistrationBoundKeySchedule.PublicAd) (reply : RegistrationServerAdHash.DigestReply) :
    (nativeAd roots reference pending).resume reply =
      rust (native roots reference) (resume pending reply) := by
  cases reply with
  | none => rfl
  | some digest =>
    obtain ⟨binding, bindingRun, _⟩ := BeaconcryptCore.Refinement.SessionBinding.complete_refines pending.binding digest
    simp only [nativeAd, resume, RegistrationBoundKeySchedule.restoreAd, registration.ServerAdHash.resume,
      ratchet.RatchetChain.as_bytes, RegistrationBoundSource.root_value_array, pending_exact, bindingRun,
      bind_tc_ok, RawCtxMaterialInterpretation.rust_map_ok, RegistrationPublicationKernelErasure.mapOk,
      RegistrationBoundKeySchedule.publicInitial, rust,
      RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, native]


/-- Hash request bytes omit the restored root, without exposing the application's bytes to the callback. -/
theorem ad_request_source (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    (nativeAd roots reference pending).request =
      (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request := rfl


/-- The same actual hash callback and every reached monadic poststate survive private root restoration. -/
theorem derive_source {m : Type → Type} [Monad m] [LawfulMonad m]
    (roots : Roots) (reference : RegistrationNativeSecretWord.Key) (hash : Hash m)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    RegistrationServerAdHash.runWith hash (nativeAd roots reference pending) =
      rust (native roots reference) <$> derive hash pending := by
  unfold RegistrationServerAdHash.runWith derive
  rw [ad_request_source]
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request
  all_goals simp only [requested, map_bind, map_pure, ad_resume_source, rust]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_resume_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_resume_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_request_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.ad_request_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive_source
