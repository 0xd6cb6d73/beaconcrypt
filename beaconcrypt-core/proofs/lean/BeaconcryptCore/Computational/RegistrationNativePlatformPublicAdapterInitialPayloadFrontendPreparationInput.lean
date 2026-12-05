-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformServerFrontendProgram
import BeaconcryptCore.Refinement.PeerOwnership
/-! Equal-length source applications have identical literal length/emptiness preflights. Completion lookup retains the same control, pin, consumed registration and requested identifier; only its application field changes. These source laws include empty operands and checked refusal paths and introduce no service-secrecy premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput
open RegistrationPublicationKernelErasure (mapOk)

def lookupApplication (application : Slice U8) (lookup : peer.CompletionLookup) : peer.CompletionLookup :=
  { lookup with application := application }

def initialApplication (application : Slice U8) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    RegistrationBoundKeySchedule.PublicInitial := { initial with application := application }

def adApplication (application : Slice U8) (pending : registration.ServerAdHash) : registration.ServerAdHash :=
  { pending with application := application }

/-- Replacing the private application leaves the exact owned transcript hash request unchanged. -/
theorem adRequest (application : Slice U8) (pending : registration.ServerAdHash) :
    (adApplication application pending).request = pending.request := rfl

/-- The actual owned digest continuation retains identical completed binding and failure outcomes when only private application bytes change. -/
theorem adResume (application : Slice U8) (pending : registration.ServerAdHash)
    (reply : core.option.Option (Array U8 64#usize)) :
    mapOk RegistrationBoundKeySchedule.publicInitial <$> (adApplication application pending).resume reply =
      mapOk (initialApplication application) <$>
        (mapOk RegistrationBoundKeySchedule.publicInitial <$> pending.resume reply) := by
  cases reply <;> simp only [registration.ServerAdHash.resume, adApplication,
    pqxdh.server_abort_candidate, ratchet.RatchetChain.as_bytes,
    bind_tc_ok,
    RawCtxMaterialInterpretation.rust_map_ok, mapOk]
  all_goals cases started : pqxdh.concrete.start_server_candidate_ratchet_kdf pending.candidate pending.root.bytes
  all_goals simp only [bind_tc_ok, bind_tc_fail, bind_tc_div]
  all_goals try rfl
  all_goals obtain ⟨completed, completeRun⟩ := BeaconcryptCore.PanicFreedom.SessionBinding.RegistrationBinding_complete_total pending.binding ‹Array U8 64#usize›
  all_goals simp only [completeRun, bind_tc_ok, RawCtxMaterialInterpretation.rust_map_ok,
    mapOk, RegistrationBoundKeySchedule.publicInitial, initialApplication]

/-- The actual Slice length operand is identical, including the platform integer representation. -/
theorem length (left right : Slice U8) (same : left.val.length = right.val.length) : left.len = right.len := by
  apply UScalar.eq_of_val_eq
  simpa only [Slice.len_val, Slice.length] using same

/-- The actual source empty-input gate is independent of equal-length private bytes. -/
theorem empty (left right : Slice U8) (same : left.val.length = right.val.length) :
    core.slice.Slice.is_empty left = core.slice.Slice.is_empty right := by
  simp only [core.slice.Slice.is_empty, core.slice.Slice.len, rust_primitives.slice.slice_length]
  rw [length left right same]

/-- The complete-message sizing gate sees the same actual identifier and application length. -/
theorem preflight (left right : Slice U8) (same : left.val.length = right.val.length) (keyId : U64) :
    RegistrationServerSdkSource.preflight left keyId = RegistrationServerSdkSource.preflight right keyId := by
  unfold RegistrationServerSdkSource.preflight
  rw [length left right same]

/-- Lookup creation changes only the application field, before any occupancy query or reservation. -/
theorem begin (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (registration : peer.ConsumedRegistration) (left right : Slice U8) :
    peer.begin_completion_lookup control pin registration right =
      mapOk (lookupApplication right) <$> peer.begin_completion_lookup control pin registration left := by
  cases next : pqxdh.server_next_key_id control with
  | fail error => simp only [peer.begin_completion_lookup, next, bind_tc_fail]; rfl
  | div => simp only [peer.begin_completion_lookup, next, bind_tc_div]; rfl
  | ok result => cases result with
    | Err previous => simp only [peer.begin_completion_lookup, next, bind_tc_ok, RawCtxMaterialInterpretation.rust_map_ok, mapOk]
    | Ok keyId => simp only [peer.begin_completion_lookup, next, bind_tc_ok, RawCtxMaterialInterpretation.rust_map_ok, mapOk, lookupApplication]

/-- The actual requested peer identifier is unchanged even if the applications differ. -/
theorem request (lookup : peer.CompletionLookup) (application : Slice U8) :
    (lookupApplication application lookup).request = lookup.request := rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.length' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.length
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.empty
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.preflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.preflight
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.begin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.begin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.request
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adApplication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adApplication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adRequest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adRequest

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adResume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationInput.adResume
