-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureCompleteWhole
/-! Whole-input transport through the original Build frontend admissions and application forwarding. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open BeaconcryptCore.Refinement CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RawCtxSelectedMessageKey (Slot)
open RawCtxInterpretedOpening (Opening)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E Metadata : Type}
variable {I : Type} {base : OracleSpec I}

/-- Actual extracted emptiness admission follows from the application length, without inspecting its bytes. -/
theorem build_application_empty_congr (left right : Slice U8)
    (lengths : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    core.slice.Slice.is_empty left = core.slice.Slice.is_empty right := by
  unfold core.slice.Slice.is_empty
  rw [slice_length_of_abs_length left right lengths]

/-- The original public response-size admission retains its exact Rust length and key identifier. -/
theorem build_preflight_length_congr (left right : Slice U8) (keyId : U64)
    (lengths : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    RegistrationServerSdkSource.preflight left keyId = RegistrationServerSdkSource.preflight right keyId := by
  have original := slice_length_of_abs_length left right lengths
  change RustM.ok (Slice.len left) = RustM.ok (Slice.len right) at original
  have actual : Slice.len left = Slice.len right := RustM.ok.inj original
  unfold RegistrationServerSdkSource.preflight
  rw [actual]

/-- The original pre-hash gate changes only its retained application after equal public emptiness admission. -/
theorem build_admission_application_map
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (availability : pqxdh.KeyIdAvailability) (agreement : beaconcrypt_core.agreement.ServerAgreement)
    (left right : Slice U8)
    (lengths : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    RegistrationPublicationKernelErasure.mapOk (fun pending : registration.ServerAdHash => {pending with application := right}) <$>
        registration.begin_server_completion control pin availability agreement left =
      registration.begin_server_completion control pin availability agreement right := by
  unfold registration.begin_server_completion
  rw [build_application_empty_congr left right lengths]
  rw [map_bind]
  apply bind_congr
  intro empty
  cases empty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [map_bind]
    apply bind_congr
    intro matched
    cases matched with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [map_bind]
      apply bind_congr
      intro serverBinding
      rw [map_bind]
      apply bind_congr
      intro committed
      cases committed with
      | Err previous => rfl
      | Ok candidate =>
        rw [map_bind]
        apply bind_congr
        intro identity
        rw [map_bind]
        apply bind_congr
        intro ephemeral
        rw [map_bind]
        apply bind_congr
        intro ciphertext
        rw [map_bind]
        apply bind_congr
        intro keyId
        rw [map_bind]
        apply bind_congr
        intro input
        rfl

/-- Actual key allocation forwards the application without changing failure, divergence or the assigned identifier. -/
theorem build_lookup_begin_application_map (control : pqxdh.ServerState)
    (pin : session.ServerAuthenticationPin) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (left right : Slice U8) :
    RegistrationPublicationKernelErasure.mapOk (fun lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup =>
        {lookup with application := right}) <$>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready left =
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready right := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin
  rw [map_bind]
  apply bind_congr
  intro next
  cases next <;> rfl

/-- The public pre-hash descriptor changes only its explicit application after equal original length admission. -/
theorem build_public_admission_application_map
    (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (availability : pqxdh.KeyIdAvailability) (agreement : RegistrationBoundGate.PublicAgreement)
    (left right : Slice U8)
    (lengths : (TranscriptAuthParts.absSlice left).length = (TranscriptAuthParts.absSlice right).length) :
    RegistrationPublicationKernelErasure.mapOk (fun pending : RegistrationBoundKeySchedule.PublicAd =>
        {pending with application := right}) <$>
      RegistrationBoundGate.gate control pin availability agreement left =
    RegistrationBoundGate.gate control pin availability agreement right := by
  unfold RegistrationBoundGate.gate
  rw [← build_admission_application_map control pin availability _ left right lengths,
    Functor.map_map, Functor.map_map]
  apply congrArg (fun f => f <$> registration.begin_server_completion control pin availability
    (RegistrationBoundGate.atRoot agreement RegistrationBoundKeySchedule.zero) left)
  funext result
  cases result <;> rfl

/-- The actual optional digest continuation forwards its application through every original Rust outcome. -/
theorem build_ad_hash_resume_application_map (pending : registration.ServerAdHash) (right : Slice U8)
    (reply : RegistrationServerAdHash.DigestReply) :
    RegistrationPublicationKernelErasure.mapOk (fun initial : registration.ServerInitialKdf =>
        {initial with application := right}) <$> pending.resume reply =
      ({pending with application := right} : registration.ServerAdHash).resume reply := by
  unfold registration.ServerAdHash.resume
  cases reply with
  | none =>
    rw [map_bind]
    apply bind_congr
    intro previous
    rfl
  | some digest =>
    rw [map_bind]
    apply bind_congr
    intro root
    rw [map_bind]
    apply bind_congr
    intro staged
    rw [map_bind]
    apply bind_congr
    intro binding
    rfl

/-- Public initializer projection retains the same digest, binding, candidate and enclosing Rust result. -/
theorem build_public_ad_resume_application_map (pending : RegistrationBoundKeySchedule.PublicAd) (right : Slice U8)
    (reply : RegistrationServerAdHash.DigestReply) :
    RegistrationPublicationKernelErasure.mapOk (fun initial : RegistrationBoundKeySchedule.PublicInitial =>
        {initial with application := right}) <$>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending reply =
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume {pending with application := right} reply := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume
  change (RegistrationPublicationKernelErasure.mapOk (fun initial : RegistrationBoundKeySchedule.PublicInitial =>
      {initial with application := right})) <$>
        (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$>
          (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).resume reply) =
      RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$>
        ({RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero with application := right} :
          registration.ServerAdHash).resume reply
  rw [← build_ad_hash_resume_application_map (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero)
    right reply, Functor.map_map, Functor.map_map]
  apply congrArg (fun f => f <$> (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).resume reply)
  funext result
  cases result <;> rfl

/-- The original public AD hash receives identical request bytes and retains one common actual callback execution. -/
theorem build_public_ad_derive_application_map {m : Type → Type} [Monad m] [LawfulMonad m]
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pending : RegistrationBoundKeySchedule.PublicAd) (right : Slice U8) :
    (fun result => RegistrationPublicationKernelErasure.mapOk (fun initial : RegistrationBoundKeySchedule.PublicInitial =>
        {initial with application := right}) <$> result) <$>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending =
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash {pending with application := right} := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  have request : (RegistrationBoundKeySchedule.restoreAd {pending with application := right} RegistrationBoundKeySchedule.zero).request =
      (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request := rfl
  rw [request]
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
  | fail error => simp only [map_pure]; rfl
  | div => simp only [map_pure]; rfl
  | ok request =>
    rw [map_bind]
    apply bind_congr
    intro reply
    rw [map_pure, build_public_ad_resume_application_map]

/-- Actual occupancy admission updates only the retained application after equal original length admission. -/
theorem build_native_lookup_resume_application_map (lookup : peer.CompletionLookup) (right : Slice U8)
    (occupied : Bool)
    (lengths : (TranscriptAuthParts.absSlice lookup.application).length = (TranscriptAuthParts.absSlice right).length) :
    RegistrationPublicationKernelErasure.mapOk (fun pending : registration.ServerAdHash => {pending with application := right}) <$>
        lookup.resume occupied =
      ({lookup with application := right} : peer.CompletionLookup).resume occupied := by
  unfold peer.CompletionLookup.resume
  rw [map_bind]
  apply bind_congr
  intro availability
  exact build_admission_application_map lookup.control lookup.pin availability lookup.registration.agreement
    lookup.application right lengths

/-- The public lookup keeps the original occupancy, native root association and all nonapplication fields. -/
theorem build_lookup_resume_application_map
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (right : Slice U8)
    (occupied : Bool)
    (lengths : (TranscriptAuthParts.absSlice lookup.application).length = (TranscriptAuthParts.absSlice right).length) :
    RegistrationPublicationKernelErasure.mapOk (fun pending : RegistrationBoundKeySchedule.PublicAd =>
        {pending with application := right}) <$>
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied =
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume {lookup with application := right} occupied := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume
  change (RegistrationPublicationKernelErasure.mapOk (fun pending : RegistrationBoundKeySchedule.PublicAd =>
      {pending with application := right})) <$>
        (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots lookup).resume occupied) =
      RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
        ({RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native
            RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots lookup with application := right} :
          peer.CompletionLookup).resume occupied
  rw [← build_native_lookup_resume_application_map _ right occupied lengths, Functor.map_map, Functor.map_map]
  apply congrArg (fun f => f <$> (RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.native
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.zeroRoots lookup).resume occupied)
  funext result
  cases result <;> rfl

/-- The native digest continuation preserves every W1 field beside the supplied application projection. -/
theorem build_ad_resume_field_view {L : Type} (project : Slice U8 → L)
    (left right : registration.ServerAdHash) (fields : serverAdView project left = serverAdView project right)
    (reply : RegistrationServerAdHash.DigestReply) :
    RegistrationPublicationKernelErasure.mapOk (serverKdfView project) <$> left.resume reply =
      RegistrationPublicationKernelErasure.mapOk (serverKdfView project) <$> right.resume reply := by
  rcases left with ⟨leftCandidate, leftBinding, leftRoot, leftApplication, leftInput⟩
  rcases right with ⟨rightCandidate, rightBinding, rightRoot, rightApplication, rightInput⟩
  simp only [serverAdView, Prod.mk.injEq] at fields
  rcases fields with ⟨candidate, binding, root, application, input⟩
  subst rightCandidate
  subst rightBinding
  subst rightRoot
  subst rightInput
  unfold registration.ServerAdHash.resume
  cases reply with
  | none => rfl
  | some digest =>
    rw [map_bind, map_bind]
    apply bind_congr
    intro rootBytes
    rw [map_bind, map_bind]
    apply bind_congr
    intro staged
    rw [map_bind, map_bind]
    apply bind_congr
    intro completed
    simp only [RawCtxMaterialInterpretation.rust_map_ok, RegistrationPublicationKernelErasure.mapOk,
      serverKdfView, application]

/-- The actual public pre-hash carrier retains every coordinate beside the whole selected plaintext. -/
def publicAdWholeFieldView {K : Type} (keep : Pqxdh.Bytes → K) (material : RawCtxSelectedMessageKey.Slot)
    (pending : RegistrationBoundKeySchedule.PublicAd) :=
  (pending.candidate, pending.binding, pending.input,
    materialPlaintextView keep material
      (Pqxdh.LE64 pending.candidate.key_id.val ++ TranscriptAuthParts.absSlice pending.application))

/-- The whole-input length rule supplies the original admission length internally, without a suffix-keep premise. -/
theorem public_ad_whole_length_fields {K : Type} (keep : Pqxdh.Bytes → K)
    (direction : Direction) (position : Nat) (fits : Fits keep direction position)
    (material : RawCtxSelectedMessageKey.Slot) (left right : RegistrationBoundKeySchedule.PublicAd)
    (whole : publicAdWholeFieldView keep material left = publicAdWholeFieldView keep material right) :
    (left.candidate, left.binding, left.input, (TranscriptAuthParts.absSlice left.application).length) =
      (right.candidate, right.binding, right.input, (TranscriptAuthParts.absSlice right.application).length) := by
  have candidate : left.candidate = right.candidate := congrArg (fun value => value.1) whole
  have binding : left.binding = right.binding := congrArg (fun value => value.2.1) whole
  have input : left.input = right.input := congrArg (fun value => value.2.2.1) whole
  have summary := congrArg (fun value => value.2.2.2) whole
  change materialPlaintextView keep material
      (Pqxdh.LE64 left.candidate.key_id.val ++ TranscriptAuthParts.absSlice left.application) =
    materialPlaintextView keep material
      (Pqxdh.LE64 right.candidate.key_id.val ++ TranscriptAuthParts.absSlice right.application) at summary
  rw [candidate] at summary
  have total := fits_length (material_plaintext_fits keep fits material) summary
  simp only [List.length_append] at total
  have lengths := Nat.add_left_cancel total
  rw [candidate, binding, input, lengths]

/-- The actual public initializer retains candidate/binding beside its whole selected or known plaintext. -/
def publicInitialWholeFieldView {K : Type} (keep : Pqxdh.Bytes → K) (material : RawCtxSelectedMessageKey.Slot)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :=
  (initial.candidate, initial.binding, materialPlaintextView keep material
    (Pqxdh.LE64 initial.candidate.key_id.val ++ TranscriptAuthParts.absSlice initial.application))

/-- The actual digest continuation supplies the whole initializer relation internally for every optional reply. -/
theorem public_ad_resume_whole_fields {K : Type} (keep : Pqxdh.Bytes → K)
    (material : RawCtxSelectedMessageKey.Slot) (left right : RegistrationBoundKeySchedule.PublicAd)
    (whole : publicAdWholeFieldView keep material left = publicAdWholeFieldView keep material right)
    (reply : RegistrationServerAdHash.DigestReply) :
    RegistrationPublicationKernelErasure.mapOk (publicInitialWholeFieldView keep material) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume left reply =
      RegistrationPublicationKernelErasure.mapOk (publicInitialWholeFieldView keep material) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume right reply := by
  rcases left with ⟨leftCandidate, leftBinding, leftApplication, leftInput⟩
  rcases right with ⟨rightCandidate, rightBinding, rightApplication, rightInput⟩
  simp only [publicAdWholeFieldView, Prod.mk.injEq] at whole
  rcases whole with ⟨candidate, binding, input, summary⟩
  subst rightCandidate
  subst rightBinding
  subst rightInput
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume
  rw [Functor.map_map, Functor.map_map]
  unfold registration.ServerAdHash.resume
  cases reply with
  | none => rfl
  | some digest =>
    rw [map_bind, map_bind]
    apply bind_congr
    intro rootBytes
    rw [map_bind, map_bind]
    apply bind_congr
    intro staged
    rw [map_bind, map_bind]
    apply bind_congr
    intro completed
    simp only [RawCtxMaterialInterpretation.rust_map_ok,
      RegistrationPublicationKernelErasure.mapOk, RegistrationBoundKeySchedule.publicInitial,
      publicInitialWholeFieldView, RegistrationBoundKeySchedule.restoreAd, summary]

/-- Actual AD derivation preserves the whole initializer view and the same reached monadic state for every hash reply. -/
theorem public_ad_derive_whole_fields {m : Type → Type} [Monad m] [LawfulMonad m] {K : Type}
    (keep : Pqxdh.Bytes → K) (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (material : RawCtxSelectedMessageKey.Slot) (left right : RegistrationBoundKeySchedule.PublicAd)
    (whole : publicAdWholeFieldView keep material left = publicAdWholeFieldView keep material right) :
    (fun result => RegistrationPublicationKernelErasure.mapOk (publicInitialWholeFieldView keep material) <$> result) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash left =
      (fun result => RegistrationPublicationKernelErasure.mapOk (publicInitialWholeFieldView keep material) <$> result) <$>
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash right := by
  have input : left.input = right.input := congrArg (fun value => value.2.2.1) whole
  have request : (RegistrationBoundKeySchedule.restoreAd right RegistrationBoundKeySchedule.zero).request =
      (RegistrationBoundKeySchedule.restoreAd left RegistrationBoundKeySchedule.zero).request := by
    simp only [RegistrationBoundKeySchedule.restoreAd, registration.ServerAdHash.request]
    rw [input]
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  rw [request]
  cases requested : (RegistrationBoundKeySchedule.restoreAd left RegistrationBoundKeySchedule.zero).request with
  | fail error => simp only [map_pure]
  | div => simp only [map_pure]
  | ok request =>
    rw [map_bind, map_bind]
    apply bind_congr
    intro reply
    rw [map_pure, map_pure, public_ad_resume_whole_fields keep material left right whole reply]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_application_empty_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_application_empty_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_preflight_length_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_preflight_length_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_admission_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_admission_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_lookup_begin_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_lookup_begin_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_admission_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_admission_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_hash_resume_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_hash_resume_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_resume_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_resume_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_derive_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_derive_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_native_lookup_resume_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_native_lookup_resume_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_lookup_resume_application_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_lookup_resume_application_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_resume_field_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_resume_field_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicAdWholeFieldView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicAdWholeFieldView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_whole_length_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_whole_length_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicInitialWholeFieldView' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicInitialWholeFieldView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_resume_whole_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_resume_whole_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_derive_whole_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_derive_whole_fields

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_application_empty_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_preflight_length_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.slice_length_of_abs_length]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_admission_application_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_application_empty_congr]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_admission_application_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_admission_application_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_resume_application_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_ad_hash_resume_application_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_derive_application_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_public_ad_resume_application_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_native_lookup_resume_application_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_admission_application_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_lookup_resume_application_map includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.build_native_lookup_resume_application_map]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicAdWholeFieldView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.materialPlaintextView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_whole_length_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.fits_length,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.material_plaintext_fits]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.publicInitialWholeFieldView includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.materialPlaintextView]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_derive_whole_fields includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.public_ad_resume_whole_fields]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
