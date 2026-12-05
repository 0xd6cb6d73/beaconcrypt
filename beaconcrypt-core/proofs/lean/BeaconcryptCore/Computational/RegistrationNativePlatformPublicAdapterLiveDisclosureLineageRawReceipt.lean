-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt
/-! The actual raw-owner parser and validation gates cut to the current source receive before its optional reply. Every malformed/empty/replayed/opening-refused delivery retains its real source publication and callback state. The decoded sequence, sender pin, associated data and retained slices are derived before the opening result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt
open BeaconcryptCore.Refinement
variable {S Metadata : Type}

/-- Every supported raw operation either rejects in its original prelude or executes the literal receive on its validated immutable context; no plaintext-success premise selects that branch. -/
theorem raw (impl : QueryImpl RawCtxWholeOwner.PrimitiveSpec (StateT S ProbComp))
    (decode : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes) (owner : RawCtxWholeOwner.OwnerState Metadata)
    (before : S) (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) × S)
    (supported : result ∈ support (RawCtxWholeOwner.rawGame impl decode bytes owner before)) :
    result = (RawCtxWholeOwner.publish owner (owner.owner.kernel, .None), before) ∨
    ∃ frame slices received,
      bytes.isEmpty = false ∧ decode bytes = some frame ∧
      RawCtxReceive.ValidFrame owner.owner.expectedSender owner.owner.associatedData frame ∧
      RawCtxFrameDecoding.fromPayload frame.payload = some slices ∧
      received ∈ support ((simulateQ (impl ∘ₛ RawCtxWholeOwner.adapter)
        (RawCtxOwnerOracle.receive owner.owner.kernel frame.sequence ⟨bytes, frame, owner.owner.associatedData⟩)).run before) ∧
      result = (RawCtxWholeOwner.publish owner received.1, received.2) := by
  unfold RawCtxWholeOwner.rawGame RawCtxWholeOwner.rawReceive StateT.run at supported
  dsimp only [StateT.run] at supported
  by_cases empty : bytes.isEmpty = true
  · simp only [empty, ite_true, simulateQ_pure] at supported
    change result ∈ support (pure (RawCtxWholeOwner.publish owner (owner.owner.kernel, .None), before) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    exact Or.inl supported
  · simp only [empty] at supported
    cases decoded : decode bytes with
    | none =>
      simp only [decoded] at supported
      change result ∈ support (pure (RawCtxWholeOwner.publish owner (owner.owner.kernel, .None), before) : ProbComp _) at supported
      rw [mem_support_pure_iff] at supported
      exact Or.inl supported
    | some frame =>
      simp only [decoded] at supported
      by_cases valid : RawCtxReceive.ValidFrame owner.owner.expectedSender owner.owner.associatedData frame
      · simp only [valid, ite_true] at supported
        change result ∈ support ((simulateQ impl (do
          let performed ← simulateQ RawCtxWholeOwner.adapter (RawCtxOwnerOracle.receive owner.owner.kernel frame.sequence
            ⟨bytes, frame, owner.owner.associatedData⟩)
          pure (RawCtxWholeOwner.publish owner performed))).run before) at supported
        simp only [simulateQ_bind, simulateQ_pure,
          StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
        obtain ⟨received, called, same⟩ := supported
        have actual := called
        rw [← QueryImpl.simulateQ_compose] at actual
        obtain ⟨slices, parsed⟩ := (RawCtxFrameDecoding.fromPayload_some_iff frame.payload).mpr valid.2.1
        exact Or.inr ⟨frame, slices, received, by simpa using empty, rfl, valid, parsed, actual, same⟩
      · simp only [valid, ite_false] at supported
        change result ∈ support (pure (RawCtxWholeOwner.publish owner (owner.owner.kernel, .None), before) : ProbComp _) at supported
        rw [mem_support_pure_iff] at supported
        exact Or.inl supported


private theorem flatten_compose {J K T P : Type} {spec : OracleSpec J} {target : OracleSpec K}
    (impl : QueryImpl spec (StateT T (StateT P ProbComp))) (compiler : QueryImpl target (OracleComp spec)) :
    (impl ∘ₛ compiler).flattenStateT = impl.flattenStateT ∘ₛ compiler := by
  funext query before
  change (fun result => (result.1.1, result.1.2, result.2)) <$>
      ((simulateQ impl (compiler query)).run before.1).run before.2 =
    (simulateQ impl.flattenStateT (compiler query)).run before
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp]

open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (receiveInput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads (isBeacon)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt (KdfPath)
open RawCtxSourceChainHandles
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {I KemSK Reader Response P E R : Type} {base : OracleSpec I}

/-- Literal current native raw delivery derives every decoding, prepared-sequence and selected positional-material fact internally before its optional opening reply, preserving complete callback states and source publication. -/
theorem current_raw (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (recorded : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (address : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner)
    (owner : RawCtxWholeOwner.OwnerState Metadata)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views address objects = some owner.owner.kernel)
    (sender : U64) (decode : RawCtxReceive.FrameDecoder) (bytes : Pqxdh.Bytes)
    (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (result : (core.option.Option RawCtxWholeOwner.Decrypted × RawCtxWholeOwner.OwnerState Metadata) ×
      (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (actual : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve).flattenStateT
      ((RawCtxMixedOwner.ownerImpl sender decode (.inr bytes)).run owner)).run before)) :
    result = (RawCtxWholeOwner.publish owner (owner.owner.kernel, .None), before) ∨
    ∃ origin frame slices opened requests middle reply,
      bytes.isEmpty = false ∧ decode bytes = some frame ∧
      RawCtxReceive.ValidFrame owner.owner.expectedSender owner.owner.associatedData frame ∧
      RawCtxFrameDecoding.fromPayload frame.payload = some slices ∧
      shadow.roots address = some origin ∧
      KdfPath (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
        before middle requests ∧ requests.length ≤ 51 ∧
      opened.entry = owner.owner.kernel ∧ opened.context = ⟨bytes, frame, owner.owner.associatedData⟩ ∧
      opened.sequence = .ok frame.sequence ∧ 0 < frame.sequence.val ∧
      opened.material = .ok (.Some (materialOf setup.source id (receiveInput (isBeacon origin.birth) origin (frame.sequence.val - 1)))) ∧
      (reply, result.2) ∈ support
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
          (.inr opened)).run middle) ∧ result.1 = RawCtxWholeOwner.publish owner (RawCtxOwnerOracle.finish opened reply) := by
  let native := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.native setup codec reserve
  have callback : ((native.flattenStateT ∘ₛ RawCtxMixedOwner.receiveAdapter) ∘ₛ RawCtxWholeOwner.adapter) =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT := by
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative,
      flatten_compose, flatten_compose]
  have rawSupport : result ∈ support (RawCtxWholeOwner.rawGame
      (native.flattenStateT ∘ₛ RawCtxMixedOwner.receiveAdapter) decode bytes owner before) := by
    change result ∈ support ((simulateQ native.flattenStateT
      (simulateQ RawCtxMixedOwner.receiveAdapter ((RawCtxWholeOwner.rawReceive decode bytes).run owner))).run before) at actual
    simpa only [RawCtxWholeOwner.rawGame, QueryImpl.simulateQ_compose] using actual
  rcases raw _ decode bytes owner before result rawSupport with rejected | ⟨frame, slices, received, nonempty, decoded, valid, parsed, called, same⟩
  · exact Or.inl rejected
  · rw [callback] at called
    have receiveCut := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.current_receive
      setup codec reserve views shadow objects recorded address owner.owner.kernel selected frame.sequence
      ⟨bytes, frame, owner.owner.associatedData⟩ before received called
    rcases receiveCut with rejected | ⟨origin, opened, requests, middle, reply, root, path, count, saved, contextEq, sequence, positive, materialAt, openedCall, finished⟩
    · exact Or.inl (same.trans (by rw [rejected]))
    · cases same
      exact Or.inr ⟨origin, frame, slices, opened, requests, middle, reply, nonempty, decoded, valid, parsed,
        root, path, count, saved, contextEq, sequence, positive, materialAt, openedCall, congrArg (RawCtxWholeOwner.publish owner) finished⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt.raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt.raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt.current_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRawReceipt.current_raw
