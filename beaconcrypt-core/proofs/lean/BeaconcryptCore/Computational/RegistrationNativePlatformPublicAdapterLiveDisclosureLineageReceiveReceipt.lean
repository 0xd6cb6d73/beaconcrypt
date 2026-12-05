-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions
import BeaconcryptCore.Computational.RawCtxOpeningOccurrence
/-! The actual current receive is cut before its optional opening reply. Its complete stateful KDF prefix is retained, and every reached opening is identified with its original registration root, receive direction and positive wire predecessor. Cached and future paths and rejected optional replies remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt
open BeaconcryptCore.Refinement
open RawCtxMaterialPositions (Prefix)
open RawCtxOwnerProvenance (Scope)
variable {S Context Plaintext : Type}

/-- Every private KDF occurrence retains the real input, reply and mutable callback poststate; the relation adds no source effect. -/
inductive KdfPath (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp)) :
    S → S → List SymmetricRatchetKdfRequest → Prop where
  | nil (before : S) : KdfPath impl before before []
  | step (before middle after : S) (request : SymmetricRatchetKdfRequest) (response : RatchetKdfResponse)
      (requests : List SymmetricRatchetKdfRequest)
      (called : (response, middle) ∈ support ((impl (.inl request)).run before))
      (tail : KdfPath impl middle after requests) : KdfPath impl before after (request :: requests)

private theorem prefix_scope (execute : KdfInterpreter) (target : U64) (context : Context)
    {first last : ReceiveEffect Context} {requests : List SymmetricRatchetKdfRequest}
    (trace : Prefix execute first last requests) (scope : Scope target context first) : Scope target context last := by
  induction trace with
  | refl => exact scope
  | step pending next final requests resumed tail ih =>
    have actual : RawCtxOwnerOracle.resume pending (execute pending.request) = next :=
      RustM.ok.inj ((RawCtxOwnerOracle.resume_exact pending _).symm.trans resumed)
    apply ih
    have following := RawCtxOwnerProvenance.oracle_resume_scope pending (execute pending.request)
    rw [actual, scope.1, scope.2] at following
    exact following

/-- An actual supported continuation crosses the exact source KDF prefix before reaching its unchanged remaining source program. -/
theorem prefix_cut (execute : KdfInterpreter)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (kdf : ∀ request before reply after, (reply, after) ∈ support ((impl (.inl request)).run before) → reply = execute request)
    {first last : ReceiveEffect Context} {requests : List SymmetricRatchetKdfRequest}
    (trace : Prefix execute first last requests) (before : S)
    (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (supported : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program first)).run before)) :
    ∃ middle, KdfPath impl before middle requests ∧
      result ∈ support ((simulateQ impl (RawCtxOwnerOracle.program last)).run middle) := by
  induction trace generalizing before with
  | refl => exact ⟨before, .nil before, supported⟩
  | step pending next final requests resumed tail ih =>
    simp only [RawCtxOwnerOracle.program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at supported
    obtain ⟨reply, called, continued⟩ := supported
    have response := kdf pending.request before reply.1 reply.2 called
    have actual : RawCtxOwnerOracle.resume pending reply.1 = next := by
      rw [response]
      exact RustM.ok.inj ((RawCtxOwnerOracle.resume_exact pending _).symm.trans resumed)
    rw [actual] at continued
    obtain ⟨middle, path, support⟩ := ih reply.2 continued
    exact ⟨middle, .step before reply.2 middle pending.request reply.1 requests called path, support⟩

/-- Before every optional reply the actual receive either rejects without a callback, or has a finite source prefix ending at its own exact positional material. -/
theorem plan (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (sendOrigin receiveOrigin : RatchetChain) (entry : ConcreteRatchetKernel) (target : U64) (context : Context)
    (positioned : RawCtxPositionedOwner.Positioned source.crypto sendOrigin receiveOrigin entry) :
    RawCtxOwnerOracle.begin entry target context = .ReceiveRejected entry context ∨
    ∃ opened requests,
      Prefix (RawCtxSourceHkdf.response source.crypto) (RawCtxOwnerOracle.begin entry target context)
        (.ReceiveOpenRequested opened) requests ∧
      opened.entry = entry ∧ opened.context = context ∧ opened.sequence = .ok target ∧ 0 < target.val ∧ requests.length ≤ 51 ∧
      opened.material = .ok (.Some (Ratchet.msgKeyAt (RawCtxPositionedOwner.crypto source.crypto) receiveOrigin (target.val - 1))) := by
  obtain ⟨sent, received, refined, _⟩ := positioned
  have reject (actual : begin_receive entry target context = .ok (.ReceiveRejected entry context)) :
      RawCtxOwnerOracle.begin entry target context = .ReceiveRejected entry context :=
    RustM.ok.inj ((RawCtxOwnerOracle.begin_exact entry target context).symm.trans actual)
  by_cases positive : 0 < target.val
  · cases stored : List.lookup (target.val - 1) received.skipped with
    | some material =>
      obtain ⟨opened, began, ready⟩ := begin_receive_cached_refines (RawCtxPositionedOwner.crypto source.crypto)
        receiveOrigin sent received entry context target (target.val - 1) material refined (by omega) stored
      have selected := ready.material_exact (RawCtxPositionedOwner.crypto source.crypto)
        receiveOrigin sent received (target.val - 1) material opened
      have atPosition : material = Ratchet.msgKeyAt (RawCtxPositionedOwner.crypto source.crypto) receiveOrigin (target.val - 1) :=
        refined.receiveControl.keys _ (control.mem_of_lookup_eq_some stored)
      rw [atPosition] at selected
      have actual : RawCtxOwnerOracle.begin entry target context = .ReceiveOpenRequested opened :=
        RustM.ok.inj ((RawCtxOwnerOracle.begin_exact entry target context).symm.trans began)
      have scope := RawCtxOwnerProvenance.oracle_begin_scope entry target context
      rw [actual] at scope
      have saved := RawCtxOwnerOracle.begin_entry entry target context
      rw [actual] at saved
      exact Or.inr ⟨opened, [], actual ▸ Prefix.refl _, saved, scope.2, scope.1, positive, by simp, selected⟩
    | none =>
      by_cases past : target.val ≤ received.n
      · exact Or.inl (reject (refined.begin_receive_replay (RawCtxPositionedOwner.crypto source.crypto)
          receiveOrigin sent received entry target context past positive stored))
      · by_cases capacity : entry.refined.control.receive_cache.len.val + (target.val - received.n - 1) ≤ 50
        · obtain ⟨pending, began, admitted⟩ := refined.begin_receive_future (RawCtxPositionedOwner.crypto source.crypto)
            receiveOrigin sent received entry context target (by omega) capacity
          obtain ⟨opened, trace, ready⟩ := RawCtxMaterialPositions.future_positioned_prefix
            (RawCtxPositionedOwner.crypto source.crypto) (RawCtxSourceHkdf.response source.crypto)
            receiveOrigin sent received entry context target (target.val - received.n) 0 pending
            (by simpa only [Nat.sub_zero] using admitted.remaining) admitted
          have selected := ready.material_exact (RawCtxPositionedOwner.crypto source.crypto)
            receiveOrigin sent received entry context target opened
          rw [refined.receiveControl.chain, Ratchet.msgKeyAt_chainAt,
            show received.n + (target.val - received.n - 1) = target.val - 1 by omega] at selected
          have actual : RawCtxOwnerOracle.begin entry target context = .ReceiveKdfRequested pending :=
            RustM.ok.inj ((RawCtxOwnerOracle.begin_exact entry target context).symm.trans began)
          have sourceTrace : Prefix (RawCtxSourceHkdf.response source.crypto) (RawCtxOwnerOracle.begin entry target context)
              (.ReceiveOpenRequested opened) _ := actual ▸ trace
          have scope := prefix_scope _ target context sourceTrace (RawCtxOwnerProvenance.oracle_begin_scope entry target context)
          obtain ⟨transaction, saved, _context, _prepared, _facts⟩ := ready
          refine Or.inr ⟨opened, _, sourceTrace, saved, scope.2, scope.1, positive, ?_, selected⟩
          rw [RawCtxMaterialPositions.positionedRequests_length]
          omega
        · exact Or.inl (reject (refined.begin_receive_capacity_rejected (RawCtxPositionedOwner.crypto source.crypto)
            receiveOrigin sent received entry target context (by omega) (by omega)))
  · have zero : target = 0#u64 := UScalar.eq_of_val_eq (by simpa using Nat.eq_zero_of_not_pos positive)
    subst target
    exact Or.inl (reject (refined.begin_receive_zero (RawCtxPositionedOwner.crypto source.crypto)
      receiveOrigin sent received entry context))


/-- Any supported receive either rejects before opening or reaches its exact positional material after the full actual stateful KDF prefix. The returned option may still be absent. -/
theorem supported (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (impl : QueryImpl (RawCtxOwnerOracle.ReceiveSpec Context Plaintext) (StateT S ProbComp))
    (kdf : ∀ request before reply after, (reply, after) ∈ support ((impl (.inl request)).run before) →
      reply = RawCtxSourceHkdf.response source.crypto request)
    (sendOrigin receiveOrigin : RatchetChain) (entry : ConcreteRatchetKernel) (target : U64) (context : Context)
    (positioned : RawCtxPositionedOwner.Positioned source.crypto sendOrigin receiveOrigin entry)
    (before : S) (result : (ConcreteRatchetKernel × core.option.Option Plaintext) × S)
    (actual : result ∈ support ((simulateQ impl (RawCtxOwnerOracle.receive entry target context)).run before)) :
    (result = ((entry, .None), before)) ∨
    ∃ opened requests middle reply,
      KdfPath impl before middle requests ∧ requests.length ≤ 51 ∧
      opened.entry = entry ∧ opened.context = context ∧ opened.sequence = .ok target ∧ 0 < target.val ∧
      opened.material = .ok (.Some (Ratchet.msgKeyAt (RawCtxPositionedOwner.crypto source.crypto) receiveOrigin (target.val - 1))) ∧
      (reply, result.2) ∈ support ((impl (.inr opened)).run middle) ∧ result.1 = RawCtxOwnerOracle.finish opened reply := by
  rcases plan source sendOrigin receiveOrigin entry target context positioned with rejected | ⟨opened, requests, trace, saved, contextEq, sequence, positive, count, material⟩
  · simp only [RawCtxOwnerOracle.receive, rejected, RawCtxOwnerOracle.program,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at actual
    exact Or.inl actual
  · obtain ⟨middle, path, continued⟩ := prefix_cut _ impl kdf trace before result actual
    simp only [RawCtxOwnerOracle.program, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, simulateQ_pure, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at continued
    obtain ⟨⟨reply, after⟩, called, same⟩ := continued
    cases same
    exact Or.inr ⟨opened, requests, middle, reply, path, count, saved, contextEq, sequence, positive, material, called, rfl⟩


open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Origin receiveInput)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReads (isBeacon)
open RawCtxSourceChainHandles
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {I KemSK Reader Response P E R : Type} {base : OracleSpec I}

/-- A literal supported current receive supplies its same actual birth and target material internally, retaining the complete source KDF states and the original optional opening reply before finish. -/
theorem current_receive (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (views : AdapterPublicWrapperStorage.Views)
    (shadow : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State)
    (objects : RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R)
    (recorded : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.RecordedObjects setup.source views shadow objects)
    (owner : RegistrationNativePlatformPublicAdapterLiveDisclosure.RecordOwner) (entry : ConcreteRatchetKernel)
    (selected : RegistrationNativePlatformPublicAdapterLiveDisclosure.kernel views owner objects = some entry)
    (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (before : RegistrationNativePlatformOrdinarySourceJournal.State × P)
    (result : (ConcreteRatchetKernel × core.option.Option RawCtxWholeOwner.Decrypted) ×
      (RegistrationNativePlatformOrdinarySourceJournal.State × P))
    (actual : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
      (RawCtxOwnerOracle.receive entry target context)).run before)) :
    (result = ((entry, .None), before)) ∨
    ∃ origin opened requests middle reply,
      shadow.roots owner = some origin ∧
      KdfPath (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
        before middle requests ∧ requests.length ≤ 51 ∧
      opened.entry = entry ∧ opened.context = context ∧ opened.sequence = .ok target ∧ 0 < target.val ∧
      opened.material = .ok (.Some (materialOf setup.source id (receiveInput (isBeacon origin.birth) origin (target.val - 1)))) ∧
      (reply, result.2) ∈ support
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
          (.inr opened)).run middle) ∧ result.1 = RawCtxOwnerOracle.finish opened reply := by
  obtain ⟨origin, root, positioned⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded.lookup
    setup.source views shadow objects recorded owner entry selected
  have resultCut := supported setup.source
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend.receiveNative setup codec reserve).flattenStateT
    (fun request before reply after called => RegistrationNativePlatformPublicAdapterLiveDisclosureLineagePositions.current_kdf
      setup codec reserve request before after reply called)
    _ _ entry target context positioned before result actual
  rcases resultCut with rejected | ⟨opened, requests, middle, reply, path, count, saved, contextEq, sequence, positive, materialAt, called, finished⟩
  · exact Or.inl rejected
  · have origins : (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth.origins setup.source origin.birth).2 =
        chainOf setup.source id (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.birthReceive origin) := by
      rcases origin with ⟨ordinal, birth⟩
      cases birth <;> rfl
    have atPosition := RawCtxSourceLineagePositions.material_position setup.source id
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReify.birthReceive origin) (target.val - 1)
    rw [← origins] at atPosition
    rw [← atPosition] at materialAt
    exact Or.inr ⟨origin, opened, requests, middle, reply, root, path, count, saved, contextEq, sequence, positive, materialAt, called, finished⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.prefix_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.prefix_cut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.plan

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.current_receive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageReceiveReceipt.current_receive
