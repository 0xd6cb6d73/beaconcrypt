-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess
/-! Every actual typed Accept outcome preserves its retained list or appends exactly one binding with the successful returned handle. Rust failures, divergence and refusal remain in the source run. This source controller shape assumes neither pending-root presence nor input/root injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (State Binding step)
open RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess (interpretation agreementAfter)
variable {n : Nat} {KemSK E S A : Type} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

def Shape (before after : State) (result : RustM (Option Nat)) : Prop :=
  after.retained = before.retained ∨ ∃ binding : Binding,
    after.retained = before.retained ++ [binding] ∧ result = .ok (some binding.handle)

def Retains : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inr (.retain _)) => True
  | _ => False

instance : DecidablePred (Retains (n := n) (source := source) (E := E) (KemSK := KemSK)) := fun query => by
  rcases query with (native | current) | kernel | hash
  · exact isFalse (fun impossible => impossible)
  · cases current <;> dsimp only [Retains] <;> infer_instance
  · exact isFalse (fun impossible => impossible)
  · exact isFalse (fun impossible => impossible)

private theorem step_retained
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (excluded : ¬ Retains (KemSK := KemSK) query)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query) (before : State) :
    (step query reply before).retained = before.retained := by
  rcases query with (native | current) | kernel | hash
  · rfl
  · cases current <;> try rfl
    case retain accepted => exact (excluded True.intro).elim
    case authenticate pin packet =>
      cases reply with
      | fail error | div => rfl
      | ok response => rcases response with ⟨events, decision⟩; cases decision <;> rfl
  · cases kernel <;> rfl
  · rfl

private theorem retain_shape (accepted : agreement.ServerAgreement) (reply : RustM (Option Nat)) (before : State) :
    Shape before (step (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl (.inr (.retain accepted))) reply before) reply := by
  cases reply with
  | fail error | div => exact Or.inl rfl
  | ok optional =>
    cases optional with
    | none => exact Or.inl rfl
    | some handle =>
      cases contextEq : before.context with
      | none => simp only [Shape, step, contextEq]; exact Or.inl True.intro
      | some context =>
        cases pending : before.pending with
        | none => simp only [Shape, step, contextEq, pending]; exact Or.inl True.intro
        | some root =>
          refine Or.inr ⟨⟨context, root, accepted, handle⟩, ?_, rfl⟩
          simp only [step, contextEq, pending]

variable (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks)

private theorem quiet_supported
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (unchanged : ∀ reply receipts, step query reply receipts = receipts)
    (before after : S × State) (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service query).run before)) : after.2 = before.2 := by
  have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, after) supported).2
  exact recorded.trans (unchanged reply before.2)

private theorem agreement_frame
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec A)
    (before after : S × State) (result : A)
    (supported : (result, after) ∈ support ((simulateQ (interpretation checks service) work).run before)) :
    after.2.retained = before.2.retained := by
  induction work using OracleComp.inductionOn generalizing before after result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    change (reply, middle) ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
      (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)).run before) at called
    rw [RegistrationNativePlatformPublicAdapterArchivalWordRetainedSuccess.agreement_source] at called
    obtain ⟨actual, _reached, same⟩ := mem_support_map_peel _ _ called
    have changed : middle.2.retained = (agreementAfter query before.2).retained := congrArg (fun value => value.2.2.retained) same
    have unchanged : (agreementAfter query before.2).retained = before.2.retained := by
      rcases query with ⟨query, word⟩
      cases query <;> rfl
    exact (ih reply middle after result continued).trans (changed.trans unchanged)

private theorem begin_frame (authenticated : registration.AuthenticatedInit)
    (result : RustM Frame) (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)).run before)) :
    after.2.retained = before.2.retained := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split_ifs at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    have states : after = middle := congrArg Prod.snd continued
    rw [states, unchanged]
  · rw [← QueryImpl.simulateQ_compose] at continued
    exact (agreement_frame service checks _ middle after result continued).trans (congrArg State.retained unchanged)

private theorem finish_shape (entry : RustM Frame) (result : RustM (Option Nat)) (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord entry)).run before)) :
    Shape before.2 after.2 result := by
  cases entry with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Or.inl rfl
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Or.inl rfl
  | ok frame =>
    rcases frame with ⟨skeleton, word⟩
    cases skeleton
    all_goals try (solve | simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported; cases supported; exact Or.inl rfl)
    rename_i accepted
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
      RegistrationNativePlatformPublicAdapterArchivalWordServer.finish,
      RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] at supported
    have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
      (.inl (.inr (.retain accepted))) before (result, after) supported).2
    change after.2 = step (.inl (.inr (.retain accepted))) result before.2 at recorded
    rw [recorded]
    exact retain_shape accepted result before.2

private theorem begin_shape (authenticated : registration.AuthenticatedInit) (result : RustM (Option Nat)) (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated >>=
          RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord)).run before)) :
    Shape before.2 after.2 result := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨entry, middle⟩, called, continued⟩ := supported
  have history := begin_frame service checks authenticated entry before middle called
  have actual := finish_shape service entry result middle after continued
  simpa only [Shape, history] using actual

private theorem afterAuthentication_shape (authenticated : registration.AuthenticatedInit) (result : RustM (Option Nat))
    (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)).run before)) :
    Shape before.2 after.2 result := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨current, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current called
  split at continued
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
    have states : after = middle := congrArg Prod.snd continued
    exact Or.inl (by rw [states, unchanged])
  · simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at continued
    obtain ⟨⟨admitted, latest⟩, reserved, continued⟩ := continued
    have still := quiet_supported service (.inl (.inr .reserve)) (fun _ _ => rfl) middle latest admitted reserved
    cases admitted with
    | false =>
      simp only [Bool.false_eq_true, ite_false, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
      have states : after = latest := congrArg Prod.snd continued
      exact Or.inl (by rw [states, still, unchanged])
    | true =>
      have actual := begin_shape service checks authenticated result latest after continued
      simpa only [Shape, still, unchanged] using actual

private theorem afterPin_shape (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (result : RustM (Option Nat))
    (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)).run before)) :
    Shape before.2 after.2 result := by
  cases pin with
  | fail error =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Or.inl rfl
  | div =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact Or.inl rfl
  | ok optional =>
    cases optional with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact Or.inl rfl
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin,
        RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨checked, middle⟩, called, continued⟩ := supported
      have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service
        (.inl (.inr (.authenticate pin packet))) before (checked, middle) called).2
      have history : middle.2.retained = before.2.retained := by
        rw [recorded]
        cases checked with
        | fail error | div => rfl
        | ok response => rcases response with ⟨events, decision⟩; cases decision <;> rfl
      cases checked with
      | fail error =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
        have states : after = middle := congrArg Prod.snd continued
        exact Or.inl (by rw [states, history])
      | div =>
        simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
        have states : after = middle := congrArg Prod.snd continued
        exact Or.inl (by rw [states, history])
      | ok response =>
        rcases response with ⟨events, decision⟩
        cases decision
        all_goals try (solve
          | simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at continued
            exact Or.inl ((congrArg (fun value => value.2.2.retained) continued).trans history))
        rename_i authenticated
        have actual := afterAuthentication_shape service checks authenticated result middle after continued
        simpa only [Shape, history] using actual

private theorem accept_shape (packet : registration.InitPacket) (result : RustM (Option Nat))
    (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.accept checks packet)).run before)) :
    Shape before.2 after.2 result := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.accept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨pin, middle⟩, called, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inr .pin)) (fun _ _ => rfl) before middle pin called
  have actual := afterPin_shape service checks packet pin result middle after continued
  simpa only [Shape, unchanged] using actual

/-- Every complete actual typed Accept outcome preserves prior bindings or appends one binding whose handle is exactly its successful reply. No failed/refused/divergent outcome is discarded. -/
theorem typedAccept_shape (packet : registration.InitPacket) (result : RustM (Option Nat))
    (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    Shape before.2 after.2 result := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get,
    RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨unitReply, latest⟩, ⟨⟨current, middle⟩, read, wrote⟩, continued⟩ := supported
  have unchanged := quiet_supported service (.inl (.inl .get)) (fun _ _ => rfl) before middle current read
  have still := quiet_supported service (.inl (.inl (.put {current with parsedAccepts := current.parsedAccepts + 1})))
    (fun _ _ => rfl) middle latest unitReply wrote
  have actual := accept_shape service checks packet result latest after continued
  simpa only [Shape, still, unchanged] using actual

/-- Refusal, Rust failure and divergence create no retained binding, derived from the full source controller rather than an assumed failure frame. -/
theorem typedAccept_failure (packet : registration.InitPacket) (result : RustM (Option Nat))
    (failed : ¬ ∃ handle, result = .ok (some handle)) (before after : S × State)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
        (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before)) :
    after.2.retained = before.2.retained := by
  rcases typedAccept_shape service checks packet result before after supported with unchanged | ⟨binding, _history, returned⟩
  · exact unchanged
  · exact (failed ⟨binding.handle, returned⟩).elim

/-- Any actual callback whose constructed tree has no explicit retain query keeps every prior binding, even when it performs native/root/KEM effects or fails. This local zero-query fact can be derived from each concrete non-Accept compiler body. -/
theorem program_no_retain
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (bounded : work.IsQueryBoundP (Retains (KemSK := KemSK)) 0) (before after : S × State) (result : A)
    (supported : (result, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before)) :
    after.2.retained = before.2.retained := by
  induction work using OracleComp.inductionOn generalizing before after result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have excluded := bounded.1.resolve_right (Nat.not_lt_zero _)
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    have recorded := (RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before (reply, middle) called).2
    have changed : middle.2.retained = before.2.retained :=
      (congrArg State.retained recorded).trans (step_retained query excluded reply before.2)
    exact (ih reply (by simpa only [ite_eq_right excluded] using bounded.2 reply) middle after result continued).trans changed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_shape

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.typedAccept_failure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.program_no_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetainedShape.program_no_retain
