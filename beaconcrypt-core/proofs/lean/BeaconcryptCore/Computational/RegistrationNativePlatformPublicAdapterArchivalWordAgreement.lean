-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCandidateProgress
import BeaconcryptCore.Computational.RegistrationNativeSecretWord
/-! An executable agreement driver carries an opaque KEM Word rather than candidate bytes. All actual extracted getters/resumptions remain literal, evaluated with a zero transient slot; only KEM replies and the root request carry the symbolic word. No candidate is an argument to step or drive. Source correspondence is established by the separate local phase equations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement
open RegistrationNativeSecretWord (Word)
@[local simp] private theorem map_rust {A B : Type} (f : A → B) (r : RustM A) :
    f <$> r = (match r with | .ok a => .ok (f a) | .fail e => .fail e | .div => .div) := rfl

open RegistrationNativePlatformPublicAdapterArchivalCandidateFrame (setKem)
abbrev Request := RegistrationAgreementExecutor.Request × Word

def Spec : OracleSpec Request := fun selected => match selected.1 with
  | .encapsulate _ => core.option.Option (Array Std.U8 1088#usize × Word)
  | .decapsulate _ => core.option.Option Word
  | query => RegistrationAgreementExecutor.Spec.Range query

structure Frame where
  skeleton : agreement.AgreementEffect
  word : Word

def zero : Array Std.U8 32#usize := Array.repeat 32#usize 0#u8

def evaluate (candidate : PqxdhKemIndCca.MlKemSharedSecret) (frame : Frame) : agreement.AgreementEffect :=
  RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
    (PqxdhRootTableInitialization.rootArray (frame.word.eval candidate)) frame.skeleton

def advance (word : Word) (result : RustM agreement.AgreementEffect) : RustM Frame :=
  (fun skeleton => (⟨skeleton, word⟩ : Frame)) <$> result

def continueWith {Value : Type} (result : RustM Value) (next : Value → OracleComp Spec (RustM Frame)) :
    OracleComp Spec (RustM Frame) := match result with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok value => next value

def step (frame : Frame) : OracleComp Spec (RustM Frame) := match frame.skeleton with
  | .ConvertPublic original =>
    let pending : agreement.PublicConversionPending := ⟨setKem original.state zero⟩
    continueWith pending.public_key fun request => do
      let reply ← Spec.query (.convertPublic request, frame.word)
      pure (advance frame.word (pending.resume reply))
  | .ConvertSecret original =>
    let pending : agreement.SecretConversionPending := ⟨setKem original.state zero⟩
    continueWith pending.secret_role fun request => do
      let reply ← Spec.query (.convertSecret request, frame.word)
      pure (advance frame.word (pending.resume reply))
  | .GenerateEphemeral original =>
    let pending : agreement.EphemeralPending := ⟨setKem original.state zero⟩
    continueWith pending.role fun request => do
      let reply ← Spec.query (.generate request, frame.word)
      pure (advance frame.word (pending.resume reply))
  | .Encapsulate original =>
    let pending : agreement.EncapsulationPending := ⟨setKem original.state zero⟩
    continueWith pending.public_key fun request => do
      let reply ← Spec.query (.encapsulate request, frame.word)
      match reply with
      | .None => pure (advance frame.word (pending.resume .None))
      | .Some (ciphertext, word) => pure (advance word (pending.resume (.Some (ciphertext, zero))))
  | .Decapsulate original =>
    let pending : agreement.DecapsulationPending := ⟨setKem original.state zero⟩
    continueWith pending.ciphertext fun request => do
      let reply ← Spec.query (.decapsulate request, frame.word)
      match reply with
      | .None => pure (advance frame.word (pending.resume .None))
      | .Some word => pure (advance word (pending.resume (.Some zero)))
  | .Dh original =>
    let pending : agreement.DhPending := ⟨setKem original.state zero, original.position⟩
    continueWith pending.request fun request => do
      let reply ← Spec.query (.dh request, frame.word)
      pure (advance frame.word (pending.resume reply))
  | .RootKdf original =>
    let pending := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.pending original zero
    continueWith pending.request fun request => do
      let reply ← Spec.query (.root request, frame.word)
      pure (advance frame.word (pending.resume reply))
  | .Rejected _ | .ServerComplete _ | .BeaconComplete _ => pure (.ok frame)

def drive : Nat → Frame → OracleComp Spec (RustM Frame)
  | 0, frame => pure (.ok frame)
  | fuel + 1, frame => do
    let next ← step frame
    continueWith next (drive fuel)

def evalQuery (candidate : PqxdhKemIndCca.MlKemSharedSecret) (selected : Request) : RegistrationAgreementExecutor.Request :=
  match selected.1 with
  | .root request => .root {request with input := (RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace request.input (PqxdhRootTableInitialization.rootArray (selected.2.eval candidate)))}
  | other => other

def evalReply (candidate : PqxdhKemIndCca.MlKemSharedSecret) (selected : Request) : Spec.Range selected →
    RegistrationAgreementExecutor.Spec.Range (evalQuery candidate selected) := by
  rcases selected with ⟨query, word⟩
  cases query with
  | encapsulate key => exact fun reply => match reply with
    | .None => .None
    | .Some (ciphertext, value) => .Some (ciphertext, PqxdhRootTableInitialization.rootArray (value.eval candidate))
  | decapsulate ciphertext => exact fun reply => match reply with
    | .None => .None
    | .Some value => .Some (PqxdhRootTableInitialization.rootArray (value.eval candidate))
  | convertPublic key | convertSecret role | generate role | dh request | root request => exact id

def realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) : QueryImpl RegistrationAgreementExecutor.Spec
    (StateT Word (OracleComp Spec)) := fun query marker => match query with
  | .encapsulate key => (fun reply => match reply with
      | .None => (.None, marker)
      | .Some (ciphertext, word) => (.Some (ciphertext, PqxdhRootTableInitialization.rootArray (word.eval candidate)), word)) <$>
        (Spec.query (.encapsulate key, marker))
  | .decapsulate ciphertext => (fun reply => match reply with
      | .None => (.None, marker)
      | .Some word => (.Some (PqxdhRootTableInitialization.rootArray (word.eval candidate)), word)) <$>
        (Spec.query (.decapsulate ciphertext, marker))
  | .root request => (fun reply => (reply, marker)) <$>
      (Spec.query (.root {request with input := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace request.input zero}, marker))
  | .convertPublic key => (fun reply => (reply, marker)) <$> (Spec.query (.convertPublic key, marker))
  | .convertSecret role => (fun reply => (reply, marker)) <$> (Spec.query (.convertSecret role, marker))
  | .generate role => (fun reply => (reply, marker)) <$> (Spec.query (.generate role, marker))
  | .dh request => (fun reply => (reply, marker)) <$> (Spec.query (.dh request, marker))

def observe (result : RustM agreement.AgreementEffect × Word) : RustM (agreement.AgreementEffect × Word) :=
  (fun phase => (phase, result.2)) <$> result.1

def outcome (candidate : PqxdhKemIndCca.MlKemSharedSecret) (result : RustM Frame) : RustM (agreement.AgreementEffect × Word) :=
  (fun frame => (evaluate candidate frame, frame.word)) <$> result

private theorem outcome_advance (candidate : PqxdhKemIndCca.MlKemSharedSecret) (word : Word)
    (result : RustM agreement.AgreementEffect) :
    outcome candidate (advance word result) =
      observe (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
        (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> result, word) := by
  cases result <;> rfl

private theorem same_call {Reply : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret) (word : Word)
    (actualCall : OracleComp RegistrationAgreementExecutor.Spec Reply) (symbolicCall : OracleComp Spec Reply)
    (called : (simulateQ (realize candidate) actualCall).run word = (fun reply => (reply, word)) <$> symbolicCall)
    (actualResume symbolicResume : Reply → RustM agreement.AgreementEffect)
    (resumed : ∀ reply, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
      (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> symbolicResume reply = actualResume reply) :
    observe <$> (simulateQ (realize candidate) (actualCall >>= fun reply => pure (actualResume reply))).run word =
      outcome candidate <$> (symbolicCall >>= fun reply => pure (advance word (symbolicResume reply))) := by
  simp only [simulateQ_bind, StateT.run_bind, called, bind_map_left, simulateQ_pure, StateT.run_pure,
    map_bind, map_pure, outcome_advance, resumed]

/-- Realizing an actual root step keeps its entire literal registration continuation and changes only the opaque input suffix. -/
theorem root_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.RootKdfPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.RootKdf pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.RootKdf pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.request_pending]
  cases requested : pending.request <;> simp only [map_rust, RegistrationAgreementExecutor.continueWith, continueWith,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_pure]
  all_goals first | rfl | simp only [StateT.run, realize, map_bind, map_pure]
  rw [RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_replace, bind_map_left]
  simp only [outcome_advance, RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.resume_pending,
    RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.root_resume]
  rfl


/-- The executable opaque-word driver retains all four actual DH requests, failures and root-admission continuations. -/
theorem dh_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.DhPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.Dh pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.Dh pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.dh_request_frame]
  cases requested : pending.request <;> simp only [RegistrationAgreementExecutor.continueWith, continueWith]
  all_goals first | rfl | apply same_call
  · simp only [simulateQ_spec_query, StateT.run, realize]
  · exact fun reply => RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.dh_resume pending.state _ _ pending.position reply

private theorem public_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.PublicConversionPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.ConvertPublic pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.ConvertPublic pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).1]
  cases requested : pending.public_key <;> simp only [RegistrationAgreementExecutor.continueWith, continueWith]
  all_goals first | rfl | apply same_call
  all_goals first
    | exact RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.public_resume pending.state _ _
    | simp only [simulateQ_spec_query, StateT.run, realize]

private theorem secret_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.SecretConversionPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.ConvertSecret pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.ConvertSecret pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.1]
  cases requested : pending.secret_role <;> simp only [RegistrationAgreementExecutor.continueWith, continueWith]
  all_goals first | rfl | apply same_call
  all_goals first
    | exact RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.secret_resume pending.state _ _
    | simp only [simulateQ_spec_query, StateT.run, realize]

private theorem ephemeral_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.EphemeralPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.GenerateEphemeral pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.GenerateEphemeral pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.2.1]
  cases requested : pending.role <;> simp only [RegistrationAgreementExecutor.continueWith, continueWith]
  all_goals first | rfl | apply same_call
  all_goals first
    | exact RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.ephemeral_resume pending.state _ _
    | simp only [simulateQ_spec_query, StateT.run, realize]

private theorem encapsulation_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.EncapsulationPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.Encapsulate pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.Encapsulate pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.2.2.1]
  cases requested : pending.public_key <;> simp only [RegistrationAgreementExecutor.continueWith, continueWith,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
  all_goals first | rfl | simp only [StateT.run, realize, bind_map_left]
  congr 1
  funext reply
  cases reply <;> first | rfl | simp only [map_pure, outcome_advance]
  simp only [agreement.EncapsulationPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
  rfl

private theorem decapsulation_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (pending : agreement.DecapsulationPending) (word : Word) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate ⟨.Decapsulate pending, word⟩))).run word) =
      outcome candidate <$> step ⟨.Decapsulate pending, word⟩ := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.2.2.2]
  cases requested : pending.ciphertext <;> simp only [RegistrationAgreementExecutor.continueWith, continueWith,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
  all_goals first | rfl | simp only [StateT.run, realize, bind_map_left]
  congr 1
  funext reply
  cases reply <;> first | rfl | simp only [map_pure, outcome_advance]
  simp only [agreement.DecapsulationPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
  rfl

/-- Every actual agreement step is the evaluation of the candidate-free executable controller, including failed getters and optional replies. -/
theorem step_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (frame : Frame) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.step (evaluate candidate frame))).run frame.word) =
      outcome candidate <$> step frame := by
  rcases frame with ⟨skeleton, word⟩
  cases skeleton <;> first
    | exact root_step candidate _ word
    | exact dh_step candidate _ word
    | exact public_step candidate _ word
    | exact secret_step candidate _ word
    | exact ephemeral_step candidate _ word
    | exact encapsulation_step candidate _ word
    | exact decapsulation_step candidate _ word
    | rfl

private def resumeActual (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (next : agreement.AgreementEffect → OracleComp RegistrationAgreementExecutor.Spec (RustM agreement.AgreementEffect)) :
    RustM (agreement.AgreementEffect × Word) → OracleComp Spec (RustM (agreement.AgreementEffect × Word))
  | .ok (phase, word) => observe <$> (simulateQ (realize candidate) (next phase)).run word
  | .fail error => pure (.fail error)
  | .div => pure .div

private theorem continue_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (next : agreement.AgreementEffect → OracleComp RegistrationAgreementExecutor.Spec (RustM agreement.AgreementEffect))
    (result : RustM agreement.AgreementEffect) (word : Word) :
    observe <$> (simulateQ (realize candidate) (RegistrationAgreementExecutor.continueWith result next)).run word =
      resumeActual candidate next (observe (result, word)) := by
  cases result <;> rfl

/-- The complete finite actual agreement driver evaluates the same executable opaque-word skeleton for every fuel boundary and every reply path. -/
theorem drive_realize (candidate : PqxdhKemIndCca.MlKemSharedSecret) (fuel : Nat) (frame : Frame) :
    observe <$> ((simulateQ (realize candidate)
      (RegistrationAgreementExecutor.drive fuel (evaluate candidate frame))).run frame.word) =
      outcome candidate <$> drive fuel frame := by
  induction fuel generalizing frame with
  | zero => rfl
  | succ fuel ih =>
    simp only [drive, RegistrationAgreementExecutor.drive, simulateQ_bind, StateT.run_bind, map_bind,
      continue_realize]
    rw [← bind_map_left observe, step_realize, bind_map_left]
    congr 1
    funext result
    cases result <;> first | rfl | exact ih _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.root_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.dh_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.dh_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step_realize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive_realize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive_realize
