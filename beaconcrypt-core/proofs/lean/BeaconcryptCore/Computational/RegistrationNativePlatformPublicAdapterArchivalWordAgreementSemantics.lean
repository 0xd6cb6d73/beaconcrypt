-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordEntry
/-! The operational agreement coupling is indexed by the current evaluated source phase and exact provider state. Its premise is a local typed query/reply coupling at evaluated word queries, not a whole-source equation. In particular root inputs are evaluated before the actual source service sees them; arbitrary root requests are never silently normalized by a global interpreter law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordAgreement (Frame Spec evaluate advance evalQuery evalReply zero)
variable {A S : Type}

private theorem map_rust {X Y : Type} (function : X → Y) (result : RustM X) :
    function <$> result = (match result with | .ok value => .ok (function value) | .fail error => .fail error | .div => .div) := rfl

def output (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A) (result : RustM Frame × S) :
    RustM agreement.AgreementEffect × A := (evaluate candidate <$> result.1, project result.2)

def QueryCoupling (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) : Prop :=
  ∀ selected before, (fun result => (evalReply candidate selected result.1, project result.2)) <$>
    (symbolic selected).run before = (actual (evalQuery candidate selected)).run (project before)

private theorem same_call {Reply : Type} (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp))
    (actualCall : OracleComp RegistrationAgreementExecutor.Spec Reply) (symbolicCall : OracleComp Spec Reply)
    (actualResume symbolicResume : Reply → RustM agreement.AgreementEffect) (word : Word) (before : S)
    (called : (fun result => (result.1, project result.2)) <$> (simulateQ symbolic symbolicCall).run before =
      (simulateQ actual actualCall).run (project before))
    (resumed : ∀ reply, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
      (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> symbolicResume reply = actualResume reply) :
    output candidate project <$> (simulateQ symbolic (symbolicCall >>= fun reply => pure (advance word (symbolicResume reply)))).run before =
      (simulateQ actual (actualCall >>= fun reply => pure (actualResume reply))).run (project before) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind, map_pure]
  rw [← called, bind_map_left]
  apply bind_congr
  intro reply
  simp only [output, advance, Functor.map_map]
  change pure (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
    (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> symbolicResume reply.1, project reply.2) =
      pure (actualResume reply.1, project reply.2)
  rw [resumed]

/-- At an actual evaluated pending-root phase, the local provider coupling keeps the original source request and complete poststate before the root continuation clears private input. -/
theorem root_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.RootKdfPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.RootKdf pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.RootKdf pending, word⟩))).run (project before) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step, evaluate,
    RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase, RegistrationAgreementExecutor.step,
    RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.request_pending]
  cases requested : pending.request <;> simp only [map_rust,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith, RegistrationAgreementExecutor.continueWith,
    simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_pure,
    RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.resume_pending]
  all_goals try rfl
  rename_i request
  have same := coupled (.root {request with input := RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace request.input zero}, word) before
  dsimp only [evalQuery, evalReply] at same
  rw [RegistrationNativePlatformPublicAdapterArchivalCandidateSuffix.replace_replace] at same
  rw [← same, bind_map_left, map_bind]
  apply bind_congr
  intro result
  simp only [map_pure, output, advance, Functor.map_map]
  change pure (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
    (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> pending.resume result.1, project result.2) =
      pure (pending.resume result.1, project result.2)
  rw [RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.root_resume]

/-- All four actual DH calls keep their literal operands and complete provider state under the evaluated-phase coupling. -/
theorem dh_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.DhPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Dh pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.Dh pending, word⟩))).run (project before) := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    RegistrationNativePlatformPublicAdapterArchivalCandidateFrame.dh_request_frame]
  cases requested : pending.request <;> simp only [RegistrationAgreementExecutor.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals try rfl
  rename_i request
  apply same_call candidate project actual symbolic _ _ _ _ word before
  · have same := coupled (.dh request, word) before
    dsimp only [evalQuery, evalReply] at same
    simpa only [simulateQ_spec_query, id_eq, Spec, RegistrationAgreementExecutor.Spec] using same
  · exact fun reply => RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.dh_resume pending.state _ _ pending.position reply

private theorem public_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.PublicConversionPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.ConvertPublic pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.ConvertPublic pending, word⟩))).run (project before) := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).1]
  cases requested : pending.public_key <;> simp only [RegistrationAgreementExecutor.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals try rfl
  rename_i key
  apply same_call candidate project actual symbolic _ _ _ _ word before
  · have same := coupled (.convertPublic key, word) before
    dsimp only [evalQuery, evalReply] at same
    simpa only [simulateQ_spec_query, id_eq, Spec, RegistrationAgreementExecutor.Spec] using same
  · exact fun reply => RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.public_resume pending.state _ _ reply

private theorem secret_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.SecretConversionPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.ConvertSecret pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.ConvertSecret pending, word⟩))).run (project before) := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.1]
  cases requested : pending.secret_role <;> simp only [RegistrationAgreementExecutor.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals try rfl
  rename_i role
  apply same_call candidate project actual symbolic _ _ _ _ word before
  · have same := coupled (.convertSecret role, word) before
    dsimp only [evalQuery, evalReply] at same
    simpa only [simulateQ_spec_query, id_eq, Spec, RegistrationAgreementExecutor.Spec] using same
  · exact fun reply => RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.secret_resume pending.state _ _ reply

private theorem ephemeral_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.EphemeralPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.GenerateEphemeral pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.GenerateEphemeral pending, word⟩))).run (project before) := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.2.1]
  cases requested : pending.role <;> simp only [RegistrationAgreementExecutor.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals try rfl
  rename_i role
  apply same_call candidate project actual symbolic _ _ _ _ word before
  · have same := coupled (.generate role, word) before
    dsimp only [evalQuery, evalReply] at same
    simpa only [simulateQ_spec_query, id_eq, Spec, RegistrationAgreementExecutor.Spec] using same
  · exact fun reply => RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.ephemeral_resume pending.state _ _ reply

private theorem encapsulation_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.EncapsulationPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Encapsulate pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.Encapsulate pending, word⟩))).run (project before) := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.2.2.1]
  cases requested : pending.public_key <;> simp only [RegistrationAgreementExecutor.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals try rfl
  rename_i key
  have same := coupled (.encapsulate key, word) before
  dsimp only [evalQuery, evalReply] at same
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_bind]
  rw [← same, bind_map_left]
  apply bind_congr
  rintro ⟨reply, after⟩
  cases reply <;> simp only [simulateQ_pure, StateT.run_pure, map_pure, output, advance, Functor.map_map]
  all_goals simp only [agreement.EncapsulationPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
  all_goals rfl

private theorem decapsulation_step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (pending : agreement.DecapsulationPending) (word : Word) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step ⟨.Decapsulate pending, word⟩)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate ⟨.Decapsulate pending, word⟩))).run (project before) := by
  simp only [evaluate, RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase,
    RegistrationAgreementExecutor.step, RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step,
    (RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.getter_frames pending.state _).2.2.2.2]
  cases requested : pending.ciphertext <;> simp only [RegistrationAgreementExecutor.continueWith,
    RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith]
  all_goals try rfl
  rename_i ciphertext
  have same := coupled (.decapsulate ciphertext, word) before
  dsimp only [evalQuery, evalReply] at same
  simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_bind]
  rw [← same, bind_map_left]
  apply bind_congr
  rintro ⟨reply, after⟩
  cases reply <;> simp only [simulateQ_pure, StateT.run_pure, map_pure, output, advance, Functor.map_map]
  all_goals simp only [agreement.DecapsulationPending.resume, BeaconcryptCore.Refinement.KeyAgreement.rejection_refines]
  all_goals rfl

/-- Every actual controller step preserves its evaluated source phase and complete provider poststate under the local typed primitive coupling. -/
theorem step (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (frame : Frame) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.step frame)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.step (evaluate candidate frame))).run (project before) := by
  rcases frame with ⟨phase, word⟩
  cases phase <;> first
    | exact root_step candidate project actual symbolic coupled _ word before
    | exact dh_step candidate project actual symbolic coupled _ word before
    | exact public_step candidate project actual symbolic coupled _ word before
    | exact secret_step candidate project actual symbolic coupled _ word before
    | exact ephemeral_step candidate project actual symbolic coupled _ word before
    | exact encapsulation_step candidate project actual symbolic coupled _ word before
    | exact decapsulation_step candidate project actual symbolic coupled _ word before
    | rfl

/-- The finite operational driver preserves the entire actual source phase and provider state on every fuel boundary, including failed, divergent and rejected replies. -/
theorem drive (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (fuel : Nat) (frame : Frame) (before : S) :
    output candidate project <$> (simulateQ symbolic (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel frame)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.drive fuel (evaluate candidate frame))).run (project before) := by
  induction fuel generalizing frame before with
  | zero => rfl
  | succ fuel ih =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive, RegistrationAgreementExecutor.drive,
      simulateQ_bind, StateT.run_bind, map_bind]
    rw [← step candidate project actual symbolic coupled frame before, bind_map_left]
    apply bind_congr
    rintro ⟨result, after⟩
    cases result with
    | fail error | div => rfl
    | ok next => exact ih next after

private theorem admission (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (fuel : Nat) (result : RustM agreement.AgreementEffect) (word : Word) (before : S)
    (same : RegistrationNativePlatformPublicAdapterArchivalCandidateProgress.phase
      (PqxdhRootTableInitialization.rootArray (word.eval candidate)) <$> result = result) :
    output candidate project <$> (simulateQ symbolic
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.continueWith (advance word result)
        (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel))).run before =
      (simulateQ actual (RegistrationAgreementExecutor.continueWith result (RegistrationAgreementExecutor.drive fuel))).run (project before) := by
  cases result with
  | fail error | div => rfl
  | ok phase =>
    have evaluated : evaluate candidate ⟨phase, word⟩ = phase := RustM.ok.inj same
    change output candidate project <$> (simulateQ symbolic
      (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.drive fuel ⟨phase, word⟩)).run before = _
    simpa only [evaluated, RegistrationAgreementExecutor.continueWith] using drive candidate project actual symbolic coupled fuel ⟨phase, word⟩ before

/-- Complete actual Server admission and all nine driver steps retain the exact operational provider state under locally coupled primitives. -/
theorem server (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit) (before : S) :
    output candidate project <$> (simulateQ symbolic
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server control status authenticated)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.server control status authenticated)).run (project before) :=
  admission candidate project actual symbolic coupled 9 _ RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.server_initial candidate control status authenticated)

/-- Complete actual Beacon identity/pin admission and all nine driver steps retain the exact operational provider state under the same local coupling. -/
theorem beacon (candidate : PqxdhKemIndCca.MlKemSharedSecret) (project : S → A)
    (actual : QueryImpl RegistrationAgreementExecutor.Spec (StateT A ProbComp))
    (symbolic : QueryImpl Spec (StateT S ProbComp)) (coupled : QueryCoupling candidate project actual symbolic)
    (authenticated : registration.AuthenticatedResponse) (before : S) :
    output candidate project <$> (simulateQ symbolic
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run before =
      (simulateQ actual (RegistrationAgreementExecutor.beacon authenticated)).run (project before) :=
  admission candidate project actual symbolic coupled 9 _ RegistrationNativePlatformPublicAdapterArchivalWordEntry.initial before
    (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon_initial candidate authenticated)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.root_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.root_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.dh_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.dh_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.drive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.drive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics.beacon

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordAgreementSemantics
