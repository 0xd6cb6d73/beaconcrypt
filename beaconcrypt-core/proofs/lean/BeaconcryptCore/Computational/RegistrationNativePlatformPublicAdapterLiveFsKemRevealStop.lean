-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeKemSelectedSource
import BeaconcryptCore.Computational.RegistrationNativeKemCandidateReservedProgram
import BeaconcryptCore.Computational.RegistrationNativeKemEarlyBudget

/-!  the existing selected-reveal router already stops only the selected handle. The real reserved pool and the stopped router agree on every non-selected reveal, so the zero-reveal certificate of the selected-first source law generalises to a zero-selected-reveal certificate. -/

open OracleComp OracleSpec CoreModels Aeneas
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop
open RegistrationNativeKemInterface (Spec source)
open RegistrationNativeKemGame (State stopped combine)
open RegistrationNativeKemReservation (reserved IsCreate)
open RegistrationNativeKemPoolSource (IsReveal project)
open PqxdhKemIndCca (MlKemScheme MlKem768PublicKey)
open PqxdhInitializerSecrecy (kemAmbientImpl)
variable {κ ι KemSK Auxiliary Result : Type} {ambient : OracleSpec κ} {base : OracleSpec ι}

/-- A reveal of exactly the selected creation index. -/
def IsSelectedReveal (selected : Nat) : (Spec ambient KemSK).Domain → Prop
  | .inr (.inl (.reveal index)) => index = selected
  | _ => False

instance (selected : Nat) : DecidablePred (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) :=
  fun query => by
    rcases query with query | (query | query)
    · exact inferInstanceAs (Decidable False)
    · cases query <;> simp only [IsSelectedReveal] <;> infer_instance
    · exact inferInstanceAs (Decidable False)

/-- Non-selected reveals: the stopped router answers with the reserved pair and the same history entry as the real pool. -/
theorem reveal_source (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (index : Nat) (before : State Auxiliary KemSK)
    (distinct : index ≠ selected) :
    Prod.map id (project pairs) <$>
      (((stopped baseImpl kem other selected pairs (.inr (.inl (.reveal index)))).run).run before) =
    (fun result => (some result.1, result.2)) <$>
      (reserved baseImpl kem other pairs (.inr (.inl (.reveal index)))).run (project pairs before) := by
  cases found : (pairs.take before.2.created)[index]? with
  | none =>
    simp [stopped, combine, PqxdhDynamicKemRouter.source, reserved, source, PqxdhLiveKemBirth.poolImpl,
      project, PqxdhDynamicKemRouter.sourcePool, PqxdhDynamicKemRouter.record, PqxdhLiveKemBirth.record,
      OptionT.run_mk, StateT.run, found]
  | some pair =>
    simp [stopped, combine, PqxdhDynamicKemRouter.source, reserved, source, PqxdhLiveKemBirth.poolImpl,
      project, PqxdhDynamicKemRouter.sourcePool, PqxdhDynamicKemRouter.record, PqxdhLiveKemBirth.record,
      OptionT.run_mk, StateT.run, found, distinct]

/-- `KemPoolSource.step_source` with the zero-reveal side condition weakened to "not the selected reveal". -/
theorem step_source (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (query : (Spec ambient KemSK).Domain)
    (before : State Auxiliary KemSK) (quiet : ¬IsSelectedReveal selected query)
    (room : before.2.created + (if IsCreate query then 1 else 0) ≤ pairs.length) :
    Prod.map id (project pairs) <$>
      (((stopped baseImpl kem other selected pairs query).run).run before) =
    (fun result => (some result.1, result.2)) <$>
      (reserved baseImpl kem other pairs query).run (project pairs before) := by
  rcases query with query | (query | key)
  · exact RegistrationNativeKemPoolSource.step_source baseImpl kem other selected pairs (.inl query) before
      (fun h => h) room
  · cases query with
    | reveal index => exact reveal_source baseImpl kem other selected pairs index before quiet
    | create =>
      exact RegistrationNativeKemPoolSource.step_source baseImpl kem other selected pairs
        (.inr (.inl .create)) before (fun h => h) room
    | decapsulate handle ciphertext =>
      exact RegistrationNativeKemPoolSource.step_source baseImpl kem other
        selected pairs (.inr (.inl (.decapsulate handle ciphertext))) before (fun h => h) room
  · exact RegistrationNativeKemPoolSource.step_source baseImpl kem other selected pairs (.inr (.inr key)) before
      (fun h => h) room

private theorem step_answer (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (query : (Spec ambient KemSK).Domain)
    (before : State Auxiliary KemSK) (quiet : ¬IsSelectedReveal selected query)
    (room : before.2.created + (if IsCreate query then 1 else 0) ≤ pairs.length)
    (result : Option ((Spec ambient KemSK).Range query) × State Auxiliary KemSK)
    (supported : result ∈ support (((stopped baseImpl kem other selected pairs query).run).run before)) :
    result.1.isSome = true := by
  have mapped : Prod.map id (project pairs) result ∈ support
      (Prod.map id (project pairs) <$> (((stopped baseImpl kem other selected pairs query).run).run before)) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [step_source baseImpl kem other selected pairs query before quiet room, support_map] at mapped
  obtain ⟨reply, _, same⟩ := mapped
  exact congrArg (fun value => value.1.isSome) same.symm

/-- `KemPoolSource.program_source` under a zero-selected-reveal certificate: non-selected reveals are answered from the reduction's own reserved keys and agree with the real pool. -/
theorem program_source (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (work : OracleComp (Spec ambient KemSK) Result) (qCreate : Nat)
    (bounded : work.IsQueryBoundP (IsCreate (ambient := ambient) (KemSK := KemSK)) qCreate)
    (quiet : work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) 0)
    (before : State Auxiliary KemSK) (clear : before.2.exhausted = false)
    (room : before.2.created + qCreate ≤ pairs.length) :
    Prod.map id (project pairs) <$>
      (((simulateQ (stopped baseImpl kem other selected pairs) work).run).run before) =
    (fun result => (some result.1, result.2)) <$>
      (simulateQ (reserved baseImpl kem other pairs) work).run (project pairs before) := by
  induction work using OracleComp.inductionOn generalizing qCreate before with
  | pure value => rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded quiet
    have silent : ¬IsSelectedReveal selected query := quiet.1.resolve_right (Nat.not_lt_zero _)
    have affordable : before.2.created + (if IsCreate query then 1 else 0) ≤ pairs.length := by
      split_ifs with creates
      · have positive := bounded.1.resolve_left (not_not.mpr creates)
        omega
      · omega
    have sameHead := congrArg (fun work => work >>= fun result =>
        result.1.elim (pure (none, result.2)) (fun reply =>
          (fun output => (some output.1, output.2)) <$>
            (simulateQ (reserved baseImpl kem other pairs) (next reply)).run result.2))
      (step_source baseImpl kem other selected pairs query before silent affordable)
    simp only [bind_map_left, Prod.map_def, id_eq, Option.elim_some] at sameHead
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM, StateT.run_bind, map_bind]
    refine Eq.trans ?_ sameHead
    apply bind_congr_of_forall_mem_support
    rintro ⟨answer, after⟩ supported
    have present := step_answer baseImpl kem other selected pairs query before silent affordable (answer, after) supported
    have capacity := RegistrationNativeKemPoolSource.step_capacity baseImpl kem other selected pairs query before clear
      affordable (answer, after) supported
    dsimp only at capacity
    cases answer with
    | none => exact False.elim (Bool.noConfusion present)
    | some answer =>
      have tailRoom : after.2.created + (if IsCreate query then qCreate - 1 else qCreate) ≤ pairs.length := by
        split_ifs at capacity ⊢ with creates
        · have positive := bounded.1.resolve_left (not_not.mpr creates)
          omega
        · omega
      exact ih answer _ (bounded.2 answer) (by simpa using quiet.2 answer) after capacity.1 tailRoom

/-- `KemSelectedSource.selected_source` with the zero-reveal certificate replaced by a zero-selected-reveal certificate. This is the only reveal-sensitive step of the selected-first KEM route; `KemEarlySource.source_close` has no reveal premise. -/
theorem selected_source (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (work : OracleComp (Spec ambient KemSK) Result)
    (count : Nat) (selected : Fin (count + 1))
    (bounded : work.IsQueryBoundP (IsCreate (ambient := ambient) (KemSK := KemSK)) (count + 1))
    (quiet : work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected.val) 0)
    (localState : Auxiliary) :
    EvalDistEq
      ((fun result => (some result.1, result.2)) <$>
        (simulateQ (source baseImpl kem ambient other) work).run (localState, PqxdhLiveKemBirth.empty))
      (do let chosen ← simulateQ (kemAmbientImpl baseImpl) kem.keygen
          let others ← PqxdhLiveKemSelection.sampleFamily (simulateQ (kemAmbientImpl baseImpl) kem.keygen) count
          let pairs := List.ofFn (selected.insertNth chosen others)
          Prod.map id (project pairs) <$>
            (((simulateQ (RegistrationNativeKemGame.stopped baseImpl kem other selected.val pairs) work).run).run
              (localState, PqxdhDynamicKemRouter.empty))) := by
  have same := (RegistrationNativeKemReservation.target_first baseImpl kem other work count selected bounded
      (localState, PqxdhLiveKemBirth.empty)).map
    (fun result => (some result.1, result.2))
  refine same.trans ?_
  simp only [map_bind, PqxdhLiveKemBirth.empty, List.nil_append]
  refine EvalDistEq.bind_right _ fun chosen => ?_
  refine EvalDistEq.bind_right _ fun others => ?_
  have equal := (program_source baseImpl kem other selected.val (List.ofFn (selected.insertNth chosen others)) work
    (count + 1) bounded quiet (localState, PqxdhDynamicKemRouter.empty) rfl
    (by simp [PqxdhDynamicKemRouter.empty])).symm
  simp only [project, PqxdhDynamicKemRouter.sourcePool, PqxdhDynamicKemRouter.empty, List.take_zero] at equal ⊢
  rw [equal]

/-- Client-side sticky stop. The client counts creations from the public create replies. A reveal of the selected index is answered `none` locally: before that index is created (the real pool would also answer `none`) without raising the flag, afterwards raising the sticky flag (the real pool would disclose the selected secret). Every other query is forwarded unchanged. This is a state extension of the client, not of the pool. -/
def stopSelected (selected : Nat) :
    QueryImpl (Spec ambient KemSK) (StateT (Nat × Bool) (OracleComp (Spec ambient KemSK)))
  | .inr (.inl (.reveal index)) => fun state =>
      if index = selected then pure (none, (state.1, state.2 || decide (selected < state.1)))
      else (fun reply => (reply, state)) <$> (Spec ambient KemSK).query (.inr (.inl (.reveal index)))
  | .inr (.inl .create) => fun state => (fun reply => (reply, (max state.1 (reply.1 + 1), state.2))) <$>
      (Spec ambient KemSK).query (.inr (.inl .create))
  | query => fun state => (fun reply => (reply, state)) <$> (Spec ambient KemSK).query query

/-- The stop-wrapped client issues no selected reveal, so `selected_source` and `candidate_program_source` apply to it. -/
theorem stopped_quiet (selected : Nat) (work : OracleComp (Spec ambient KemSK) Result) (state : Nat × Bool) :
    ((simulateQ (stopSelected (ambient := ambient) (KemSK := KemSK) selected) work).run state).IsQueryBoundP
      (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) 0 := by
  refine IsQueryBoundP.simulateQ_run_StateT_of_step (p := fun _ => False) (isQueryBoundP_false work 0) ?_ state
  intro query current
  rcases query with query | (query | key)
  · simp [stopSelected, StateT.run, IsSelectedReveal]
  · cases query with
    | reveal index =>
      by_cases same : index = selected
      · simp [stopSelected, StateT.run, same]
      · simp [stopSelected, StateT.run, IsSelectedReveal, same]
    | create => simp [stopSelected, StateT.run, IsSelectedReveal]
    | decapsulate handle ciphertext => simp [stopSelected, StateT.run, IsSelectedReveal]
  · simp [stopSelected, StateT.run, IsSelectedReveal]

/-! ### The candidate (hybrid) pool: same generalisation -/
section Candidate
open PqxdhKemIndCca (MlKem768Ciphertext MlKemSharedSecret)

theorem candidate_step_source (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (Spec ambient KemSK).Domain) (before : State Auxiliary KemSK) (quiet : ¬IsSelectedReveal selected query)
    (room : before.2.created + (if IsCreate query then 1 else 0) ≤ pairs.length) :
    Prod.map id (project pairs) <$>
      (((RegistrationNativeKemCandidateSource.source baseImpl kem other selected pairs challenge candidate query).run).run before) =
      (fun result => (some result.1, result.2)) <$>
        (RegistrationNativeKemCandidateReserved.reserved baseImpl kem other selected pairs challenge candidate query).run
          (project pairs before) := by
  rcases query with query | (query | key)
  · exact RegistrationNativeKemCandidateReserved.step_source baseImpl kem other selected pairs challenge candidate
      (.inl query) before (fun h => h) room
  · cases query with
    | reveal index =>
      exact reveal_source baseImpl kem other selected pairs index before quiet
    | create =>
      exact RegistrationNativeKemCandidateReserved.step_source baseImpl kem other selected pairs challenge candidate
        (.inr (.inl .create)) before (fun h => h) room
    | decapsulate handle ciphertext =>
      exact RegistrationNativeKemCandidateReserved.step_source baseImpl kem other selected pairs challenge candidate
        (.inr (.inl (.decapsulate handle ciphertext))) before (fun h => h) room
  · exact RegistrationNativeKemCandidateReserved.step_source baseImpl kem other selected pairs challenge candidate
      (.inr (.inr key)) before (fun h => h) room

private theorem candidate_step_answer (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (query : (Spec ambient KemSK).Domain) (before : State Auxiliary KemSK) (quiet : ¬IsSelectedReveal selected query)
    (room : before.2.created + (if IsCreate query then 1 else 0) ≤ pairs.length)
    (result : Option ((Spec ambient KemSK).Range query) × State Auxiliary KemSK)
    (supported : result ∈ support
      (((RegistrationNativeKemCandidateSource.source baseImpl kem other selected pairs challenge candidate query).run).run before)) :
    result.1.isSome = true := by
  have mapped : Prod.map id (project pairs) result ∈ support (Prod.map id (project pairs) <$>
      (((RegistrationNativeKemCandidateSource.source baseImpl kem other selected pairs challenge candidate query).run).run before)) := by
    rw [support_map]
    exact ⟨result, supported, rfl⟩
  rw [candidate_step_source baseImpl kem other selected pairs challenge candidate query before quiet room, support_map] at mapped
  obtain ⟨reply, _, same⟩ := mapped
  exact congrArg (fun value => value.1.isSome) same.symm

/-- `KemCandidateReservedProgram.program_source` under a zero-selected-reveal certificate. -/
theorem candidate_program_source (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (selected : Nat)
    (pairs : List (MlKem768PublicKey × KemSK)) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (work : OracleComp (Spec ambient KemSK) Result) (qCreate : Nat)
    (bounded : work.IsQueryBoundP (IsCreate (ambient := ambient) (KemSK := KemSK)) qCreate)
    (quiet : work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) 0)
    (before : State Auxiliary KemSK) (clear : before.2.exhausted = false)
    (room : before.2.created + qCreate ≤ pairs.length) :
    Prod.map id (project pairs) <$>
      (((simulateQ (RegistrationNativeKemCandidateSource.source baseImpl kem other selected pairs challenge candidate) work).run).run before) =
    (fun result => (some result.1, result.2)) <$>
      (simulateQ (RegistrationNativeKemCandidateReserved.reserved baseImpl kem other selected pairs challenge candidate) work).run
        (project pairs before) := by
  induction work using OracleComp.inductionOn generalizing qCreate before with
  | pure value => rfl
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded quiet
    have silent : ¬IsSelectedReveal selected query := quiet.1.resolve_right (Nat.not_lt_zero _)
    have affordable : before.2.created + (if IsCreate query then 1 else 0) ≤ pairs.length := by
      split_ifs with creates
      · have positive := bounded.1.resolve_left (not_not.mpr creates)
        omega
      · omega
    have sameHead := congrArg (fun work => work >>= fun result =>
        result.1.elim (pure (none, result.2)) (fun reply =>
          (fun output => (some output.1, output.2)) <$>
            (simulateQ (RegistrationNativeKemCandidateReserved.reserved baseImpl kem other selected pairs challenge candidate)
              (next reply)).run result.2))
      (candidate_step_source baseImpl kem other selected pairs challenge candidate query before silent affordable)
    simp only [bind_map_left, Prod.map_def, id_eq, Option.elim_some] at sameHead
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM, StateT.run_bind, map_bind]
    refine Eq.trans ?_ sameHead
    apply bind_congr_of_forall_mem_support
    rintro ⟨answer, after⟩ supported
    have present := candidate_step_answer baseImpl kem other selected pairs challenge candidate query before silent
      affordable (answer, after) supported
    have capacity := RegistrationNativeKemCandidateReserved.step_capacity baseImpl kem other selected pairs challenge
      candidate query before clear affordable (answer, after) supported
    dsimp only at capacity
    cases answer with
    | none => exact False.elim (Bool.noConfusion present)
    | some answer =>
      have tailRoom : after.2.created + (if IsCreate query then qCreate - 1 else qCreate) ≤ pairs.length := by
        split_ifs at capacity ⊢ with creates
        · have positive := bounded.1.resolve_left (not_not.mpr creates)
          omega
        · omega
      exact ih answer _ (bounded.2 answer) (by simpa using quiet.2 answer) after capacity.1 tailRoom

/-- The early-branch interception keeps the zero-selected-reveal certificate (it rewrites only the getter). -/
theorem intercept_quiet (selected : Nat) (key : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (work : OracleComp (Spec ambient KemSK) Bool)
    (quiet : work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) 0) :
    (RegistrationNativeKemEarlyGame.intercept key challenge candidate work).IsQueryBoundP
      (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) 0 :=
  RegistrationNativeKemEarlyBudget.intercept_bound key challenge candidate _ (fun _ => not_false) work 0 quiet

end Candidate

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.reveal_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.reveal_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.step_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.stopSelected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.stopSelected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.stopped_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.stopped_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.candidate_step_source' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.candidate_step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.candidate_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.candidate_program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.intercept_quiet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.intercept_quiet
