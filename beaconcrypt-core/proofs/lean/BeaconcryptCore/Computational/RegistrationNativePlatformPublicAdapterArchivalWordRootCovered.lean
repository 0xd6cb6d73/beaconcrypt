-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootHistory
/-! Pending and retained Word descriptors refer to an occurrence in the same ordered root-call history. The invariant is about original requests and opaque Words, without root-output or input injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState traceStep)
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Root Binding State step)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK E P Value : Type} {base : OracleSpec I}

def Seen (past : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (root : Root) : Prop := ∃ entry ∈ past, entry.original = root.original ∧ entry.word = root.word

def Covered (past : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (receipts : State) : Prop :=
  (∀ root, receipts.pending = some root → Seen past root) ∧
    ∀ binding ∈ receipts.retained, Seen past binding.root

private theorem seen_mono
    (past later : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (included : ∀ entry ∈ past, entry ∈ later) (root : Root) (seen : Seen past root) : Seen later root := by
  obtain ⟨entry, member, original, word⟩ := seen
  exact ⟨entry, included entry member, original, word⟩

private theorem covered_mono
    (past later : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (included : ∀ entry ∈ past, entry ∈ later) (receipts : State) (prior : Covered past receipts) : Covered later receipts :=
  ⟨fun root pending => seen_mono past later included root (prior.1 root pending),
    fun binding member => seen_mono past later included binding.root (prior.2 binding member)⟩

private theorem retain_covered
    (past : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (receipts : State) (accepted : agreement.ServerAgreement) (reply : RustM (Option Nat))
    (prior : Covered past receipts) :
    Covered past (step (n := n) (source := source) (E := E) (KemSK := KemSK) (.inl (.inr (.retain accepted))) reply receipts) := by
  cases reply with
  | fail error | div => exact prior
  | ok optional =>
    cases optional with
    | none => exact prior
    | some handle =>
      cases context : receipts.context with
      | none => simpa only [step, context] using prior
      | some context =>
        cases pending : receipts.pending with
        | none => simpa only [step, context, pending] using prior
        | some root =>
          refine ⟨?_, ?_⟩
          · simp [step, context, pending]
          · intro binding member
            simp only [step, context, pending, List.mem_append, List.mem_singleton] at member
            rcases member with old | same
            · exact prior.2 binding old
            · subst binding
              exact prior.1 root pending

/-- One actual admitted query keeps pending and retained descriptors in its exact same root-call history, including failed root replies and successful one-use retention. -/
theorem step_covered
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted query)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK))
    (receipts : State) (prior : Covered before.2.2 receipts) :
    Covered (traceStep before query reply before.2.2) (step query reply receipts) := by
  rcases query with (nativeQuery | currentQuery) | ((oldQuery | request) | publicQuery)
  · exact prior
  · cases currentQuery with
    | authenticate pin packet =>
      cases reply with
      | fail error | div => exact ⟨(fun _ pending => nomatch pending), prior.2⟩
      | ok value =>
        rcases value with ⟨events, decision⟩
        cases decision <;> exact ⟨(fun _ pending => nomatch pending), prior.2⟩
    | retain accepted => exact retain_covered before.2.2 receipts accepted reply prior
    | _ => exact prior
  · exact prior
  · have fixed : RegistrationNativePlatformPublicAdapterArchivalRootService.Fixed request.1 := admitted.2
    have included : ∀ entry ∈ before.2.2,
        entry ∈ traceStep before (.inr (.inl (.inr request))) reply before.2.2 := by
      intro entry member
      simp [traceStep, RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed, member]
    refine ⟨?_, ?_⟩
    · intro root pending
      simp only [step, Option.some.injEq] at pending
      subst root
      exact ⟨⟨(before.1, before.2.1), request.1, request.2, reply⟩, by simp [traceStep,
        RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.wordTrace, fixed], rfl, rfl⟩
    · intro binding member
      exact seen_mono before.2.2 _ included binding.root (prior.2 binding member)
  · exact prior

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (candidate : MlKemSharedSecret) (exposed : Bool)

/-- The actual receipt-instrumented Current service preserves occurrence coverage jointly with its complete native/provider state. -/
theorem query_covered
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted query)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      (TraceState (n := n) (source := source) (P := P) (KemSK := KemSK) × State))
    (prior : Covered before.1.2.2 before.2)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed) query).run before)) :
    Covered result.2.1.2.2 result.2.2 := by
  obtain ⟨called, recorded⟩ := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported
    (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)
    query before result supported
  have history := RegistrationNativePlatformPublicAdapterArchivalWordRootHistory.query_history setup ambient
    selected pairs publicKey challenge candidate exposed query before.1 (result.1, result.2.1) called
  rw [recorded, history]
  exact step_covered query admitted result.1 before.1 before.2 prior

/-- Adaptive admitted Word programs retain the same occurrence coverage on every supported result, including failed or refused callbacks. -/
theorem program_covered
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (admitted : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.Admitted (KemSK := KemSK)))
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK) × State)
    (result : Value × (TraceState (n := n) (source := source) (P := P) (KemSK := KemSK) × State))
    (prior : Covered before.1.2.2 before.2)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (RegistrationNativePlatformPublicAdapterArchivalWordModeCurrent.symbolic setup ambient selected pairs publicKey challenge candidate exposed)) work).run before)) :
    Covered result.2.1.2.2 result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | query_bind query next ih =>
    have conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp admitted
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact ih middle.1 (conditions.2 middle.1) middle.2
      (query_covered setup ambient selected pairs publicKey challenge candidate exposed query conditions.1 before middle prior called) continued

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.step_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.step_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.query_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.query_covered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.program_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered.program_covered

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootCovered
