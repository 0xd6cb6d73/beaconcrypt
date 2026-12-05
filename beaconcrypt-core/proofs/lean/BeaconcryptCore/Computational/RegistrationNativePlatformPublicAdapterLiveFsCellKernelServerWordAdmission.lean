-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission
/-! Actual source admission is propagated through pending and retained Word descriptors. Successful retention consumes the same admitted pending request; no caller admission or root-output law is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open RegistrationNativePlatformPublicAdapterArchivalWordReceipts (Root Binding Context State Spec step)
variable {n : Nat} {KemSK E : Type} {source : RegistrationNativeMldsa.Source}

def Descriptors (predicate : Root → Prop) (receipts : State) : Prop :=
  (∀ root, receipts.pending = some root → predicate root) ∧
    ∀ binding ∈ receipts.retained, predicate binding.root

/-- The actual successful retention preserves any established source descriptor property. -/
theorem descriptors_retain (predicate : Root → Prop) (context : Context) (root : Root)
    (bindings : List Binding) (accepted : agreement.ServerAgreement) (handle : Nat)
    (good : Descriptors predicate ⟨some context, some root, bindings⟩) :
    Descriptors predicate (step (n := n) (source := source) (E := E) (KemSK := KemSK)
      (.inl (.inr (.retain accepted))) (.ok (some handle)) ⟨some context, some root, bindings⟩) :=
  ⟨(fun _ impossible => nomatch impossible), fun binding present =>
    (List.mem_append.mp present).elim (fun old => good.2 binding old)
      (fun fresh => (List.mem_singleton.mp fresh).symm ▸ good.1 root rfl)⟩

/-- Clearing authentication context cannot invalidate properties of retained descriptors. -/
theorem descriptors_clear (predicate : Root → Prop) (before : State) (context : Option Context)
    (good : Descriptors predicate before) : Descriptors predicate {before with context, pending := none} :=
  ⟨(fun _ impossible => nomatch impossible), good.2⟩

/-- A root query records the very source descriptor whose property was established at that query. -/
theorem descriptors_root (predicate : Root → Prop) (before : State) (root : Root)
    (admitted : predicate root) (good : Descriptors predicate before) :
    Descriptors predicate {before with pending := some root} :=
  ⟨(fun _requested same => (Option.some.inj same) ▸ admitted), good.2⟩

def DescriptorAllowed (predicate : Root → Prop) :
    (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inr (.inl (.inr selected)) => predicate ⟨selected.1, selected.2⟩
  | _ => True

/-- The literal observer preserves descriptor properties whenever the actual root query establishes them. -/
theorem descriptors_step (predicate : Root → Prop)
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (reply : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query) (before : State) :
    Descriptors predicate before → DescriptorAllowed (n := n) (source := source) (E := E) (KemSK := KemSK) predicate query → Descriptors predicate (step query reply before) :=
  match query, reply, before with
  | .inl (.inl _), _, _ => fun good _ => good
  | .inl (.inr .pin), _, _ => fun good _ => good
  | .inl (.inr .reserve), _, _ => fun good _ => good
  | .inl (.inr (.build _ _)), _, _ => fun good _ => good
  | .inl (.inr (.record _)), _, _ => fun good _ => good
  | .inl (.inr (.writer _)), _, _ => fun good _ => good
  | .inl (.inr (.authenticate _ _)), .fail _, state => fun good _ => descriptors_clear predicate state none good
  | .inl (.inr (.authenticate _ _)), .div, state => fun good _ => descriptors_clear predicate state none good
  | .inl (.inr (.authenticate _ _)), .ok (_, .HashRequested _), state => fun good _ => descriptors_clear predicate state none good
  | .inl (.inr (.authenticate _ _)), .ok (_, .Ed25519VerificationRequested _), state => fun good _ => descriptors_clear predicate state none good
  | .inl (.inr (.authenticate _ _)), .ok (_, .Rejected), state => fun good _ => descriptors_clear predicate state none good
  | .inl (.inr (.authenticate _ packet)), .ok (_, .Accepted authenticated), state =>
      fun good _ => descriptors_clear predicate state (some ⟨packet, authenticated⟩) good
  | .inl (.inr (.retain _)), .fail _, _ => fun good _ => good
  | .inl (.inr (.retain _)), .div, _ => fun good _ => good
  | .inl (.inr (.retain _)), .ok none, _ => fun good _ => good
  | .inl (.inr (.retain _)), .ok (some _), ⟨none, _, _⟩ => fun good _ => good
  | .inl (.inr (.retain _)), .ok (some _), ⟨some _, none, _⟩ => fun good _ => good
  | .inl (.inr (.retain accepted)), .ok (some handle), ⟨some context, some root, bindings⟩ =>
      fun good _ => descriptors_retain predicate context root bindings accepted handle good
  | .inr (.inl (.inl _)), _, _ => fun good _ => good
  | .inr (.inl (.inr selected)), _, state =>
      fun good allowed => descriptors_root predicate state ⟨selected.1, selected.2⟩ allowed good
  | .inr (.inr _), _, _ => fun good _ => good

variable {S Value : Type}

/-- One actual observed source query propagates its established descriptor property. -/
theorem descriptors_query (predicate : Root → Prop)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : S × State) (good : Descriptors predicate before.2) (allowed : DescriptorAllowed (n := n) (source := source) (E := E) (KemSK := KemSK) predicate query)
    (result : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query × (S × State))
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service query).run before)) :
    Descriptors predicate result.2.2 := by
  have actual := RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported service query before result supported
  simpa only [actual.2] using descriptors_step predicate query result.1 before.2 good allowed

/-- Every adaptive source program retains established descriptor properties from its actual all-reply source predicate. -/
theorem descriptors_program (predicate : Root → Prop)
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S × State) :
    Descriptors predicate before.2 → work.AllQueriesSatisfy (DescriptorAllowed (n := n) (source := source) (E := E) (KemSK := KemSK) predicate) →
      ∀ result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service) work).run before),
        Descriptors predicate result.2.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    intro good _ result supported
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact good
  | query_bind query next ih =>
    intro good valid result supported
    have allowed := (allQueriesSatisfy_query_bind_iff _ _ _).mp valid
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, continued⟩ := supported
    exact ih reply middle (descriptors_query predicate service query before good allowed.1 (reply, middle) called)
      (allowed.2 reply) result continued

/-- A fresh private observer has no unsupported descriptor property. -/
theorem descriptors_empty (predicate : Root → Prop) : Descriptors predicate ⟨none, none, []⟩ := by
  simp [Descriptors]

/-- The actual complete Accept controller supplies FF32 and the PQXDH label to every captured descriptor internally. -/
theorem typedAccept_descriptors
    (service : QueryImpl (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (checks : PqxdhServerAuthExperiment.Checks) (packet : registration.InitPacket) (before : S)
    (result : RustM (Option Nat) × (S × State))
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation service)
      (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run (before, ⟨none, none, []⟩))) :
    Descriptors (fun root => RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted root.original) result.2.2 := by
  exact descriptors_program _ service (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)
    (before, ⟨none, none, []⟩) (descriptors_empty _)
    (RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted checks packet) result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.Descriptors

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_retain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_retain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_clear

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.DescriptorAllowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.DescriptorAllowed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_descriptors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_descriptors

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_step includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_retain, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_clear, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_root]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_query includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_step,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRetained.query_supported]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_query]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typedAccept_descriptors includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.descriptors_program,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordServerAdmission.typedAccept_admitted]
