-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleBeaconCaps
import BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleTags
import BeaconcryptCore.Computational.RegistrationNativeSecretWordOwnerCredit

/-! The actual selected local finish role makes at most one indexed decapsulation over the whole original adaptive ledger. The role tag is erased without changing any source query or final state. Only actual terminal consumption spends its credit; future create/bundle calls cannot restore it. Opaque handle provenance is retained in the concrete getter equation and is not assumed equal to an owner index. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner

private theorem state_map_apply {σ α β : Type} {μ : Type → Type} [Monad μ] [LawfulMonad μ] (g : α → β) (w : StateT σ μ α) (s : σ) :
    (g <$> w) s = (fun p => (g p.1, p.2)) <$> w s := StateT.run_map g w s
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativeSecretWordMessage (State)
open RegistrationNativeSecretWordInterface (LocalSpec)
open RegistrationNativeSecretWordAtomLifecycleTags (Spec tag erase handler OwnerDecap)
open RegistrationNativeSecretWordLifecycleCore (monitor)
variable {n : Nat} {ι KemSK Value : Type} {base : OracleSpec ι}
variable {source : RegistrationNativeMldsa.Source}

def NativeDecap : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain → Prop
  | .inl (.inr (.inr (.inr (.inl (.decapsulate _ _))))) => True
  | _ => False
instance : DecidablePred (NativeDecap (n := n) (KemSK := KemSK)) := fun query => by
  unfold NativeDecap
  split <;> infer_instance

private theorem tag_predicate (chosen : Bool) (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain) :
    OwnerDecap (chosen, query) ↔ chosen = true ∧ NativeDecap query := by
  cases chosen <;> rcases query with (message | (message | query) | ((other | key) | (pool | key))) | record
  all_goals try cases pool
  all_goals simp only [OwnerDecap, NativeDecap, Bool.false_eq_true, false_and, true_and]

private theorem tag_step (chosen : Bool) (query : (RegistrationNativeSecretWordInterface.Spec n KemSK).Domain) :
    (tag chosen query).IsQueryBoundP (OwnerDecap (KemSK := KemSK))
      (if chosen = true ∧ NativeDecap query then 1 else 0) := by
  simp only [tag, isQueryBoundP_query_iff, tag_predicate]
  intro charged
  simp only [ite_eq_left charged]
  decide

/-- Queries from every other original command have no selected-owner role tag. -/
theorem other_role_free (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) Value) :
    (simulateQ (tag false) work).IsQueryBoundP (OwnerDecap (KemSK := KemSK)) 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  simpa only [Bool.false_eq_true, false_and, ite_false] using tag_step false query

private theorem tag_bound (work : OracleComp (RegistrationNativeSecretWordInterface.Spec n KemSK) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (NativeDecap (KemSK := KemSK)) cap) :
    (simulateQ (tag true) work).IsQueryBoundP (OwnerDecap (KemSK := KemSK)) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ work cap bounded
  intro query
  simpa only [true_and] using tag_step true query

private theorem local_step (chosen : Bool) (query : (LocalSpec n KemSK).Domain) :
    (RegistrationNativeSecretWordInterface.liftLocal chosen query).IsQueryBoundP (NativeDecap (KemSK := KemSK))
      (if RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap query then 1 else 0) := by
  rcases query with message | (message | query) | query
  · simp [RegistrationNativeSecretWordInterface.liftLocal, NativeDecap,
      RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
  · simp [RegistrationNativeSecretWordInterface.liftLocal, NativeDecap,
      RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
  · simp [RegistrationNativeSecretWordInterface.liftLocal, NativeDecap,
      RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
  · rcases query with other | (pool | key)
    · simp [RegistrationNativeSecretWordInterface.liftLocal, RegistrationNativeSecretWordInterface.route,
        RegistrationNativeSecretWordInterface.routedKem, NativeDecap,
        RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
    · cases pool <;> simp [RegistrationNativeSecretWordInterface.liftLocal, RegistrationNativeSecretWordInterface.route,
        RegistrationNativeSecretWordInterface.routedKem, NativeDecap,
        RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
    · cases chosen <;> simp [RegistrationNativeSecretWordInterface.liftLocal, RegistrationNativeSecretWordInterface.route,
        RegistrationNativeSecretWordInterface.routedKem, NativeDecap,
        RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]

private theorem local_bound (chosen : Bool) (work : OracleComp (LocalSpec n KemSK) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK)) cap) :
    (simulateQ (RegistrationNativeSecretWordInterface.liftLocal chosen) work).IsQueryBoundP (NativeDecap (KemSK := KemSK)) cap :=
  RawCtxSourceOpen.simulate_bound _ _ _ work cap bounded (local_step chosen)

private theorem ordinary_bound (setup : Setup base KemSK) (scalar : PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (LocalSpec n KemSK) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK)) cap) :
    (simulateQ (RegistrationNativeSecretWordOwners.ordinary setup scalar) work).IsQueryBoundP
      (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK)) cap := by
  apply RawCtxSourceOpen.simulate_bound _ _ _ work cap bounded
  intro query
  cases query with
  | inl message =>
      simp only [RegistrationNativeSecretWordOwners.ordinary, RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap]
      split <;> simp [RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
  | inr query =>
      simp only [RegistrationNativeSecretWordOwners.ordinary, isQueryBoundP_query_iff]
      intro charged
      simp only [ite_eq_left charged]
      decide

private theorem canFinish_eq (phase : RegistrationNativeBeaconFrontend.Phase) :
    RegistrationNativeSecretWordOwnerCredit.canFinish phase = RegistrationNativeSecretWordLifecycleOwnerCredit.canFinish phase := by
  cases phase <;> rfl

private theorem owners_finish_bound (setup : Setup base KemSK) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativePublicOwners.State source) (env : RegistrationServerReferenceCompiler.Environment) :
    (((RegistrationNativeSecretWordOwners.finish (n := n) setup source index packet).run owners).run env).IsQueryBoundP
      (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK))
      (match owners[index]? with
        | none => 0
        | some owner => if RegistrationNativeSecretWordOwnerCredit.canFinish owner.view.phase then 1 else 0) := by
  simp only [RegistrationNativeSecretWordOwners.finish, StateT.run]
  cases found : owners[index]? with
  | none => trivial
  | some owner =>
      rw [isQueryBoundP_map_iff]
      cases chosen : owner.scalar with
      | none =>
          dsimp! only
          rw [canFinish_eq]
          exact RegistrationNativeSecretWordAtomLifecycleBeaconCaps.finish_bound setup source packet owner.view env
      | some scalar =>
          dsimp! only
          apply ordinary_bound setup scalar _ _
          rw [canFinish_eq]
          exact RegistrationNativeSecretWordAtomLifecycleBeaconCaps.finish_bound setup source packet owner.view env

attribute [local irreducible] RegistrationNativeSecretWordFrontend.handler

/-- The actual selected finish command spends one role credit only after its real terminal gate; all other original commands are untagged. -/
theorem handler_bound (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State source) :
    ((handler (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey query).run before).IsQueryBoundP
      (OwnerDecap (KemSK := KemSK)) (RegistrationNativeSecretWordOwnerCredit.cost selectedOwner query before) := by
  cases query with
  | inl coin => exact other_role_free _
  | inr query =>
      cases query with
      | finish index packet =>
          by_cases chosen : index = selectedOwner
          · subst index
            simp only [handler, RegistrationNativeSecretWordAtomLifecycleTags.selectedFinish, decide_true,
              StateT.run, RegistrationNativeSecretWordFrontend.handler, RegistrationNativeSecretWordFrontend.beacon,
              simulateQ_map, isQueryBoundP_map_iff]
            apply tag_bound
            simp only [RegistrationNativeSecretWordOwnerCredit.cost, ite_true]
            exact local_bound false _ _ (owners_finish_bound setup selectedOwner packet before.beacons before.environment)
          · simpa only [handler, RegistrationNativeSecretWordAtomLifecycleTags.selectedFinish, chosen, decide_false,
              StateT.run, RegistrationNativeSecretWordOwnerCredit.cost, ite_false] using
              other_role_free (n := n) (KemSK := KemSK)
                ((RegistrationNativeSecretWordFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
                  (.inr (.finish index packet))).run before)
      | _ => exact other_role_free _

private theorem ordinary_step (setup : Setup base KemSK) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : (LocalSpec n KemSK).Domain) :
    (RegistrationNativeSecretWordOwners.ordinary setup scalar query).IsQueryBoundP (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK))
      (if RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap query then 1 else 0) := by
  cases query with
  | inl message =>
      simp only [RegistrationNativeSecretWordOwners.ordinary, RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap]
      split <;> simp [RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap, isQueryBoundP_query_iff]
  | inr query =>
      simp only [RegistrationNativeSecretWordOwners.ordinary, isQueryBoundP_query_iff]
      intro charged
      simp only [ite_eq_left charged]
      decide

/-- Path-wise base fact (c5ed42a8): an instrumented finish path from a pending owner whose aborted-state move succeeds either made no decapsulation (the response was rejected before the pinned signature verified) or leaves the owner terminal. -/
private theorem base_paths {Auxiliary : Type} (setup : Setup base KemSK) (packet : Option registration.ResponsePacket)
    (owner : RegistrationBeaconReferenceCompiler.SelectedOwner source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (aborted : pqxdh.BeaconAborted)
    (sent : owner.phase = .initSent pending oneTime) (moved : pending.aborted_state = .ok aborted) (count : Nat)
    (result : ((RustM (Option Pqxdh.Bytes) × RegistrationBeaconReferenceCompiler.SelectedOwner source) × RegistrationWorldAgreementCompiler.EnvState Auxiliary) × Nat)
    (supported : result ∈ support ((simulateQ (monitor (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (n := n) (KemSK := KemSK)))
      (((RegistrationNativeSecretWordBeaconCompiler.finish (n := n) setup source packet).run owner).run env)).run count)) :
    result.2 ≤ count ∨ RegistrationNativeSecretWordLifecycleOwnerPhase.Terminal result.1.1.2.phase := by
  simp only [RegistrationNativeSecretWordBeaconCompiler.finish, StateT.run_bind, StateT.run_get, pure_bind, sent, moved] at supported
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨prepared, prepAt, contAt⟩ := supported
  rcases RegistrationNativeSecretWordAtomLifecycleBeaconCaps.preparation_paths setup source packet owner env pending oneTime aborted sent moved count prepared prepAt with
    ⟨rejected, prepCount⟩ | terminal
  · left
    rw [rejected] at contAt
    simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at contAt
    subst contAt
    exact prepCount
  · right
    exact RegistrationNativeSecretWordOwnerCreditFinish.continuation_terminal setup owner prepared.1.1.2 prepared.1.1.1 prepared.1.2 result.1 terminal
      (RegistrationNativeSecretWordLifecycleCore.source_support _ _ _ _ contAt)

/-- Path-wise selected Finish (c5ed42a8): an instrumented path of the selected Finish either made no selected-owner decapsulation or leaves the selected position terminal. -/
private theorem selected_paths (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (packet : Option registration.ResponsePacket) (before : State source)
    (owner : RegistrationNativePublicOwners.Owner source) (found : before.beacons[selectedOwner]? = some owner)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes) (aborted : pqxdh.BeaconAborted)
    (sent : owner.view.phase = .initSent pending oneTime) (moved : pending.aborted_state = .ok aborted) (count : Nat)
    (middle : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.finish selectedOwner packet)) × State source) × Nat)
    (stepped : middle ∈ support ((simulateQ (monitor (OwnerDecap (KemSK := KemSK)))
      ((handler (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey (.inr (.finish selectedOwner packet))).run before)).run count)) :
    middle.2 ≤ count ∨ RegistrationNativeSecretWordLifecycleOwnerPhase.Done selectedOwner middle.1.2.beacons := by
  simp only [handler, RegistrationNativeSecretWordAtomLifecycleTags.selectedFinish, decide_true, StateT.run, RegistrationNativeSecretWordFrontend.handler,
    RegistrationNativeSecretWordFrontend.beacon, simulateQ_map] at stepped
  rw [state_map_apply, support_map] at stepped
  obtain ⟨⟨reply, inner⟩, outerAt, outerEq⟩ := stepped
  subst outerEq
  obtain ⟨tagged, taggedAt, taggedLe⟩ := RegistrationNativeSecretWordLifecycleCore.monitor_transport (NativeDecap (KemSK := KemSK))
    (OwnerDecap (KemSK := KemSK)) (tag true) (fun query => by simpa only [true_and] using tag_step true query) _ count count _ outerAt
  obtain ⟨lowered, localAt, localLe⟩ := RegistrationNativeSecretWordLifecycleCore.monitor_transport
    (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK)) (NativeDecap (KemSK := KemSK)) (RegistrationNativeSecretWordInterface.liftLocal false)
    (local_step false) _ count count _ taggedAt
  dsimp only at taggedLe localLe localAt
  simp only [RegistrationNativeSecretWordOwners.finish, found] at localAt
  obtain ⟨⟨base, baseCount⟩, baseAt, baseEq⟩ := RegistrationNativeSecretWordLifecycleCore.monitor_map _ _ _ _ _ localAt
  simp only [Prod.mk.injEq] at baseEq
  obtain ⟨rfl, baseSecond⟩ := baseEq
  have counted : baseCount ≤ count ∨ RegistrationNativeSecretWordLifecycleOwnerPhase.Terminal base.1.2.phase := by
    cases ownScalar : owner.scalar with
    | none =>
        simp only [ownScalar] at baseAt
        exact base_paths setup packet owner.view before.environment pending oneTime aborted sent moved count _ baseAt
    | some scalar =>
        simp only [ownScalar] at baseAt
        obtain ⟨original, originalAt, originalLe⟩ := RegistrationNativeSecretWordLifecycleCore.monitor_transport
          (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK)) (RegistrationNativeSecretWordAtomLifecycleBeaconCaps.IsDecap (KemSK := KemSK))
          (RegistrationNativeSecretWordOwners.ordinary setup scalar) (ordinary_step setup scalar) _ count count _ baseAt
        rcases base_paths setup packet owner.view before.environment pending oneTime aborted sent moved count _ originalAt with
          small | terminal
        · left
          dsimp only at originalLe small
          omega
        · exact .inr terminal
  rcases counted with small | terminal
  · left
    dsimp only
    omega
  · right
    exact ⟨{ owner with view := base.1.2 }, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, terminal⟩

/-- Path-wise credit step (c5ed42a8): on every instrumented path of one typed command, the selected-owner decapsulations are paid by the credit consumed; a selected Finish whose response is rejected before verification makes none and keeps the credit. -/
private theorem handler_paths (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : State source) (count : Nat)
    (middle : (RegistrationNativeRawAdapter.TypedSpec.Range query × State source) × Nat)
    (stepped : middle ∈ support ((simulateQ (monitor (OwnerDecap (KemSK := KemSK)))
      ((handler (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey query).run before)).run count)) :
    middle.2 + RegistrationNativeSecretWordOwnerCredit.credit selectedOwner middle.1.2 ≤ count + RegistrationNativeSecretWordOwnerCredit.credit selectedOwner before := by
  have spent := RegistrationNativeSecretWordLifecycleCore.count_bound _ _ _
    (handler_bound setup checks wire sign selectedOwner selectedAccept publicPrekey query before) count middle stepped
  have original := PqxdhDeploymentEnvironment.support_simulateQ_subset _ _
    (RegistrationNativeSecretWordLifecycleCore.source_support _ _ _ _ stepped)
  rcases RegistrationNativeSecretWordOwnerCredit.query_credit setup checks wire sign selectedOwner selectedAccept publicPrekey query before middle.1 original with
    paid | ⟨charged, same⟩
  · omega
  · have sameCredit : RegistrationNativeSecretWordOwnerCredit.credit selectedOwner middle.1.2 = RegistrationNativeSecretWordOwnerCredit.credit selectedOwner before := by
      simp only [RegistrationNativeSecretWordOwnerCredit.credit, same]
    obtain ⟨packet, owner, pending, oneTime, aborted, selected, found, sent, moved⟩ :=
      RegistrationNativeSecretWordOwnerCredit.spent selectedOwner query before charged
    subst query
    rcases selected_paths setup checks wire sign selectedOwner selectedAccept publicPrekey packet before owner found
        pending oneTime aborted sent moved count middle stepped with small | done
    · omega
    · exfalso
      obtain ⟨other, otherAt, terminal⟩ := done
      rw [same, found] at otherAt
      cases otherAt
      simp only [sent, RegistrationNativeSecretWordLifecycleOwnerPhase.Terminal] at terminal

/-- Every adaptive original typed program makes at most one indexed decapsulation in the selected local owner role. -/
theorem program_one (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : State source)
    (result : (Value × State source) × Nat)
    (supported : result ∈ support ((simulateQ (monitor (OwnerDecap (KemSK := KemSK)))
      ((simulateQ (handler (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey) work).run before)).run 0)) :
    result.2 ≤ 1 := by
  have conserved := RegistrationNativeSecretWordLifecycleCore.program_credit_paths
    (OwnerDecap (KemSK := KemSK)) (handler setup checks wire sign selectedOwner selectedAccept publicPrekey)
    (RegistrationNativeSecretWordOwnerCredit.credit selectedOwner)
    (handler_paths setup checks wire sign selectedOwner selectedAccept publicPrekey)
    work before 0 result supported
  have cap := RegistrationNativeSecretWordOwnerCredit.credit_le selectedOwner before
  omega

/-- The whole original secrecy ledger retains that same single selected-owner role cap, with no timing, event or query-budget restriction. -/
theorem run_one (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value) (before : State source)
    (result : ((Value × RegistrationNativeLedger.State) × State source) × Nat)
    (supported : result ∈ support ((simulateQ (monitor (OwnerDecap (KemSK := KemSK)))
      (RegistrationNativeSecretWordAtomLifecycleTags.run (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey
        serverKeyId bounds mode work before)).run 0)) : result.2 ≤ 1 :=
  program_one setup checks wire sign selectedOwner selectedAccept publicPrekey _ before result supported

/-- Dropping only the role counter and ghost tags restores the literal complete original secrecy computation. -/
theorem run_source (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec mode) Value) (before : State source) :
    simulateQ erase (Prod.fst <$> (simulateQ (monitor (OwnerDecap (KemSK := KemSK)))
      (RegistrationNativeSecretWordAtomLifecycleTags.run (n := n) setup checks wire sign selectedOwner selectedAccept publicPrekey
        serverKeyId bounds mode work before)).run 0) =
      RegistrationNativeSecretWordFrontend.run setup checks wire source sign selectedOwner selectedAccept publicPrekey
        serverKeyId bounds mode work before := by
  rw [RegistrationNativeSecretWordLifecycleCore.erased, RegistrationNativeSecretWordAtomLifecycleTags.run_source]

end BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.other_role_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.other_role_free
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.handler_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.handler_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.program_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.program_one
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.run_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.run_one
/-- info: 'BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.run_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativeSecretWordAtomLifecycleOwner.run_source
