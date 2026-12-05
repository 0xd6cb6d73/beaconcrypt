-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation
import BeaconcryptCore.Computational.PqxdhRecordLiftFlat
/-! The original native ledger accompanies the executable initial-payload monitor on the same free callback tree. Its designation projection retains the exact pre-challenge public prefix, without needing a successful Build, publication or Finish. Primitive interpretation is applied only after these structural source laws. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor Native nativeQuery)
variable {Reader Response A : Type}
variable (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

noncomputable def native : QueryImpl Native (StateT RegistrationNativeLedger.State (OracleComp RegistrationNativeInterface.Spec)) :=
  RegistrationNativeLedger.handler crypto codec serverKid bounds ∘ₛ RegistrationNativeInterface.observeFull

/-- The original ledger records each actual source reply before mode-P and Finish projections. -/
theorem query_source (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : RegistrationNativeLedger.State) :
    (native crypto codec serverKid bounds (nativeQuery query)).run before =
      (fun reply => (RegistrationNativeInterface.project .P (nativeQuery query) reply,
        RegistrationNativeLedger.record before ⟨nativeQuery query, reply⟩)) <$>
        (RegistrationNativeInterface.Spec.query (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) : OracleComp RegistrationNativeInterface.Spec _) := by
  unfold native
  rw [QueryImpl.apply_compose, RegistrationNativeInterface.observe_project, simulateQ_map, simulateQ_spec_query, StateT.run_map]
  change Prod.map (RegistrationNativeInterface.project .P (nativeQuery query)) id <$>
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query))).run before) = _
  rw [RegistrationNativeLedger.query_forward]
  simp only [Functor.map_map]
  rfl

def observed : (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) →
    Native.Range (nativeQuery query) → Monitor → Monitor
  | .inr (.finish owner bytes), result, before =>
      let application : Option Pqxdh.Bytes := result
      {(RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary (.inr (.finish owner bytes))
        application.isSome before) with application := before.application ++ [(owner, application)]}
  | query, reply, before => RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary query
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.publicReply query reply) before

omit crypto codec serverKid bounds in
/-- The same original single native query carries the whole ordinary monitor update, including private Finish application values. -/
theorem ordinary_program (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Monitor) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before =
      (fun reply => (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.publicReply query reply,
        observed query reply before)) <$> (Native.query (nativeQuery query) : OracleComp Native _) := by
  cases query with
  | inl coin => rfl
  | inr command => cases command <;> rfl

noncomputable def pair (work : StateT Monitor (OracleComp Native) A) :
    StateT (Monitor × RegistrationNativeLedger.State) (OracleComp RegistrationNativeInterface.Spec) A := fun before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (native crypto codec serverKid bounds) (work.run before.1)).run before.2

noncomputable def handler (bit : Bool) : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec
    (StateT (Monitor × RegistrationNativeLedger.State) (OracleComp RegistrationNativeInterface.Spec)) := fun query =>
  pair crypto codec serverKid bounds (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.handler bit query)

/-- The monitor and original ledger consume one identical actual callback reply, before either public projection. -/
theorem ordinary_source (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Monitor × RegistrationNativeLedger.State) :
    (handler crypto codec serverKid bounds bit (.inl query)).run before =
      (fun reply =>
        (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.publicReply query
          (RegistrationNativeInterface.project .P (nativeQuery query) reply),
          (observed query (RegistrationNativeInterface.project .P (nativeQuery query) reply) before.1,
            RegistrationNativeLedger.record before.2 ⟨nativeQuery query, reply⟩))) <$>
        (RegistrationNativeInterface.Spec.query (RegistrationNativePlatformPublicAdapterInterface.nativeCore query) : OracleComp RegistrationNativeInterface.Spec _) := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (native crypto codec serverKid bounds)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before.1)).run before.2 = _
  rw [ordinary_program]
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rw [query_source]
  rfl

/-- An admitted challenge freezes the public receipt before its one actual native Build, including every failed reply. -/
theorem challenge_source (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : Monitor × RegistrationNativeLedger.State)
    (admitted : !before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    (handler crypto codec serverKid bounds bit (.inr (.build session left right))).run before =
      (fun reply => (reply,
        ({before.1 with available := Function.update before.1.available session false, selected := some ⟨session, before.1.available session, before.1.transcript⟩, transcript := before.1.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply]},
          RegistrationNativeLedger.record before.2
            ⟨nativeQuery (.inr (.build session (some (if bit then right else left)))), reply⟩))) <$>
        (RegistrationNativeInterface.Spec.query
          (RegistrationNativePlatformPublicAdapterInterface.nativeCore (.inr (.build session (some (if bit then right else left))))) : OracleComp RegistrationNativeInterface.Spec _) := by
  have actual :
      (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before.1 =
        (fun reply => (reply, {before.1 with available := Function.update before.1.available session false, selected := some ⟨session, before.1.available session, before.1.transcript⟩, transcript := before.1.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply]})) <$>
          (Native.query (nativeQuery (.inr (.build session (some (if bit then right else left))))) : OracleComp Native _) := by
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge,
      StateT.run, ite_eq_left admitted, bind_pure_comp]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (native crypto codec serverKid bounds)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before.1)).run before.2 = _
  rw [actual]
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rw [query_source]
  rfl

/-- A refused challenge keeps the complete original native ledger and private application history. -/
theorem refused_source (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : Monitor × RegistrationNativeLedger.State)
    (rejected : ¬(!before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)) :
    (handler crypto codec serverKid bounds bit (.inr (.build session left right))).run before =
      pure (none, ({before.1 with transcript := before.1.transcript ++
        [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none]}, before.2)) := by
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (native crypto codec serverKid bounds)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before.1)).run before.2 = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.refused bit session left right before.1 rejected]
  simp only [simulateQ_pure, StateT.run_pure, map_pure]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.ordinary_program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.ordinary_program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.ordinary_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.challenge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.challenge_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.refused_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.refused_source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace
