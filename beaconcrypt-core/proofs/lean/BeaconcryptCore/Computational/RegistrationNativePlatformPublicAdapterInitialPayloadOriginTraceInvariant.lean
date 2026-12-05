-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace
/-! The executable initial-payload monitor freezes a prefix of the actual original native designation ledger before its selected Build. All later callbacks, all failed Build replies and refused challenges preserve that prefix. The proof uses only the actual one-query recorder laws; it does not require a successful publication or privately inspect source owners. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor nativeQuery publicReply recordOrdinary)
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation (entries)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (designationPrefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace (observed)

def Invariant (before : Monitor × RegistrationNativeLedger.State) : Prop :=
  designationPrefix before.1.transcript = entries before.2.transcript ∧
    ∀ target, before.1.selected = some target →
      ∃ suffix, entries before.2.transcript = designationPrefix target.before ++ suffix

private theorem observed_fields (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Native.Range (nativeQuery query)) (before : Monitor) :
    (observed query reply before).selected = before.selected ∧
      (observed query reply before).transcript = (recordOrdinary query (publicReply query reply) before).transcript := by
  cases query with
  | inl coin => exact ⟨rfl, rfl⟩
  | inr command => cases command <;> exact ⟨rfl, rfl⟩

private theorem ordinary_keep (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (reply : RegistrationNativeInterface.FullSpec.Range (nativeQuery query)) (before : Monitor × RegistrationNativeLedger.State)
    (prior : Invariant before) :
    Invariant (observed query (RegistrationNativeInterface.project .P (nativeQuery query) reply) before.1,
      RegistrationNativeLedger.record before.2 ⟨nativeQuery query, reply⟩) := by
  have fields := observed_fields query (RegistrationNativeInterface.project .P (nativeQuery query) reply) before.1
  constructor
  · rw [fields.2, RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.ordinary,
      RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.record, prior.1]
  · intro target stored
    rw [fields.1] at stored
    obtain ⟨suffix, earlier⟩ := prior.2 target stored
    refine ⟨suffix ++ (RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.entry ⟨nativeQuery query, reply⟩).toList, ?_⟩
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.record, earlier, List.append_assoc]

private theorem build_record (before : RegistrationNativeLedger.State) (session : Nat) (application : Option (Slice U8))
    (reply : Option PqxdhServerRegistrationPublication.Response) :
    entries (RegistrationNativeLedger.record before ⟨nativeQuery (.inr (.build session application)), reply⟩).transcript =
      entries before.transcript := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.record]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.entry, nativeQuery,
    RegistrationNativePlatformPublicAdapterInterface.nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    Option.toList, List.append_nil]

private theorem admitted_keep (bit : Bool) (session : Nat) (left right : Slice U8)
    (reply : Option PqxdhServerRegistrationPublication.Response) (before : Monitor × RegistrationNativeLedger.State)
    (prior : Invariant before) :
    Invariant ({before.1 with available := Function.update before.1.available session false, selected := some ⟨session, before.1.available session, before.1.transcript⟩, transcript := before.1.transcript ++ [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply]},
      RegistrationNativeLedger.record before.2
        ⟨nativeQuery (.inr (.build session (some (if bit then right else left)))), reply⟩) := by
  constructor
  · rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.challenge, build_record]
    exact prior.1
  · intro target stored
    cases stored
    refine ⟨[], ?_⟩
    rw [build_record, List.append_nil]
    exact prior.1.symm

private theorem refused_keep (session : Nat) (left right : Slice U8) (before : Monitor × RegistrationNativeLedger.State)
    (prior : Invariant before) :
    Invariant ({before.1 with transcript := before.1.transcript ++
      [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none]}, before.2) := by
  exact ⟨by rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginDesignation.challenge]; exact prior.1, prior.2⟩

variable {Reader Response A : Type}
variable (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

/-- Every actual paired initial query preserves its original current and frozen designation receipts, for arbitrary native callback replies. -/
theorem query (bit : Bool) (selected : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (before : Monitor × RegistrationNativeLedger.State)
    (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Range selected × (Monitor × RegistrationNativeLedger.State))
    (prior : Invariant before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.handler
      crypto codec serverKid bounds bit selected).run before)) : Invariant result.2 := by
  cases selected with
  | inl selected =>
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.ordinary_source] at supported
    simp only [support_map] at supported
    obtain ⟨reply, _called, same⟩ := supported
    cases same
    exact ordinary_keep selected reply before prior
  | inr selected => cases selected with
    | build session left right =>
      by_cases admitted : !before.1.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
      · rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.challenge_source crypto codec serverKid bounds bit session left right before admitted] at supported
        simp only [support_map] at supported
        obtain ⟨reply, _called, same⟩ := supported
        cases same
        exact admitted_keep bit session left right reply before prior
      · rw [RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.refused_source crypto codec serverKid bounds bit session left right before admitted] at supported
        simp only [mem_support_pure_iff] at supported
        cases supported
        exact refused_keep session left right before prior

/-- Every complete adaptive initial-payload client retains its exact original pre-Build designation prefix, including failed challenges and all later calls. -/
theorem program (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : Monitor × RegistrationNativeLedger.State) (result : A × (Monitor × RegistrationNativeLedger.State))
    (prior : Invariant before)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace.handler crypto codec serverKid bounds bit) work).run before)) :
    Invariant result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ Invariant
    (fun selected current held next called => query crypto codec serverKid bounds bit selected current next held called)
    work before prior result supported

omit crypto codec serverKid bounds in
/-- The literal original empty monitor/ledger starts without a caller trace or event-correspondence premise. -/
theorem empty : Invariant ({}, RegistrationNativeLedger.empty) :=
  ⟨rfl, fun _ impossible => by cases impossible⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant.empty
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceInvariant
