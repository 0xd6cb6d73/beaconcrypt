-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory
/-! Top-level form of the flagged tracked native run.

The flagged tracked native run of `LorProtectionFlag.native` simulates the marked typed program `MarkedLower.compile c` of a marked client `c`. This module writes the same run as a simulation of `c` itself: `lowered` answers a native query by the original FullCompiler handler of the flagged typed callbacks (after the original `observeFull` projection) and a private marker by setting the activity flag (`lowered_source`). `top` additionally records every native full-interface call with its complete before and after states, using the protection trace's `LorProtectionTraceHistory.handler`; dropping the record gives `lowered` (`top_erases`).

Three step facts are proved on this top-level form. `full_inactive`: every full-interface call from an inactive tracker leaves the tracker and the flag unchanged. `top_inactive`: the same for every recorded native call, which only appends to the record. `top_build`: the recorded native challenge Build call appends one step whose query is the full-interface Build at that session and whose before-state is the state at the call, and when every material demand of the compiled SDK Build program at that state's Server state is selected (`Good`), an active tracker stays active and `Raised` (flag implies selected slot) is preserved. There is no premise on the run. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost Raised Protected FlagState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step)

section Top
variable {n : Nat} {ι KemSK ProviderState Reader Response P E : Type} {base : OracleSpec ι}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (crypto : Pqxdh.Crypto) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

local notation "flagged" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed (n := n) setup codec route wire sign seed
  scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer
local notation "markedNative" => RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.native (n := n) setup codec route wire sign seed
  scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer
  reserveFrame erased helper writer
local notation "full" => RegistrationNativeFullCompiler.handler crypto wire serverKeyId bounds flagged

/-- State of the top-level run: the native ledger and the flagged native state. -/
abbrev TopState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  RegistrationNativeLedger.State × FlagState n KemSK ProviderState P mldsa

/-- The flagged tracked run at top level: a native query is the FullCompiler handler of the flagged typed callbacks after `observeFull`, a marker only sets the activity flag. -/
noncomputable def lowered : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
    (StateT (TopState n KemSK ProviderState P mldsa) ProbComp)
  | .inl query => (full ∘ₛ RegistrationNativeInterface.observeFull) query
  | .inr marker => fun before => pure ((), (before.1, (before.2.1, ({ before.2.2.1 with active := marker }, before.2.2.2))))

/-- The same top-level run with every native full-interface call recorded with its complete before and after states. -/
noncomputable def top : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
    (StateT (TopState n KemSK ProviderState P mldsa × List (Step (TopState n KemSK ProviderState P mldsa))) ProbComp)
  | .inl query => (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler full ∘ₛ
      RegistrationNativeInterface.observeFull) query
  | .inr marker => fun before =>
      pure ((), ((before.1.1, (before.1.2.1, ({ before.1.2.2.1 with active := marker }, before.1.2.2.2))), before.2))

/-- The flagged marked handler restricted to typed callbacks is the flagged typed handler. -/
private theorem marked_typed :
    (markedNative ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed) = flagged := by
  funext query
  simp only [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed, simulateQ_spec_query]
  rfl

/-- The flagged marked handler pushed through the marked lower compiler is the top-level handler `lowered`. -/
theorem flatten_lowered :
    (QueryImpl.mapStateTBase markedNative (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds)).flattenStateT =
      lowered setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds := by
  funext query
  apply StateT.ext
  rintro ⟨ledger, state⟩
  cases query with
  | inl query =>
    rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
    have unfoldMarked : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds (.inl query)).run
        ledger = simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
          ((simulateQ ((RegistrationNativeRawAdapter.adapter wire).mapStateTBase
            (RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds))
            (RegistrationNativeInterface.observeFull query)).run ledger) := rfl
    have unfoldLowered : (lowered setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds (.inl query)).run
          (ledger, state) =
        (simulateQ ((flagged ∘ₛ RegistrationNativeRawAdapter.adapter wire).mapStateTBase
          (RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds)).flattenStateT
          (RegistrationNativeInterface.observeFull query)).run (ledger, state) := rfl
    rw [unfoldMarked, unfoldLowered, ← QueryImpl.simulateQ_compose, marked_typed, ← QueryImpl.simulateQ_mapStateTBase_run,
      ← QueryImpl.simulateQ_compose, OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
    simp only [Prod.mk.eta, id_map']
  | inr marker =>
    rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
    have unfoldMarked : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds (.inr marker)).run
        ledger = (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.query (.inr marker) :
          OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed Unit) >>= fun _ => pure ((), ledger) := rfl
    rw [unfoldMarked, simulateQ_bind, simulateQ_spec_query]
    simp only [simulateQ_pure, StateT.run_bind]
    rfl

/-- The flagged tracked run of a marked typed program compiled by the marked lower compiler is the top-level run of the marked client, up to reassociating the ledger. -/
theorem lowered_source {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec X)
    (before : FlagState n KemSK ProviderState P mldsa) :
    (simulateQ markedNative (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile crypto wire serverKeyId bounds work)).run before =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (lowered setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds) work).run
          (RegistrationNativeLedger.empty, before) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, flatten_lowered]

/-- Dropping the call record from the top-level run gives `lowered`. -/
theorem top_erases {X : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec X)
    (before : TopState n KemSK ProviderState P mldsa) (log : List (Step (TopState n KemSK ProviderState P mldsa))) :
    Prod.map id Prod.fst <$> (simulateQ (top setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds) work).run
        (before, log) =
      (simulateQ (lowered setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds) work).run before := by
  refine map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (fun query current => ?_) work (before, log)
  cases query with
  | inl query =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_erases full
      (RegistrationNativeInterface.observeFull query) current.1 current.2
  | inr marker =>
    simp only [top, lowered, StateT.run, map_pure, Prod.map, id_eq]

omit primitive in
/-- A state predicate preserved by every callback is preserved by every simulated program. -/
theorem invariant {κ σ X : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (StateT σ ProbComp)) (holds : σ → Prop)
    (step : ∀ query before, holds before → ∀ result ∈ support ((impl query).run before), holds result.2)
    (work : OracleComp spec X) (before : σ) (start : holds before) (result : X × σ)
    (supported : result ∈ support ((simulateQ impl work).run before)) : holds result.2 := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    exact start
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨reply, reached, continued⟩ := supported
    exact ih reply.1 reply.2 (step query before start reply reached) continued

/-- The FullCompiler handler of the flagged typed callbacks, unfolded to the ledger handler over the adapted typed callbacks. -/
private theorem full_run (query : RegistrationNativeInterface.FullSpec.Domain) (before : TopState n KemSK ProviderState P mldsa) :
    (full query).run before =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (flagged ∘ₛ RegistrationNativeRawAdapter.adapter wire)
          ((RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds query).run before.1)).run
          before.2 := by
  have unfold : (full query).run before =
      (((flagged ∘ₛ RegistrationNativeRawAdapter.adapter wire).mapStateTBase
        (RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds)).flattenStateT query).run
        (before.1, before.2) := rfl
  rw [unfold, QueryImpl.flattenStateT_mapStateTBase_apply_run]

/-- Every full-interface call from an inactive tracker leaves the tracker and the flag unchanged. -/
theorem full_inactive (query : RegistrationNativeInterface.FullSpec.Domain) (before : TopState n KemSK ProviderState P mldsa)
    (inactive : before.2.2.1.active = false) (result : RegistrationNativeInterface.FullSpec.Range query × TopState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((full query).run before)) : result.2.2.2 = before.2.2 := by
  rw [full_run, support_map] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  refine invariant (flagged ∘ₛ RegistrationNativeRawAdapter.adapter wire) (fun state => state.2 = before.2.2) ?_ _ before.2 rfl inner reached
  intro adapted current same reply member
  rw [QueryImpl.apply_compose] at member
  refine invariant flagged (fun state => state.2 = before.2.2) ?_ _ current same reply member
  intro typedQuery typedBefore typedSame typedReply typedMember
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_inactive setup codec route wire sign seed scalar candidate
    provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer typedQuery typedBefore (by rw [typedSame]; exact inactive) typedReply typedMember, typedSame]

/-- A full-interface Build call runs exactly the flagged typed Build at the same native state. -/
theorem full_build (session : Nat) (payload : Option Pqxdh.Bytes) (before : TopState n KemSK ProviderState P mldsa)
    (result : RegistrationNativeInterface.FullSpec.Range (.inl (.inr (.build session payload))) × TopState n KemSK ProviderState P mldsa)
    (supported : result ∈ support ((full (.inl (.inr (.build session payload)))).run before)) :
    ∃ built ∈ support ((flagged (.inr (.build session (RegistrationNativeRawAdapter.application payload)))).run before.2),
      result.2.2 = built.2 := by
  have ledger : (RegistrationNativeLedger.handler crypto (RegistrationNativeWire.ledgerCodec wire) serverKeyId bounds
      (.inl (.inr (.build session payload)))).run before.1 =
      (fun reply => (reply, RegistrationNativeLedger.record before.1 ⟨.inl (.inr (.build session payload)), reply⟩)) <$>
        (RegistrationNativeInterface.Spec.query (.inr (.build session payload)) : OracleComp RegistrationNativeInterface.Spec _) := rfl
  have adapted : (RegistrationNativeRawAdapter.adapter wire (.inr (.build session payload))) =
      RegistrationNativeRawAdapter.responseOption <$> (RegistrationNativeRawAdapter.TypedSpec.query
        (.inr (.build session (RegistrationNativeRawAdapter.application payload))) : OracleComp RegistrationNativeRawAdapter.TypedSpec _) := rfl
  rw [full_run, ledger, simulateQ_map, simulateQ_spec_query, QueryImpl.apply_compose, adapted, simulateQ_map, simulateQ_spec_query,
    StateT.run_map, StateT.run_map, Functor.map_map, Functor.map_map, support_map] at supported
  obtain ⟨built, reached, rfl⟩ := supported
  exact ⟨built, reached, rfl⟩

/-- Every recorded native call from an inactive tracker leaves the tracker and the flag unchanged and only appends to the record. -/
theorem top_inactive (query : RegistrationNativeInterface.Query)
    (before : TopState n KemSK ProviderState P mldsa × List (Step (TopState n KemSK ProviderState P mldsa)))
    (inactive : before.1.2.2.1.active = false) :
    ∀ result ∈ support ((top setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds
      (.inl query)).run before),
    result.2.1.2.2 = before.1.2.2 ∧ ∃ added, result.2.2 = before.2 ++ added := by
  intro result supported
  have recorded : (top setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds (.inl query)).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler full)
        (RegistrationNativeInterface.observeFull query)).run before := rfl
  rw [recorded] at supported
  refine ⟨?_, ?_⟩
  · refine invariant (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler full)
      (fun state => state.1.2.2 = before.1.2.2) ?_ _ before rfl result supported
    intro fullQuery current same reply member
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler, StateT.run, support_map,
      Set.mem_image] at member
    obtain ⟨called, reached, rfl⟩ := member
    exact (full_inactive setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds fullQuery current.1
      (by rw [same]; exact inactive) called reached).trans same
  · obtain ⟨added, appended, _⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_executed full
      (RegistrationNativeInterface.observeFull query) before.1 before.2 result supported
    exact ⟨added, appended⟩

/-- Every material demand of the compiled SDK Build program at the Server state of `state` is selected, for every platform frame. -/
def Good (session : Nat) (payload : Option Pqxdh.Bytes) (state : TopState n KemSK ProviderState P mldsa) : Prop :=
  ∀ frame : PublicState P,
    ((simulateQ (RegistrationNativePlatformServerFrontendCompiler.target (n := n) setup.source keyView failure allocation erased helper sign writer
      reservePeer) ((RegistrationNativePlatformServerFrontendProgram.program session (RegistrationNativeRawAdapter.application payload)).run
        state.2.1.1.1.1.server)).run frame).AllQueriesSatisfy (Protected setup seed scalar candidate)

/-- The recorded native Build call appends one step with the full-interface Build query and the state at the call; when that state is `Good`, an active tracker stays active and `Raised` is preserved. -/
theorem top_build (session : Nat) (payload : Option Pqxdh.Bytes)
    (before : TopState n KemSK ProviderState P mldsa × List (Step (TopState n KemSK ProviderState P mldsa))) :
    ∀ result ∈ support ((top setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds
      (.inl (.inl (.inr (.build session payload))))).run before),
    (∃ added, result.2.2 = before.2 ++ added) ∧
      (∃ step ∈ result.2.2, step.query = .inl (.inr (.build session payload)) ∧ step.before = before.1) ∧
      (before.1.2.2.1.active = true → Raised before.1.2.2 →
        Good setup sign seed scalar candidate mldsa keyView failure allocation reservePeer erased helper writer session payload before.1 →
        result.2.1.2.2.1.active = true ∧ Raised result.2.1.2.2) := by
  intro result supported
  have recorded : (top setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds
      (.inl (.inl (.inr (.build session payload))))).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler full)
        (RegistrationNativeInterface.observeFull (.inl (.inr (.build session payload))))).run before := rfl
  rw [recorded] at supported
  have executed := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.program_executed full
    (RegistrationNativeInterface.observeFull (.inl (.inr (.build session payload)))) before.1 before.2 result supported
  simp only [RegistrationNativeInterface.observeFull, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨called, reached, rfl⟩ := supported
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler, StateT.run, support_map,
    Set.mem_image] at reached
  obtain ⟨inner, innerReached, rfl⟩ := reached
  refine ⟨⟨_, rfl⟩, ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩, ?_⟩
  intro active raisedBefore good
  obtain ⟨built, builtReached, same⟩ := full_build setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner
    selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId
    bounds session payload before.1 inner innerReached
  rw [same]
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.typed_build setup codec route wire sign seed scalar candidate
    provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer session (RegistrationNativeRawAdapter.application payload) before.1.2 active raisedBefore good built builtReached

end Top

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.TopState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.TopState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.lowered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.lowered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.flatten_lowered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.flatten_lowered

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.lowered_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.lowered_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_erases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_erases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.full_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.full_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.full_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.full_build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_inactive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_inactive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.Good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.Good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_build
