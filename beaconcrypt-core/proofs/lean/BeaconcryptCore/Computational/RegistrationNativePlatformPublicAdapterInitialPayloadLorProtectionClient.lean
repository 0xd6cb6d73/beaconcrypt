-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop
/-! Client invariant of the recorded flagged tracked run.

The marked initial-payload client `MarkedClient.compile bit work {}` brackets exactly the native Build of its one accepted challenge with the private markers `true` and `false`, and stores the challenged session as the monitor's selected public target. Run under the recorded top-level handler `LorProtectionTop.top`, this gives the invariant `Inv`: between client calls the tracker is inactive, and whenever the flag is set (a material demand was answered while the tracker was active), the monitor has a selected target, the record contains a full-interface Build of that target's session, and if the compiled SDK Build program at that recorded step's before-state demands only selected material (`LorProtectionTop.Good`), the tracker has a selected slot.

`client_invariant` proves `Inv` for every supported outcome of the recorded run of the compiled client, for every adversary program, from an inactive tracker with the flag cleared. The proof flattens the client's monitor handler into the recorded handler and checks one interface call at a time: ordinary calls never set a marker, so the ghost is unchanged and the monitor's selected target is kept (`ordinary_selected`); a rejected challenge does nothing to the ghost; the accepted challenge starts with the flag cleared (the monitor had no selected target), and `LorProtectionTop.top_build` gives the recorded Build step and the conditional selected slot. There is no premise on the adversary or the run beyond the start state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost Raised Protected FlagState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop (TopState Good top)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)

/-- A stateless simulation only shrinks the support. -/
private theorem simulate_support {ι₁ ι₂ α : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (impl : QueryImpl spec₁ (OracleComp spec₂)) (work : OracleComp spec₁ α) :
    support (simulateQ impl work) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, support_pure, subset_refl]
  | query_bind query next ih =>
      intro result supported
      simp only [simulateQ_query_bind, mem_support_bind_iff] at supported
      obtain ⟨reply, _, member⟩ := supported
      rw [mem_support_bind_iff]
      exact ⟨reply, mem_support_query query reply, ih reply member⟩

/-- Ordinary native-client calls keep the monitor's selected public target. -/
theorem ordinary_selected (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) (before : Monitor) :
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before),
      result.2.selected = before.selected := by
  intro result supported
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary, StateT.run] at supported
  split at supported
  · simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨_, _, rfl⟩ := supported
    rfl
  · simp only [support_map, Set.mem_image] at supported
    obtain ⟨_, _, rfl⟩ := supported
    rfl

section Client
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
    (crypto : Pqxdh.Crypto) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)

local notation "recorded" => top (n := n) setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
  publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds

/-- State of the recorded run: the top-level state and the call record. -/
abbrev LogState (n : Nat) (KemSK ProviderState P : Type) (mldsa : RegistrationNativeMldsa.Source) :=
  TopState n KemSK ProviderState P mldsa × List (Step (TopState n KemSK ProviderState P mldsa))

omit primitive in
/-- The client invariant of the recorded run: an inactive tracker, and a set flag implies a selected target whose recorded Build step, when `Good`, forces a selected slot. -/
def Inv (monitor : Monitor) (state : LogState n KemSK ProviderState P mldsa) : Prop :=
  state.1.2.2.1.active = false ∧
    (state.1.2.2.2 = true → ∃ designation payload, monitor.selected = some designation ∧
      ∃ step ∈ state.2, step.query = .inl (.inr (.build designation.session payload)) ∧
        (Good setup sign seed scalar candidate mldsa keyView failure allocation reservePeer erased helper writer designation.session payload
          step.before → state.1.2.2.1.selected ≠ none))

/-- The recorded handler with the marked client's monitor flattened into its state. -/
noncomputable def joint : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec
    (StateT (Monitor × LogState n KemSK ProviderState P mldsa) ProbComp) :=
  (QueryImpl.mapStateTBase recorded (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)).flattenStateT

/-- One interface call of the joint handler preserves the client invariant. -/
theorem joint_invariant (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (before : Monitor × LogState n KemSK ProviderState P mldsa)
    (holds : Inv setup sign seed scalar candidate mldsa keyView failure allocation reservePeer erased helper writer before.1 before.2) :
    ∀ result ∈ support ((joint setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds bit query).run before),
      Inv setup sign seed scalar candidate mldsa keyView failure allocation reservePeer erased helper writer result.2.1 result.2.2 := by
  intro result supported
  rcases before with ⟨monitor, state⟩
  obtain ⟨inactive, flagged⟩ := holds
  rw [joint, QueryImpl.flattenStateT_mapStateTBase_apply_run, support_map] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  cases query with
  | inl ordinary =>
    have program : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit (.inl ordinary)).run monitor =
        simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
          ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary ordinary).run monitor) := rfl
    rw [program, ← QueryImpl.simulateQ_compose] at reached
    have kept : inner.1.2.selected = monitor.selected := by
      refine ordinary_selected ordinary monitor inner.1 ?_
      refine support_simulateQ_run'_subset (recorded ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward) _ state ?_
      rw [StateT.run'_eq, support_map]
      exact Set.mem_image_of_mem Prod.fst reached
    have ghost := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.invariant
      (recorded ∘ₛ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward)
      (fun current => current.1.2.2 = state.1.2.2 ∧ ∃ added, current.2 = state.2 ++ added) (by
        rintro native current ⟨same, added, appended⟩ reply member
        rw [QueryImpl.apply_compose, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward, simulateQ_spec_query] at member
        obtain ⟨ghostSame, more, moreAppended⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_inactive setup codec
          route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds native current
          (by rw [same]; exact inactive) reply member
        exact ⟨ghostSame.trans same, added ++ more, by rw [moreAppended, appended, List.append_assoc]⟩)
      _ state ⟨rfl, [], (List.append_nil _).symm⟩ inner reached
    obtain ⟨ghostSame, added, appended⟩ := ghost
    refine ⟨by rw [ghostSame]; exact inactive, ?_⟩
    intro set
    rw [ghostSame] at set
    obtain ⟨designation, payload, selected, step, member, queried, good⟩ := flagged set
    refine ⟨designation, payload, kept.trans selected, step, by rw [appended]; exact List.mem_append_left _ member, queried, ?_⟩
    intro isGood
    rw [ghostSame]
    exact good isGood
  | inr challenge =>
    cases challenge with
    | build session left right =>
      have program : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit (.inr (.build session left right))).run
          monitor = (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run monitor := rfl
      have applied : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run monitor =
          RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right monitor := rfl
      rw [program, applied] at reached
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge] at reached
      by_cases accepted : ((!monitor.selected.isSome) = true ∧
          RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
      · rw [ite_eq_left accepted] at reached
        simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
          mem_support_pure_iff, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward] at reached
        obtain ⟨⟨_, started⟩, startedReached, ⟨reply, built⟩, builtReached, ⟨_, closed⟩, closedReached, rfl⟩ := reached
        simp only [top, StateT.run, mem_support_pure_iff, Prod.mk.injEq] at startedReached closedReached
        obtain ⟨-, rfl⟩ := startedReached
        obtain ⟨-, rfl⟩ := closedReached
        have unflagged : state.1.2.2.2 = false := by
          cases flag : state.1.2.2.2 with
          | false => rfl
          | true =>
            obtain ⟨_, _, selected, _⟩ := flagged flag
            have stored : monitor.selected = some _ := selected
            simp only [stored, Option.isSome_some, Bool.not_true, Bool.false_eq_true, false_and] at accepted
        obtain ⟨_, ⟨step, member, queried, stepBefore⟩, raisedStep⟩ :=
          RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_build setup codec route wire sign seed scalar candidate provider
            checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased
            helper writer crypto serverKeyId bounds session ((some (if bit then right else left)).map TranscriptAuthParts.absSlice) _ _ builtReached
        refine ⟨rfl, ?_⟩
        intro set
        refine ⟨_, _, rfl, step, member, queried, ?_⟩
        intro isGood
        rw [stepBefore] at isGood
        exact (raisedStep rfl (fun bad => by simp only [unflagged, Bool.false_eq_true] at bad) isGood).2 set
      · rw [ite_eq_right accepted] at reached
        have pureRun : ∀ {X : Type} (value : X),
            (simulateQ recorded (pure value : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec X)).run state =
              pure (value, state) := fun value => rfl
        rw [pureRun, mem_support_pure_iff] at reached
        subst reached
        exact ⟨inactive, flagged⟩

/-- The client invariant holds on every supported outcome of the recorded run of the compiled marked client, from an inactive tracker with the flag cleared. -/
theorem client_invariant {A : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (before : LogState n KemSK ProviderState P mldsa) (inactive : before.1.2.2.1.active = false) (unflagged : before.1.2.2.2 = false) :
    ∀ result ∈ support ((simulateQ recorded (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit work {})).run before),
      Inv setup sign seed scalar candidate mldsa keyView failure allocation reservePeer erased helper writer result.1.2 result.2 := by
  intro result supported
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    support_map] at supported
  obtain ⟨flat, reached, rfl⟩ := supported
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.invariant
    (joint setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept publicPrekey keyView failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds bit)
    (fun current => Inv setup sign seed scalar candidate mldsa keyView failure allocation reservePeer erased helper writer current.1 current.2)
    (fun query current holds => joint_invariant setup codec route wire sign seed scalar candidate provider checks mldsa selectedOwner selectedAccept
      publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer crypto serverKeyId bounds bit query
      current holds)
    work ({}, before) ⟨inactive, fun set => by simp only [unflagged, Bool.false_eq_true] at set⟩ flat reached

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.ordinary_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.ordinary_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.LogState' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.LogState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.joint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.joint_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.joint_invariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.client_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.client_invariant
