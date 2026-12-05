-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Whole-program ideal common law of the flattened initial-payload handler family.

`LorIdealStepFrame.family bit` is the actual attacker-phase stack of the per-slot initial-payload CTX client in the random-replay CTX semantics (monitor with challenge bit `bit`, parser and legacy ledger, typed frontend, slot tracker, masked backend and World closure, known-key reduction, random-replay receive interpreter). This module proves that every adaptive attacker program run through it has the same masked projected law under both challenge bits, from any two start states with the same projection that satisfy the challenge invariant `Inv`.

`Inv` says that before the challenge is accepted the slot tracker is idle and has recorded no initial-key slot. It holds at the attacker-phase start state of the per-slot client (empty monitor and default tracker), and `preserve` shows that it survives every supported outcome of every query of either family: an accepted challenge sets the monitor's public target, a refused challenge changes only the public transcript, and every ordinary query sends no private marker, so an idle tracker records nothing. The per-query step is assembled by cases on `LorIdealStepFinish.cover`: the non-material queries by `LorIdealStepFrame.step_other`, ordinary Build and the challenge by `LorIdealStepBuild.build_step` (which needs the invariant and the selected-slot identity `selectedSlot = s.val`), and Finish, including every Beacon continuation, by `LorIdealStepFinish.finish_query_step`. Absorption is `LorIdealStepFrame.absorb`. The whole-program statement `family_common` is `LorIdealCommonInvariant.masked_projection_inv` applied to these facts. Every statement is an exact equality, an equality in distribution or a support fact; no cryptographic assumption, loss term or execution premise is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame (View project bad Unmarked)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildService (Context)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- The challenge invariant on projected states: before the challenge is accepted, the slot tracker is idle and has recorded no slot. -/
def Inv {source : RegistrationNativeMldsa.Source} (state : View n KemSK ProviderState source P) : Prop :=
  state.1.selected = none → state.2.2.2.1.2.active = false ∧ state.2.2.2.1.2.selected = none

/-! ### Layer preservation facts -/

private theorem trivial_preserves {J T : Type} {lower : OracleSpec.{0,0} J} (g : QueryImpl lower (StateT T ProbComp))
    (ok : J → Prop) : Preserves g (fun _ => True) ok := fun _ _ _ _ _ _ => trivial

private theorem trivial_layer {I J S : Type} {upper : OracleSpec.{0,0} I} {lower : OracleSpec.{0,0} J}
    (h : QueryImpl upper (StateT S (OracleComp lower))) (ok : I → Prop) (low : J → Prop)
    (safe : ∀ query, ok query → ∀ state, AllQueriesSatisfy ((h query).run state) low) :
    LayerPreserves h (fun _ => True) ok low := fun query admissible state _ => ⟨safe query admissible state, fun _ _ => trivial⟩

/-- An unmarked callback leaves an idle tracker with no recorded slot unchanged, over every lower closure. -/
theorem tracker_empty {S T : Type} {lower : OracleSpec.{0,0} T}
    (close : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp lower))) :
    LayerPreserves (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler close)
      (fun state => state.2.active = false ∧ state.2.selected = none) Unmarked (fun _ => True) := by
  rintro (query | active) admissible state ⟨idle, empty⟩
  · refine ⟨true_safe _, ?_⟩
    intro result member
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run, support_map,
      Set.mem_image] at member
    obtain ⟨inner, -, rfl⟩ := member
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.annotate_idle query inner.1 state.2 idle]
    exact ⟨idle, empty⟩
  · exact admissible.elim

/-- Every ordinary monitor query is forwarded as native calls only, without a private marker, from every monitor state. -/
theorem monitor_ordinary (bit : Bool) :
    LayerPreserves (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit) (fun _ => True) Unmarked
      Unmarked := by
  apply trivial_layer
  rintro (query | challenge) admissible before
  · exact simulate_safe _ (fun _ => True) Unmarked (fun native _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec) (.inl native)
        Unmarked).mpr trivial) _ (true_safe _)
  · exact admissible.elim

/-- Every supported outcome of an accepted challenge carries a selected public target. -/
theorem challenge_selected (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor)
    (accepted : (!before.selected.isSome) = true ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) :
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run before),
      result.2.selected.isSome = true := by
  intro result member
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_left accepted,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at member
  obtain ⟨_, _, _, _, _, _, rfl⟩ := member
  rfl

/-- A refused challenge changes only the monitor's public transcript and calls nothing below the monitor. -/
theorem challenge_refused (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor)
    (refused : ¬ ((!before.selected.isSome) = true ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit (.inr (.build session left right))).run before =
      pure (none, { before with transcript := before.transcript ++
        [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none] }) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_right refused]

section Family
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)

local notation "LEDGER" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode
local notation "FAMILY" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode

/-- The lower stack below the monitor keeps an idle tracker with no recorded slot on every unmarked call. -/
theorem lower_empty :
    Preserves LEDGER
      (fun state : RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
        Context n KemSK ProviderState) => True ∧ (True ∧ ((state.2.2.1.2.active = false ∧ state.2.2.1.2.selected = none) ∧
          (True ∧ True)))) Unmarked :=
  stack_preserves (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger_preserves setup.source.crypto wire
      serverKeyId bounds)
    (stack_preserves (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend_preserves
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept
          (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
          knownKeys placeholder))
      (stack_preserves (tracker_empty (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire
          sign seed scalar candidate provider nonces))
        (stack_preserves (trivial_layer (AdaptiveCtxDynamicKnownKeys.reductionImpl setup.source.crypto) (fun _ => True) (fun _ => True)
            (fun _ _ _ => true_safe _))
          (trivial_preserves (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) (fun _ => True)))))

/-- The challenge invariant survives every supported outcome of every query of either family. -/
theorem preserve (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (state : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (start : Inv (project state)) :
    ∀ result ∈ support ((FAMILY bit query).run state), Inv (project result.2) := by
  intro result member
  by_cases chosen : state.1.selected.isSome = true
  · have chain := stack_preserves (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.monitor_preserves bit)
      (trivial_preserves LEDGER Unmarked)
    obtain ⟨kept, -⟩ := chain query trivial state ⟨chosen, trivial⟩ result member
    intro unselected
    have : result.2.1.selected = none := unselected
    rw [this] at kept
    exact absurd kept (by decide)
  · have unselected : state.1.selected = none := Option.not_isSome_iff_eq_none.mp chosen
    obtain ⟨idle, empty⟩ := start unselected
    rcases query with ordinary | ⟨session, left, right⟩
    · have chain := stack_preserves (monitor_ordinary bit)
        (lower_empty setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
          failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
          serverKeyId bounds decode)
      obtain ⟨-, -, -, ⟨idle', empty'⟩, -⟩ :=
        chain (.inl ordinary) trivial state ⟨trivial, trivial, trivial, ⟨idle, empty⟩, trivial, trivial⟩ result member
      exact fun _ => ⟨idle', empty'⟩
    · by_cases accepted : ((!state.1.selected.isSome) = true ∧
          RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
      · rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family, stack_apply, support_map] at member
        obtain ⟨inner, reached, rfl⟩ := member
        have selected := challenge_selected bit session left right state.1 accepted inner.1
          (simulated_value LEDGER _ state.2 inner reached)
        intro unselected'
        have : inner.1.2.selected = none := unselected'
        rw [this] at selected
        exact absurd selected (by decide)
      · rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family, stack_apply,
          challenge_refused bit session left right state.1 accepted] at member
        simp only [simulateQ_pure, StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at member
        subst member
        exact fun _ => ⟨idle, empty⟩

/-- The masked per-query step for every query from every good invariant state, assembled from the non-material, Build and Finish steps. -/
theorem step (s : Slot n) (chosen : selectedSlot = s.val) (bit bit' : Bool)
    (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (start : Inv (project state)) (same : project state = project state') :
    maskOut (bad s) <$> Prod.map id project <$> (FAMILY bit query).run state =ᵈ
      maskOut (bad s) <$> Prod.map id project <$> (FAMILY bit' query).run state' := by
  rcases RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.cover query with other | build | finish
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.step_other setup checks codec route wire source sign seed
      scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode s bit bit' query other state state' same
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.build_step setup checks codec route wire source sign seed
      scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode s chosen bit bit' query build state state' same
      (fun unselected => (start unselected).2)
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_query_step setup checks codec route wire source
      sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode s bit bit' query finish state state'
      same

/-- Whole-program ideal common law of the flattened family: every adaptive attacker program has the same masked projected law under both challenge bits, from any two start states with the same projection that satisfy the challenge invariant, when the frontend's selected index is the analysed slot. -/
theorem family_common (s : Slot n) (chosen : selectedSlot = s.val) (bit bit' : Bool) {α : Type}
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec α)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (start : Inv (project state)) (same : project state = project state') :
    maskOut (bad s) <$> Prod.map id project <$> (simulateQ (FAMILY bit) work).run state =ᵈ
      maskOut (bad s) <$> Prod.map id project <$> (simulateQ (FAMILY bit') work).run state' :=
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant.masked_projection_inv
    (fun b => FAMILY b) project (bad s) Inv
    (fun b q x ended => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.absorb setup checks codec route wire source
      sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode s b q x ended)
    (fun b q x good _ => preserve setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys
      placeholder serverKeyId bounds decode b q x good)
    (fun b b' q x x' good equal _ => step setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys
      placeholder serverKeyId bounds decode s chosen b b' q x x' good equal)
    work bit bit' state state' start same

end Family

#guard_full_output_values family_common includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuild.build_step,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_query_step, RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.step_other,
  RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.absorb, RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonInvariant.masked_projection_inv, preserve]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.Inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.Inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.tracker_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.tracker_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.monitor_ordinary' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.monitor_ordinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.challenge_selected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.challenge_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.challenge_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.challenge_refused

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.lower_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.lower_empty

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.preserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.preserve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.family_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealCommonFamily.family_common
