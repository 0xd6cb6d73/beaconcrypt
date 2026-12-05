-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend
/-! Selected seals of one public callback of the current initial-payload frontend.

The frontend talks to its closure through demand requests (a full key-schedule input message, answered by a known output, a hidden slot/nonce reference, or a refusal) and through the dynamic CTX interface, whose selected seal requests reach the per-slot CTX challenger. This module classifies these two kinds of frontend requests as events (`frontEvent`) and proves, for every typed callback and every supported path with arbitrary closure answers (`handler_block`):

* a Build callback emits at most one selected seal, and each selected seal is immediately preceded by a demand whose answer was a hidden reference at the selected slot (`Good`);
* Finish and every other callback emit no selected seal at all.

The Build part follows the literal extracted Server frontend program: only its service leaf demands material, and the masked stage compiler reaches the selected sealing client only after a hidden reply at the selected slot; known and nonselected material use the literal public source branches. The Finish part uses the seal-free Finish bill of `LorNonceSessionsFinish`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhRecordLiftInterface (WorldSpec EnvEffects)
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice Reference)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (Traces traces_pure traces_bind traces_query
  traces_query_bind traces_map count_le simulate_subset traces_silent closed_run)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish (SealClass FinishSeal StageSeal)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds (StagePrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds (ServerPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {n : Nat} {P E ι KemSK A : Type} {base : OracleSpec ι}

/-- The two frontend requests the nonce argument tracks: a material demand with its reply, and a selected seal request. -/
inductive Event (n : Nat) where
  | demand (message : RegistrationNativeRelatedFamily.Message) (reply : Option (Choice n))
  | seal (input : CtxRomAuth.CtxSealInput)

def Event.isSeal : Event n → Bool
  | .seal _ => true
  | .demand _ _ => false

/-- A demand answered by a hidden reference at the selected slot. -/
def hiddenAt (selectedSlot : Nat) : Event n → Bool
  | .demand _ (some (.hidden reference)) => decide (reference.slot.val = selectedSlot)
  | _ => false

/-- The selected seal request carried by a dynamic CTX query, if it is one. -/
def sealOf : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Option CtxRomAuth.CtxSealInput
  | .inl (.inl (.inr (.inr input))) => some input
  | _ => none

theorem sealOf_class (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (input : CtxRomAuth.CtxSealInput)
    (carried : sealOf query = some input) : SealClass query := by
  rcases query with ((coin | (hash | sealed)) | raw) | known <;>
    simp_all [sealOf, AdaptiveCtxDynamicKnownBounds.TargetClass, AdaptiveCtxQueryBounds.SourceSeal]

def stageEvent : (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain) → (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Range query → Option (Event n)
  | .inl _, _ => none
  | .inr query, _ => (sealOf query).map Event.seal

def serverEvent : (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain) → (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Range query → Option (Event n)
  | .inl message, reply => some (.demand message reply)
  | .inr query, answer => stageEvent query answer

/-- Events of the frontend/closure interface: material demands and selected seal requests. -/
def frontEvent : (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain) → (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query → Option (Event n)
  | .inl (.inr message), reply => some (.demand message reply)
  | .inr (.inr query), _ => (sealOf query).map Event.seal
  | _, _ => none

/-- Every selected seal of the list is immediately preceded by a demand with a hidden reply at the selected slot. -/
def Good (selectedSlot : Nat) : Option (Event n) → List (Event n) → Prop
  | _, [] => True
  | previous, event :: rest =>
      (event.isSeal = true → ∃ earlier, previous = some earlier ∧ hiddenAt selectedSlot earlier = true) ∧
        Good selectedSlot (some event) rest

theorem good_of_count (selectedSlot : Nat) (events : List (Event n)) :
    ∀ (previous : Option (Event n)), events.countP Event.isSeal = 0 → Good selectedSlot previous events := by
  induction events with
  | nil => intro _ _; trivial
  | cons event rest ih =>
    intro _ zero
    rw [List.countP_cons] at zero
    refine ⟨fun sealed => ?_, ih (some event) (by omega)⟩
    simp only [sealed, ite_true] at zero
    omega

theorem good_none (selectedSlot : Nat) (events : List (Event n)) (previous : Option (Event n))
    (good : Good selectedSlot none events) : Good selectedSlot previous events := by
  cases events with
  | nil => trivial
  | cons event rest =>
    refine ⟨fun sealed => ?_, good.2⟩
    obtain ⟨_, impossible, _⟩ := good.1 sealed
    cases impossible

theorem good_append (selectedSlot : Nat) (first second : List (Event n)) :
    ∀ (previous : Option (Event n)),
      Good selectedSlot previous first → Good selectedSlot none second → Good selectedSlot previous (first ++ second) := by
  induction first with
  | nil => intro previous _ later; exact good_none selectedSlot second previous later
  | cons event rest ih => intro previous earlier later; exact ⟨earlier.1, ih (some event) earlier.2 later⟩

private theorem good_service (selectedSlot : Nat) (message : RegistrationNativeRelatedFamily.Message) (reply : Option (Choice n))
    (events : List (Event n)) (sealsOnly : ∀ event ∈ events, event.isSeal = true)
    (counted : events.countP Event.isSeal ≤ (if hiddenAt selectedSlot (.demand message reply) = true then 1 else 0)) :
    Good selectedSlot none (.demand message reply :: events) := by
  simp only [Good]
  refine ⟨fun impossible => by simp only [Event.isSeal, Bool.false_eq_true] at impossible, ?_⟩
  match events, sealsOnly, counted with
  | [], _, _ => trivial
  | [event], sealsOnly, counted =>
    simp only [Good, and_true]
    refine fun _ => ⟨_, rfl, ?_⟩
    have sealed := sealsOnly event (List.mem_singleton_self event)
    simp only [List.countP_cons, List.countP_nil, sealed, ite_true, Nat.zero_add] at counted
    by_contra missing
    simp only [Bool.not_eq_true] at missing
    simp only [missing, Bool.false_eq_true, ite_false] at counted
    omega
  | first :: second :: rest, sealsOnly, counted =>
    have one := sealsOnly first (by simp)
    have two := sealsOnly second (by simp)
    simp only [List.countP_cons, one, two, ite_true] at counted
    split at counted <;> omega

/-- A program of the stage interface emits only selected seals. -/
private theorem stage_only {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    ∀ z ∈ Traces stageEvent work, ∀ event ∈ z.2, event.isSeal = true := by
  intro z member event present
  have counted := count_le stageEvent (fun _ => False) (fun event => !event.isSeal)
    (fun query answer emitted produced bad => by
      rcases query with _ | query
      · cases produced
      · simp only [stageEvent] at produced
        cases carried : sealOf query with
        | none => simp only [carried, Option.map_none, reduceCtorEq] at produced
        | some input =>
          simp only [carried, Option.map_some, Option.some.injEq] at produced
          subst produced
          simp only [Event.isSeal, Bool.not_true, Bool.false_eq_true] at bad) 0 work (isQueryBoundP_false work 0) z member
  rw [Nat.le_zero, List.countP_eq_zero] at counted
  simpa only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] using counted event present

/-- Stage seals are bounded by the private stage-request bill. -/
private theorem stage_count {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) (budget : Nat)
    (bounded : work.IsQueryBoundP StagePrivate budget) :
    ∀ z ∈ Traces stageEvent work, z.2.countP Event.isSeal ≤ budget :=
  count_le stageEvent StagePrivate Event.isSeal
    (fun query answer emitted produced _ => by
      rcases query with _ | query
      · cases produced
      · simp only [stageEvent] at produced
        cases carried : sealOf query with
        | none => simp only [carried, Option.map_none, reduceCtorEq] at produced
        | some input =>
          exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private query
            (sealOf_class query input carried)) budget work bounded

private theorem stage_embed {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) X) :
    ∀ z ∈ Traces serverEvent (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage work), z ∈ Traces stageEvent work :=
  simulate_subset stageEvent serverEvent RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage (fun query y member => by
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.stage, traces_query] at member
    exact congrArg Prod.snd member) work

variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (placeholder : ratchet.RatchetMaterial)

private theorem branch_zero (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (choice : Choice n)
    (other : hiddenAt selectedSlot (.demand message (some choice)) = false) (before : PublicState P) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice).run before).IsQueryBoundP
      StagePrivate 0 := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.known, StateT.run_map, isQueryBoundP_map_iff]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower _ before
  | hidden reference =>
    have different : reference.slot.val ≠ selectedSlot := by simpa only [hiddenAt, decide_eq_false_iff_not] using other
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right different, RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.other, StateT.run_map, isQueryBoundP_map_iff]
    exact RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.lower _ before

/-- Known and nonselected material run the literal public source branches: no private stage request. -/
private theorem dispatch_zero (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (message : RegistrationNativeRelatedFamily.Message) (choice : Choice n)
    (other : hiddenAt selectedSlot (.demand message (some choice)) = false) (before : PublicState P × Bool) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch source view failure allocation erased helper sign writer selectedSlot knownKeys control initial placeholder choice).run before).IsQueryBoundP
      StagePrivate 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch, StateT.run, isQueryBoundP_map_iff] using
    branch_zero source view failure allocation erased helper sign writer selectedSlot knownKeys placeholder control initial message choice other before.1

omit primitive in
private theorem server_count {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) X) (budget : Nat)
    (bounded : work.IsQueryBoundP ServerPrivate budget) :
    ∀ z ∈ Traces serverEvent work, z.2.countP Event.isSeal ≤ budget :=
  count_le serverEvent ServerPrivate Event.isSeal
    (fun query answer emitted produced sealed => by
      rcases query with message | (_ | query)
      · cases produced
        cases sealed
      · cases produced
      · simp only [serverEvent, stageEvent] at produced
        cases carried : sealOf query with
        | none => simp only [carried, Option.map_none, reduceCtorEq] at produced
        | some input =>
          exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private query
            (sealOf_class query input carried)) budget work bounded

/-- One leaf of the extracted Server frontend: a seal only right after a hidden demand reply at the selected slot. -/
theorem target_good (query : RegistrationNativePlatformServerFrontendProgram.Spec.Domain) (before : PublicState P × Bool) :
    ∀ y ∈ Traces serverEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder query).run before), Good selectedSlot none y.2 := by
  intro y member
  cases query with
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left] at member
    rw [traces_query_bind] at member
    obtain ⟨choice, w, later, rfl⟩ := member
    cases choice with
    | none =>
      simp only [StateT.run_pure, traces_pure] at later
      rw [later]
      exact good_of_count selectedSlot _ none rfl
    | some choice =>
      have staged := stage_embed _ w later
      apply good_service selectedSlot message (some choice) w.2 (stage_only _ w staged)
      by_cases hit : hiddenAt selectedSlot (.demand message (some choice)) = true
      · simp only [hit, ite_true]
        exact stage_count _ 1 (RegistrationNativePlatformPublicAdapterInitialPayloadStagePrivateBounds.dispatch source view failure allocation
          erased helper sign writer selectedSlot knownKeys control initial placeholder choice before) w staged
      · simp only [hit, Bool.false_eq_true, ite_false]
        exact stage_count _ 0 (dispatch_zero source view failure allocation erased helper sign writer selectedSlot knownKeys placeholder
          control initial message choice (by simpa only [Bool.not_eq_true] using hit) before) w staged
  | adHash pending =>
    apply good_of_count selectedSlot _ none
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target (n := n) source view failure allocation erased helper
      sign writer reserve selectedSlot knownKeys placeholder (.adHash pending) before
    simp only [RegistrationNativePlatformServerMaterialCaps.IsService, ite_false] at bill
    exact Nat.le_zero.mp (server_count _ 0 bill y member)
  | pin current =>
    apply good_of_count selectedSlot _ none
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target (n := n) source view failure allocation erased helper
      sign writer reserve selectedSlot knownKeys placeholder (.pin current) before
    simp only [RegistrationNativePlatformServerMaterialCaps.IsService, ite_false] at bill
    exact Nat.le_zero.mp (server_count _ 0 bill y member)
  | reserve =>
    apply good_of_count selectedSlot _ none
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target (n := n) source view failure allocation erased helper
      sign writer reserve selectedSlot knownKeys placeholder .reserve before
    simp only [RegistrationNativePlatformServerMaterialCaps.IsService, ite_false] at bill
    exact Nat.le_zero.mp (server_count _ 0 bill y member)
  | present keyId =>
    apply good_of_count selectedSlot _ none
    have bill := RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.target (n := n) source view failure allocation erased helper
      sign writer reserve selectedSlot knownKeys placeholder (.present keyId) before
    simp only [RegistrationNativePlatformServerMaterialCaps.IsService, ite_false] at bill
    exact Nat.le_zero.mp (server_count _ 0 bill y member)
/-- The whole extracted one-use Build program: every seal right after its hidden demand reply. -/
theorem build_good (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationServerMaterialFrontend.State) (before : PublicState P × Bool) :
    ∀ y ∈ Traces serverEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build (n := n) source view failure allocation erased helper sign writer reserve
      selectedSlot knownKeys placeholder handle application front).run before), Good selectedSlot none y.2 :=
  closed_run serverEvent (Good selectedSlot none) trivial
    (fun first second earlier later => good_append selectedSlot first second none earlier later)
    (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder)
    (target_good source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder)
    _ before

/-- A selected seal request of the frontend/closure interface. -/
def FrontSeal : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain → Prop
  | .inr (.inr query) => SealClass query
  | _ => False

instance instDecidableFrontSeal : DecidablePred (FrontSeal (n := n) (KemSK := KemSK)) := fun query => by
  rcases query with _ | (_ | _) <;> simp only [FrontSeal] <;> infer_instance

omit primitive in
private theorem front_count {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) X) (budget : Nat)
    (bounded : work.IsQueryBoundP FrontSeal budget) :
    ∀ z ∈ Traces frontEvent work, z.2.countP Event.isSeal ≤ budget :=
  count_le frontEvent FrontSeal Event.isSeal
    (fun query answer emitted produced sealed => by
      rcases query with (_ | message) | (_ | query)
      · cases produced
      · cases produced
        cases sealed
      · cases produced
      · simp only [frontEvent] at produced
        cases carried : sealOf query with
        | none => simp only [carried, Option.map_none, reduceCtorEq] at produced
        | some input => exact sealOf_class query input carried) budget work bounded

omit primitive in
private theorem world_free {X : Type} (work : OracleComp (WorldSpec n) X) :
    (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world (KemSK := KemSK)) work).IsQueryBoundP FrontSeal 0 := by
  apply RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0)
  intro query
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, isQueryBoundP_query_iff, FrontSeal, false_implies]

omit primitive in
private theorem world_silent {X : Type} (work : OracleComp (WorldSpec n) X) :
    ∀ z ∈ Traces frontEvent (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world (KemSK := KemSK)) work), z.2 = [] := by
  intro z member
  exact traces_silent (fun (_ : (WorldSpec n).Domain) _ => (none : Option (Event n))) (fun _ _ => rfl) work z
    (simulate_subset (fun _ _ => none) frontEvent RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world (fun query y traced => by
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, traces_query] at traced
      exact congrArg Prod.snd traced) work z member)

omit primitive in
/-- Frontend server requests carry exactly their Stage-server events. -/
private theorem server_embed {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) X) :
    ∀ z ∈ Traces frontEvent (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (KemSK := KemSK)) work), z ∈ Traces serverEvent work :=
  simulate_subset serverEvent frontEvent RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (fun query y traced => by
    rcases query with message | (effect | query)
    · rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, traces_query] at traced
      exact congrArg Prod.snd traced
    · rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage] at traced
      exact world_silent _ y traced
    · rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.ctx, traces_query] at traced
      exact congrArg Prod.snd traced) work

/-- One complete Build callback: at most one selected seal, each right after a hidden demand reply at the selected slot. -/
theorem build_block (setup : Setup base KemSK) (mldsa : RegistrationNativeMldsa.Source)
    (reservePeer : StateT P ProbComp Bool) (handle : Nat) (application : Option (Slice U8)) (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :
    ∀ z ∈ Traces frontEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) setup mldsa sign view failure allocation reservePeer erased helper writer
      selectedSlot knownKeys placeholder handle application).run before), Good selectedSlot none z.2 ∧ z.2.countP Event.isSeal ≤ 1 := by
  intro z member
  have lifted := server_embed _ z member
  have counted := server_count _ 1 (RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.native setup.source view failure
    allocation erased helper sign writer reservePeer selectedSlot knownKeys placeholder handle application before) z lifted
  refine ⟨?_, counted⟩
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run] at lifted
  rw [traces_map] at lifted
  obtain ⟨y, traced, rfl⟩ := lifted
  exact build_good setup.source view failure allocation erased helper sign writer reservePeer selectedSlot knownKeys placeholder
    handle application _ _ y traced

omit primitive in
private theorem original_free (query : (RegistrationNativePublicFrontend.Spec n KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original (KemSK := KemSK) query).IsQueryBoundP FrontSeal 0 := by
  rcases query with (message | ((message | common) | kem)) | record <;>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, isQueryBoundP_pure, isQueryBoundP_query_iff, FrontSeal, false_implies]

omit primitive in
private theorem lower_free (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower (KemSK := KemSK) query).IsQueryBoundP FrontSeal 0 := by
  cases query with
  | inl query => exact original_free query
  | inr coin => exact world_free _

omit primitive in
private theorem prefix_free (setup : Setup base KemSK) (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ownerScalar query).IsQueryBoundP FrontSeal 0 := by
  rcases query with ⟨message | ((message | common) | kem), excluded⟩
  · cases ownerScalar with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      exact original_free _
    | some ownerScalar =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      cases RegistrationNativeLocalMessage.materialize setup.joint setup.dh ownerScalar message with
      | none => exact isQueryBoundP_pure _ _ _
      | some message => exact original_free _
  · exact (excluded trivial).elim
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    exact original_free _
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    exact RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0) (fun routed => original_free _)

omit primitive in
private theorem finish_query (setup : Setup base KemSK) (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar query).IsQueryBoundP FrontSeal (if FinishSeal query then 1 else 0) := by
  rcases query with query | (message | (effect | query))
  · exact (prefix_free setup ownerScalar query).mono (Nat.zero_le _)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, isQueryBoundP_query_iff, FrontSeal, false_implies]
  · exact (world_free _).mono (Nat.zero_le _)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage, RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.ctx, isQueryBoundP_query_iff, FrontSeal, FinishSeal,
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.StageSeal]
    intro sealed
    simp only [sealed, ite_true, Nat.zero_lt_one]

omit primitive in
/-- One complete Finish callback issues no selected seal. -/
theorem finish_block (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (mldsa : RegistrationNativeMldsa.Source)
    (index : Nat) (packet : Option registration.ResponsePacket) (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :
    ∀ z ∈ Traces frontEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish (n := n) setup wire mldsa selectedSlot knownKeys index packet).run before),
      z.2.countP Event.isSeal = 0 := by
  intro z member
  apply Nat.le_zero.mp
  apply front_count _ 0 _ z member
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run]
  cases before.1.1.beacons[index]? with
  | none => exact isQueryBoundP_pure _ _ _
  | some owner =>
    simp only [isQueryBoundP_map_iff]
    exact RawCtxSourceOpen.simulate_bound _ FinishSeal _ _ 0
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.finish setup wire selectedSlot knownKeys packet owner.view
        before.1.1.environment) (finish_query setup owner.scalar)

/-- Every other typed callback (creation, bundles, acceptance, public hashes, ordinary sends and receives, coins) issues no selected seal. -/
theorem other_block (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :
    ∀ z ∈ Traces frontEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before), z.2.countP Event.isSeal = 0 := by
  intro z member
  apply Nat.le_zero.mp
  apply front_count _ 0 _ z member
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other, StateT.run, isQueryBoundP_map_iff]
  exact RawCtxSourceOpen.simulate_bound _ (fun _ => False) _ _ 0 (isQueryBoundP_false _ 0) (fun query => lower_free query)

/-- Whether a typed callback is a Server Build. -/
def isBuild : RegistrationNativeRawAdapter.TypedSpec.Domain → Bool
  | .inr (.build _ _) => true
  | _ => false

-- Keep fallback matching at its proved source boundary instead of expanding the complete transcript encoder.
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other

/-- Every typed callback of the current frontend: Build emits at most one selected seal, each right after a hidden demand reply at the selected slot; all other callbacks emit no selected seal. -/
theorem handler_block (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (mldsa : RegistrationNativeMldsa.Source) (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P) :
    ∀ z ∈ Traces frontEvent ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run before),
      Good selectedSlot none z.2 ∧ z.2.countP Event.isSeal ≤ (if isBuild query then 1 else 0) := by
  intro z member
  have free : z.2.countP Event.isSeal = 0 → Good selectedSlot none z.2 ∧ z.2.countP Event.isSeal ≤ (if isBuild query then 1 else 0) :=
    fun zero => ⟨good_of_count selectedSlot z.2 none zero, by omega⟩
  cases query with
  | inl coin =>
    exact free (other_block view failure allocation erased helper sign writer setup checks wire mldsa selectedOwner selectedAccept publicPrekey
      reserveRegistration reservePeer reserveFrame (.inl coin) before z member)
  | inr command =>
    cases command with
    | build handle application =>
      simpa only [isBuild, ite_true] using
        build_block view failure allocation erased helper sign writer selectedSlot knownKeys placeholder setup mldsa reservePeer
          handle application before z member
    | finish index packet =>
      exact free (finish_block selectedSlot knownKeys setup wire mldsa index packet before z member)
    | create _ _ _ | bundle _ | accept _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ =>
      exact free (other_block view failure allocation erased helper sign writer setup checks wire mldsa selectedOwner selectedAccept publicPrekey
        reserveRegistration reservePeer reserveFrame _ before z member)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Event' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Event

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Event.isSeal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Event.isSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.hiddenAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.hiddenAt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.sealOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.sealOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.sealOf_class' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.sealOf_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.stageEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.stageEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.serverEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.serverEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.frontEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.frontEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Good' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.Good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.good_of_count' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.good_of_count

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.good_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.good_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.good_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.good_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.target_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.target_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.build_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.build_good

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.FrontSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.FrontSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.instDecidableFrontSeal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.instDecidableFrontSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.build_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.build_block

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.finish_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.finish_block

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.other_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.other_block

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.isBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.isBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.handler_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend.handler_block
