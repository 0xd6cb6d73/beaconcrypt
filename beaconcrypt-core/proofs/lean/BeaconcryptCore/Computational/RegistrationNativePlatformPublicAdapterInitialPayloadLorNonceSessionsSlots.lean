-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger
/-! Every logged hidden demand reply names the slot of one selected full key-schedule input.

The initial-payload closure answers a prepared material demand whose full input bytes are candidate-selected (`SelectiveHiddenService.selected`: inside the target family and carrying the KEM word `candidate`) with a hidden reference to the slot reserved for exactly those bytes (`MaskedDemand.reserve`). A slot is reserved at most once, for one byte string, and never changes afterwards.

This module proves the invariant `Slots` of the private event log of `LorNonceSessionsChallenger` and the closure's eager material state: the slot map is injective and bounded by the allocation counter, and for every logged demand with a hidden reply there are literal full input bytes of its message that are selected and mapped to the reply's slot (`slots`). It holds for every adaptive program over the logged tracker, on every supported path, including refused, unprepared, known and nonselected demands, preparation, World and CTX requests. Consequently two logged hidden replies at one slot come from the same selected full input (`same_bytes`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event frontEvent sealOf)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger (trackedLogged)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace (invariant support_simulate_subset)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
local notation "MD" => RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

/-- The slot invariant of the eager material state and the private event log. -/
structure Slots (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (keys : MD n) (log : List (Event n)) : Prop where
  injective : ∀ first second slot, keys.slots first = some slot → keys.slots second = some slot → first = second
  bounded : ∀ bytes slot, keys.slots bytes = some slot → slot.val < keys.next
  logged : ∀ message reference, Event.demand message (some (.hidden reference)) ∈ log →
    ∃ bytes, inputOf message = some bytes ∧ keys.slots bytes = some reference.slot ∧
      RegistrationNativeSelectiveHiddenService.selected inside candidate bytes = true

/-- An event that is not a demand with a hidden reply. -/
def Plain (event : Event n) : Prop := ∀ message reference, event ≠ .demand message (some (.hidden reference))

theorem slots_initial (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    Slots (n := n) inputOf inside candidate RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.initial [] :=
  ⟨(fun _ _ _ found => by cases found), (fun _ _ found => by cases found), (fun _ _ member => by cases member)⟩

private theorem slots_frame {inputOf : Message → Option Pqxdh.Bytes} {inside : Pqxdh.Bytes → Bool}
    {candidate : PqxdhKemIndCca.MlKemSharedSecret} {keys after : MD n} {log : List (Event n)}
    (holds : Slots inputOf inside candidate keys log) (sameSlots : after.slots = keys.slots) (sameNext : after.next = keys.next)
    (extra : List (Event n)) (plain : ∀ event ∈ extra, Plain event) :
    Slots inputOf inside candidate after (log ++ extra) := by
  refine ⟨fun first second slot one two => ?_, fun bytes slot found => ?_, fun message reference member => ?_⟩
  · rw [sameSlots] at one two
    exact holds.injective first second slot one two
  · rw [sameSlots] at found
    rw [sameNext]
    exact holds.bounded bytes slot found
  · rcases List.mem_append.mp member with old | new
    · rw [sameSlots]
      exact holds.logged message reference old
    · exact (plain _ new message reference rfl).elim

private theorem plain_none (message : Message) : Plain (.demand message (none : Option (RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n))) :=
  fun _ _ same => by cases same

private theorem plain_known (message : Message) (output : PqxdhServerAuthKeySchedule.Output) :
    Plain (.demand message (some (RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice.known (n := n) output))) :=
  fun _ _ same => by cases same

/-- One material demand preserves the slot invariant through every branch of the eager service. -/
theorem demand_slots (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (inputOf : Message → Option Pqxdh.Bytes)
    (inside : Pqxdh.Bytes → Bool) (candidate : PqxdhKemIndCca.MlKemSharedSecret) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (message : Message) (keys : MD n) (log : List (Event n)) (holds : Slots inputOf inside candidate keys log)
    (result : Option (RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n) × MD n)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand source inputOf inside
      candidate nonces message).run keys)) :
    Slots inputOf inside candidate result.2 (log ++ [.demand message result.1]) := by
  change result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand source inputOf inside
    candidate nonces message keys) at supported
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.demand] at supported
  have single (reply : Option (RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n)) (plain : Plain (.demand message reply)) :
      ∀ event ∈ [Event.demand message reply], Plain event := by
    intro event member
    rw [List.mem_singleton] at member
    rw [member]
    exact plain
  split at supported
  · rename_i prepared
    cases realized : inputOf message with
    | none =>
      simp only [realized, mem_support_pure_iff] at supported
      subst supported
      exact slots_frame (after := _) holds (by rfl) (by rfl) _ (single none (plain_none message))
    | some bytes =>
      simp only [realized] at supported
      split at supported
      · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.known, StateT.run, support_map,
          Set.mem_image] at supported
        obtain ⟨inner, reached, rfl⟩ := supported
        split at reached
        · simp only [mem_support_pure_iff] at reached
          subst reached
          exact slots_frame (after := _) holds (by rfl) (by rfl) _ (single _ (plain_known message _))
        · simp only [support_map, Set.mem_image] at reached
          obtain ⟨output, _, rfl⟩ := reached
          exact slots_frame (after := _) holds (by rfl) (by rfl) _ (single _ (plain_known message _))
      · split at supported
        · rename_i _ chosen
          simp only [mem_support_pure_iff] at supported
          subst supported
          simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.reserve]
          cases found : keys.slots bytes with
          | some slot =>
            simp only [Option.map_some]
            refine ⟨holds.injective, holds.bounded, fun message' reference member => ?_⟩
            rcases List.mem_append.mp member with old | new
            · exact holds.logged message' reference old
            · simp only [List.mem_singleton, Event.demand.injEq, Option.some.injEq,
                RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice.hidden.injEq] at new
              obtain ⟨rfl, rfl⟩ := new
              exact ⟨bytes, realized, found, chosen⟩
          | none =>
            by_cases room : keys.next < n
            · simp only [room, _root_.dite_true, Option.map_some]
              refine ⟨fun first second slot one two => ?_, fun other slot found' => ?_, fun message' reference member => ?_⟩
              · dsimp only at one two ⊢
                by_cases hit₁ : first = bytes <;> by_cases hit₂ : second = bytes
                · rw [hit₁, hit₂]
                · rw [hit₁, Function.update_self, Option.some.injEq] at one
                  rw [Function.update_of_ne hit₂] at two
                  have := holds.bounded second slot two
                  rw [← one] at this
                  exact absurd this (Nat.lt_irrefl _)
                · rw [hit₂, Function.update_self, Option.some.injEq] at two
                  rw [Function.update_of_ne hit₁] at one
                  have := holds.bounded first slot one
                  rw [← two] at this
                  exact absurd this (Nat.lt_irrefl _)
                · rw [Function.update_of_ne hit₁] at one
                  rw [Function.update_of_ne hit₂] at two
                  exact holds.injective first second slot one two
              · dsimp only at found' ⊢
                by_cases hit : other = bytes
                · rw [hit, Function.update_self, Option.some.injEq] at found'
                  rw [← found']
                  exact Nat.lt_succ_self _
                · rw [Function.update_of_ne hit] at found'
                  exact Nat.lt_succ_of_lt (holds.bounded other slot found')
              · dsimp only
                rcases List.mem_append.mp member with old | new
                · obtain ⟨other, input, mapped, sel⟩ := holds.logged message' reference old
                  have distinct : other ≠ bytes := by
                    intro same
                    rw [same, found] at mapped
                    cases mapped
                  exact ⟨other, input, by rw [Function.update_of_ne distinct]; exact mapped, sel⟩
                · simp only [List.mem_singleton, Event.demand.injEq, Option.some.injEq,
                    RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice.hidden.injEq] at new
                  obtain ⟨rfl, rfl⟩ := new
                  exact ⟨bytes, realized, by rw [Function.update_self], chosen⟩
            · simp only [room, _root_.dite_false, Option.map_none]
              exact slots_frame (after := _) holds (by rfl) (by rfl) _ (single none (plain_none message))
        · simp only [mem_support_pure_iff] at supported
          subst supported
          exact slots_frame (after := _) holds (by rfl) (by rfl) _ (single _ (plain_known message _))
  · simp only [mem_support_pure_iff] at supported
    subst supported
    exact slots_frame (after := _) holds (by rfl) (by rfl) _ (single none (plain_none message))

/-- Nonmaterial backend commands keep the slot map and the allocation counter. -/
private theorem original_keys (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes) (provider : Provider KemSK ProviderState)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.OriginalSpec n KemSK).Domain) (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.OriginalSpec n KemSK).Range query × RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original setup wire sign seed scalar provider query).run before)) :
    result.2.keys.slots = before.keys.slots ∧ result.2.keys.next = before.keys.next := by
  rcases query with (message | ((message | (publication | effect)) | kem)) | record
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.prepare, StateT.run,
      simulateQ_pure, map_pure, mem_support_pure_iff] at supported
    subst supported
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, StateT.run_pure, mem_support_pure_iff] at supported
    subst supported
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.publication, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨_, _, rfl⟩ := supported
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.effect, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨_, _, rfl⟩ := supported
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.routed, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨_, _, rfl⟩ := supported
    exact ⟨rfl, rfl⟩
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.original, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨_, _, rfl⟩ := supported
    exact ⟨rfl, rfl⟩

private theorem world_support {X : Type} (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) X) (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n)
    (result : X × RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before)) : result.1 ∈ support work := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, support_map, Set.mem_image] at supported
  obtain ⟨inner, reached, rfl⟩ := supported
  exact support_simulateQ_run'_subset (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
    RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve route).flattenStateT work (before, ())
    (by rw [StateT.run'_eq, support_map]; exact ⟨inner, reached, rfl⟩)

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)
local notation "close" => RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces
local notation "inputOf" => RegistrationNativeRelatedFamily.input setup.joint setup.dh seed scalar
local notation "insideOf" => RegistrationNativeKeyFamilyPreparation.inside (setup.joint.staticDh seed (setup.dh.publicKey scalar))

/-- One closure request preserves the slot invariant of the eager material state and the private log. -/
theorem close_slots (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) (log : List (Event n))
    (holds : Slots inputOf insideOf candidate before.1.keys log)
    (result : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query × RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (supported : result ∈ support ((close query).run before)) :
    Slots inputOf insideOf candidate result.2.1.keys (log ++ (frontEvent query result.1).toList) := by
  rcases query with (nonmaterial | message) | (world | c)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    have local' := world_support setup codec route _ before.2 inner reached
    have kept := original_keys setup wire sign seed scalar provider nonmaterial.1 before.1 inner.1 local'
    exact slots_frame (after := _) holds kept.1 kept.2 _ (fun _ member => by cases member)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, reached, rfl⟩ := supported
    have local' := world_support setup codec route _ before.2 inner reached
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler, RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.onKeys, StateT.run, support_map, Set.mem_image] at local'
    obtain ⟨demanded, reachedDemand, same⟩ := local'
    have demandedSupport := support_simulate_subset _ _ reachedDemand
    have step := demand_slots setup.source inputOf insideOf candidate nonces message before.1.keys log holds demanded demandedSupport
    rw [← same]
    exact step
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨inner, _, rfl⟩ := supported
    exact slots_frame (after := _) holds (by rfl) (by rfl) _ (fun _ member => by cases member)
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨answer, _, rfl⟩ := supported
    refine slots_frame (after := _) holds (by rfl) (by rfl) _ (fun event member => ?_)
    simp only [frontEvent] at member
    cases carried : sealOf c with
    | none => simp only [carried, Option.map_none, Option.toList_none, List.not_mem_nil] at member
    | some input =>
      simp only [carried, Option.map_some, Option.toList_some, List.mem_singleton] at member
      subst member
      exact fun _ _ same => by cases same

/-- The slot invariant holds after every supported adaptive program over the private logged tracker. -/
theorem slots {X : Type} (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK) X)
    (before : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × List (Event n)) × Tracker n)
    (holds : Slots inputOf insideOf candidate before.1.1.1.keys before.1.2) :
    ∀ z ∈ support ((simulateQ (trackedLogged close) work).run before), Slots inputOf insideOf candidate z.2.1.1.1.keys z.2.1.2 := by
  refine invariant (trackedLogged close) (fun state => Slots inputOf insideOf candidate state.1.1.1.keys state.1.2) ?_ work before holds
  intro query inner invariant' result member
  cases query with
  | inr active =>
    have unfolded : (trackedLogged close (.inr active)).run inner = pure ((), (inner.1, { inner.2 with active := active })) := rfl
    rw [unfolded, mem_support_pure_iff] at member
    subst member
    exact invariant'
  | inl query =>
    have unfolded : (trackedLogged close (.inl query)).run inner =
        (fun result => (result.1, ((result.2, inner.1.2 ++ (frontEvent query result.1).toList),
          RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query result.1 inner.2))) <$>
          (close query).run inner.1.1 := by
      simp only [trackedLogged, RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsTrace.logged, StateT.run, Functor.map_map]
    rw [unfolded, support_map] at member
    obtain ⟨middle, reached, rfl⟩ := member
    exact close_slots setup codec route wire sign seed scalar candidate provider nonces query inner.1.1 inner.1.2 invariant' middle reached

/-- Two logged hidden replies at one slot come from the same selected full input. -/
theorem same_bytes {inputOf' : Message → Option Pqxdh.Bytes} {inside : Pqxdh.Bytes → Bool}
    {candidate' : PqxdhKemIndCca.MlKemSharedSecret} {keys : MD n} {log : List (Event n)}
    (holds : Slots inputOf' inside candidate' keys log) (first second : Message)
    (one two : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Reference n)
    (firstLogged : Event.demand first (some (.hidden one)) ∈ log) (secondLogged : Event.demand second (some (.hidden two)) ∈ log)
    (sameSlot : one.slot = two.slot) :
    ∃ bytes, inputOf' first = some bytes ∧ inputOf' second = some bytes ∧
      RegistrationNativeSelectiveHiddenService.selected inside candidate' bytes = true := by
  obtain ⟨bytes, input, mapped, chosen⟩ := holds.logged first one firstLogged
  obtain ⟨bytes', input', mapped', _⟩ := holds.logged second two secondLogged
  rw [sameSlot] at mapped
  have same := holds.injective bytes bytes' two.slot mapped mapped'
  subst same
  exact ⟨bytes, input, input', chosen⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.Slots' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.Slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.Plain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.Plain

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots_initial' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.demand_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.demand_slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.close_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.close_slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.same_bytes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.same_bytes
