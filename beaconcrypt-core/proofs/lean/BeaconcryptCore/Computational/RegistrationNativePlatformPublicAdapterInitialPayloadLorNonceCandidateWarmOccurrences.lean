-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks
/-! Two selected seals in the retained actual typed callback block list occur in two distinct Build positions. Each real block provides its own hidden demand immediately before its seal. The existing slot relation identifies their actual full input; no existential replacement tags or handle inequality is used. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences
open RegistrationNativeRelatedFamily (Message)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFrontend (Event isBuild)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmBlocks (GoodBlock)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots (Slots)
variable {n : Nat}
private abbrev Block (n : Nat) := RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n)
private theorem one_block :
    ∀ (blocks : List (RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n))),
      1 ≤ ((blocks.map Prod.snd).flatten).countP Event.isSeal →
        ∃ pre block post, blocks = pre ++ block :: post ∧ 1 ≤ block.2.countP Event.isSeal
  | [], counted => by simp only [List.map_nil, List.flatten_nil, List.countP_nil, Nat.le_zero, Nat.one_ne_zero] at counted
  | block :: rest, counted => by
    rw [List.map_cons, List.flatten_cons, List.countP_append] at counted
    by_cases here : 1 ≤ block.2.countP Event.isSeal
    · exact ⟨[], block, rest, rfl, here⟩
    · obtain ⟨pre, found, post, rfl, positive⟩ := one_block rest (by omega)
      exact ⟨block :: pre, found, post, rfl, positive⟩

private theorem two_blocks (selectedSlot : Nat) :
    ∀ (blocks : List (RegistrationNativeRawAdapter.TypedSpec.Domain × List (Event n))),
      (∀ block ∈ blocks, GoodBlock selectedSlot block) → 2 ≤ ((blocks.map Prod.snd).flatten).countP Event.isSeal →
        ∃ pre first mid second post, blocks = pre ++ first :: (mid ++ second :: post) ∧
          1 ≤ first.2.countP Event.isSeal ∧ 1 ≤ second.2.countP Event.isSeal
  | [], _, counted => by simp only [List.map_nil, List.flatten_nil, List.countP_nil, Nat.le_zero, OfNat.ofNat_ne_zero] at counted
  | block :: rest, all, counted => by
    rw [List.map_cons, List.flatten_cons, List.countP_append] at counted
    have bounded : block.2.countP Event.isSeal ≤ 1 := by
      have := (all block (List.mem_cons_self ..)).2
      split at this <;> omega
    by_cases here : 1 ≤ block.2.countP Event.isSeal
    · obtain ⟨mid, second, post, rfl, positive⟩ := one_block rest (by omega)
      exact ⟨[], block, mid, second, post, rfl, here, positive⟩
    · obtain ⟨pre, first, mid, second, post, rfl, one, two⟩ :=
        two_blocks selectedSlot rest (fun other member => all other (List.mem_cons_of_mem _ member)) (by omega)
      exact ⟨block :: pre, first, mid, second, post, rfl, one, two⟩


private theorem build_tag (tag : RegistrationNativeRawAdapter.TypedSpec.Domain) (positive : 1 ≤ if isBuild tag then 1 else 0) :
    ∃ handle application, tag = .inr (.build handle application) := by
  rcases tag with coin | command
  · simp only [isBuild, Bool.false_eq_true, ite_false, Nat.le_zero, Nat.one_ne_zero] at positive
  · cases command with
    | build handle application => exact ⟨handle, application, rfl⟩
    | _ => simp only [isBuild, Bool.false_eq_true, ite_false, Nat.le_zero, Nat.one_ne_zero] at positive

/-- A decomposition of the retained actual callback list at two different Build positions, including both local hidden demand/seal pairs. -/
def Repeated (selectedSlot : Nat) (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (blocks : List (Block n)) : Prop :=
  ∃ (pre mid post : List (Block n)) (first second : Block n),
    blocks = pre ++ first :: (mid ++ second :: post) ∧
    (∃ handle application, first.1 = .inr (.build handle application)) ∧
    (∃ handle application, second.1 = .inr (.build handle application)) ∧
    ∃ firstMessage firstReference firstInput secondMessage secondReference secondInput bytes,
      [Event.demand firstMessage (some (.hidden firstReference)), Event.seal firstInput] <:+: first.2 ∧
      [Event.demand secondMessage (some (.hidden secondReference)), Event.seal secondInput] <:+: second.2 ∧
      firstReference.slot.val = selectedSlot ∧ secondReference.slot.val = selectedSlot ∧
      inputOf firstMessage = some bytes ∧ inputOf secondMessage = some bytes ∧
      RegistrationNativeSelectiveHiddenService.selected inside candidate bytes = true

/-- The real per-callback source facts and actual slot relation yield two repeated demands in the retained actual Build positions. -/
theorem repeated_of (selectedSlot : Nat) (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (keys : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) (blocks : List (Block n))
    (all : ∀ block ∈ blocks, GoodBlock selectedSlot block)
    (slots : Slots inputOf inside candidate keys ((blocks.map Prod.snd).flatten))
    (two : 2 ≤ ((blocks.map Prod.snd).flatten).countP Event.isSeal) :
    Repeated selectedSlot inputOf inside candidate blocks := by
  obtain ⟨pre, first, mid, second, post, rfl, one, other⟩ := two_blocks selectedSlot blocks all two
  have firstOk := all first (by simp)
  have secondOk := all second (by simp)
  obtain ⟨m₁, r₁, i₁, infix₁, slot₁⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.good_pair selectedSlot first.2 none firstOk.1 one
  obtain ⟨m₂, r₂, i₂, infix₂, slot₂⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsBlocks.good_pair selectedSlot second.2 none secondOk.1 other
  have member₁ : Event.demand m₁ (some (.hidden r₁)) ∈
      ((pre ++ first :: (mid ++ second :: post)).map Prod.snd).flatten :=
    List.mem_flatten.mpr ⟨first.2, List.mem_map.mpr ⟨first, by simp, rfl⟩, infix₁.subset (by simp)⟩
  have member₂ : Event.demand m₂ (some (.hidden r₂)) ∈
      ((pre ++ first :: (mid ++ second :: post)).map Prod.snd).flatten :=
    List.mem_flatten.mpr ⟨second.2, List.mem_map.mpr ⟨second, by simp, rfl⟩, infix₂.subset (by simp)⟩
  obtain ⟨bytes, input₁, input₂, chosen⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsSlots.same_bytes slots m₁ m₂
    r₁ r₂ member₁ member₂ (Fin.ext (slot₁.trans slot₂.symm))
  exact ⟨pre, mid, post, first, second, rfl, build_tag first.1 (Nat.le_trans one firstOk.2),
    build_tag second.1 (Nat.le_trans other secondOk.2), m₁, r₁, i₁, m₂, r₂, i₂, bytes, infix₁, infix₂, slot₁, slot₂, input₁, input₂, chosen⟩
/-- Actual demand occurrences belonging to Build callbacks, in callback and local demand order. -/
def serverDemands (blocks : List (Block n)) : List Message :=
  (blocks.map (fun block => match block.1 with
    | .inr (.build _ _) => RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project block.2
    | _ => [])).flatten

/-- Two distinct actual demand positions at the same selected complete input. -/
def DemandRepeated (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (log : List Message) : Prop :=
  ∃ earlier middle later first second bytes,
    log = earlier ++ first :: (middle ++ second :: later) ∧
    inputOf first = some bytes ∧ inputOf second = some bytes ∧
    RegistrationNativeSelectiveHiddenService.selected inside candidate bytes = true

private theorem demand_mem (events : List (Event n)) (message : Message)
    (reply : Option (RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n))
    (present : Event.demand message reply ∈ events) :
    message ∈ RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmFrontendTrace.project events :=
  List.mem_filterMap.mpr ⟨Event.demand message reply, present, rfl⟩

private theorem demands_append (first second : List (Block n)) :
    serverDemands (first ++ second) = serverDemands first ++ serverDemands second := by
  simp only [serverDemands, List.map_append, List.flatten_append]

/-- Distinct retained actual Build blocks give distinct actual Server demand positions; no handle inequality or new atom condition is supplied. -/
theorem demands_repeated (selectedSlot : Nat) (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (blocks : List (Block n))
    (repeated : Repeated selectedSlot inputOf inside candidate blocks) :
    DemandRepeated inputOf inside candidate (serverDemands blocks) := by
  obtain ⟨pre, mid, post, first, second, rfl, firstTag, secondTag,
    m₁, r₁, i₁, m₂, r₂, i₂, bytes, infix₁, infix₂, _slot₁, _slot₂, input₁, input₂, chosen⟩ := repeated
  obtain ⟨handle₁, app₁, tag₁⟩ := firstTag
  obtain ⟨handle₂, app₂, tag₂⟩ := secondTag
  have member₁ := demand_mem first.2 m₁ (some (.hidden r₁)) (infix₁.subset (by simp))
  have member₂ := demand_mem second.2 m₂ (some (.hidden r₂)) (infix₂.subset (by simp))
  obtain ⟨left₁, right₁, split₁⟩ := List.mem_iff_append.mp member₁
  obtain ⟨left₂, right₂, split₂⟩ := List.mem_iff_append.mp member₂
  refine ⟨serverDemands pre ++ left₁, right₁ ++ serverDemands mid ++ left₂, right₂ ++ serverDemands post,
    m₁, m₂, bytes, ?_, input₁, input₂, chosen⟩
  simp only [serverDemands, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
    tag₁, tag₂, split₁, split₂, List.append_assoc, List.cons_append]

/-- Original per-callback source facts and two selected seals imply the repeated actual Server demand event. -/
theorem nonce_demands (selectedSlot : Nat) (inputOf : Message → Option Pqxdh.Bytes) (inside : Pqxdh.Bytes → Bool)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret)
    (keys : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedDemand.State n) (blocks : List (Block n))
    (all : ∀ block ∈ blocks, GoodBlock selectedSlot block)
    (slots : Slots inputOf inside candidate keys ((blocks.map Prod.snd).flatten))
    (two : 2 ≤ ((blocks.map Prod.snd).flatten).countP Event.isSeal) :
    DemandRepeated inputOf inside candidate (serverDemands blocks) :=
  demands_repeated selectedSlot inputOf inside candidate blocks (repeated_of selectedSlot inputOf inside candidate keys blocks all slots two)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.Repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.Repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.repeated_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.repeated_of

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.serverDemands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.serverDemands

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.DemandRepeated' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.DemandRepeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.demands_repeated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.demands_repeated

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.nonce_demands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateWarmOccurrences.nonce_demands
