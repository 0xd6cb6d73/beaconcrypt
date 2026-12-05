-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RawCtxSelectedMessageKey
import BeaconcryptCore.Computational.RawCtxKdfRequestTable
/-! One literal-address cache selects a global first-miss occurrence. Only an ordinary full76 miss can be selected; the executable table receives its next32/nonce12 and stores a key marker. Earlier known hits and an initial64 projection of a marked cell remain explicit unselected/projection cases. This operational interface does not supply stochastic table replacement, alias bounds, future protected-test relevance or a no-stop freshness theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable
open PqxdhJointKdf PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids

inductive View where
  | initial64 | typed76 | ordinary76
  deriving DecidableEq

structure Request where
  view : View
  address : JointKdfAddress

inductive Reply where
  | known (output : FullOutput)
  | selected (next : RootOutput) (nonce : NonceOutput)

structure Site where
  miss : Nat
  address : JointKdfAddress

structure State where
  cache : JointKdfAddress → Option Reply
  misses : Nat
  selected : Option Site

noncomputable def empty : State := ⟨fun _ => none, 0, none⟩

inductive Decision where
  | hit (reply : Reply)
  | knownMiss
  | selectedMiss

open Classical in
noncomputable def decide (wanted : Nat) (request : Request) (before : State) : Decision :=
  match before.cache request.address with
  | some reply => .hit reply
  | none => if request.view = .ordinary76 ∧ before.misses = wanted ∧ before.selected = none then .selectedMiss else .knownMiss

open Classical in
noncomputable def remember (before : State) (address : JointKdfAddress) (reply : Reply) (selection : Option Site) : State :=
  ⟨Function.update before.cache address (some reply), before.misses + 1, selection⟩

abbrev Partial := RootOutput × NonceOutput
abbrev MissSpec := (JointKdfAddress →ₒ FullOutput) + (JointKdfAddress →ₒ Partial)
abbrev Spec := Request →ₒ Reply

noncomputable def handler (wanted : Nat) : QueryImpl Spec (StateT State (OracleComp MissSpec)) := fun request before =>
  match decide wanted request before with
  | .hit reply => pure (reply, before)
  | .knownMiss => do
      let output ← MissSpec.query (.inl request.address)
      pure (.known output, remember before request.address (.known output) before.selected)
  | .selectedMiss => do
      let parts ← MissSpec.query (.inr request.address)
      pure (.selected parts.1 parts.2,
        remember before request.address (.selected parts.1 parts.2) (some ⟨before.misses, request.address⟩))

def decode : Reply → RatchetChain × RawCtxSelectedMessageKey.Slot
  | .known output => (RawCtxFreshChainCut.concreteChain (nextChain output), .known (RawCtxFreshChainCut.concreteMaterial (material output)))
  | .selected next nonce => (RawCtxFreshChainCut.concreteChain next, .hidden nonce)

-- None denotes an unavailable private projection, not a source's optional refusal.
def initial : Reply → Option pqxdh.concrete.InitialRatchetKdfResponse
  | .known output => some (RawCtxKdfRequestTable.initialResponse output)
  | .selected _ _ => none

/-- An earlier literal-address hit is replayed before any selection check, without a new sampler call or counter update. -/
theorem hit (wanted : Nat) (request : Request) (before : State) (reply : Reply)
    (found : before.cache request.address = some reply) :
    (handler wanted request).run before = pure (reply, before) := by
  simp only [handler, decide, found, StateT.run]

/-- The marked miss exposes only next32/nonce12 to the saved table, records its actual global miss index and retains the same requested address. -/
theorem selected_miss (wanted : Nat) (request : Request) (before : State)
    (miss : before.cache request.address = none) (ordinary : request.view = .ordinary76)
    (ordinal : before.misses = wanted) (unselected : before.selected = none) :
    (handler wanted request).run before = (do
      let parts ← MissSpec.query (.inr request.address)
      pure (.selected parts.1 parts.2,
        remember before request.address (.selected parts.1 parts.2) (some ⟨before.misses, request.address⟩))) := by
  simp only [handler, decide, miss, ordinary, ordinal, unselected, and_self, ite_true, StateT.run]

/-- Initial64 misses cannot select the ordinary material challenger, even at the guessed miss index. -/
theorem initial_miss (wanted : Nat) (address : JointKdfAddress) (before : State)
    (miss : before.cache address = none) :
    (handler wanted ⟨.initial64, address⟩).run before = (do
      let output ← MissSpec.query (.inl address)
      pure (.known output, remember before address (.known output) before.selected)) := by
  simp only [handler, decide, miss, reduceCtorEq, false_and, ite_false, StateT.run]

/-- Cache writes preserve every other literal address, regardless of raw-byte or projection aliases. -/
theorem other (before : State) (address query : JointKdfAddress) (reply : Reply) (selection : Option Site)
    (different : query ≠ address) : (remember before address reply selection).cache query = before.cache query := by
  exact Function.update_of_ne different _ _

/-- A marked cell replays the identical marker and nonce for every subsequent requested view. -/
theorem selected_hit (wanted : Nat) (view : View) (before : State) (address : JointKdfAddress)
    (next : RootOutput) (nonce : NonceOutput) (selection : Option Site) :
    (handler wanted ⟨view, address⟩).run (remember before address (.selected next nonce) selection) =
      pure (.selected next nonce, remember before address (.selected next nonce) selection) := by
  apply hit
  exact Function.update_self _ _ _

/-- The material marker interprets to the exact SAME full76 source decoder, with its original next-chain and nonce coordinates. -/
theorem decoded_selected (output : FullOutput) :
    RawCtxInterpretedReceive.decodeResponse (RawCtxKdfRequestTable.fullResponse output) =
      Prod.map id (RawCtxSelectedMessageKey.interpret (material output).1)
        (decode (.selected (nextChain output) (material output).2)) :=
  RawCtxSelectedMessageKey.decoded_selected output

/-- Reusing a selected cell through initial64 is explicitly unavailable; it is not silently returned as a fresh known prefix or ruled out by freshness. -/
theorem initial_selected (next : RootOutput) (nonce : NonceOutput) : initial (.selected next nonce) = none := rfl

/-- Once selected, the global first-miss site is retained through every later literal cache hit or miss. -/
theorem selected_preserved (wanted : Nat) (request : Request) (before : State) (result : Reply × State)
    (site : Site) (prior : before.selected = some site)
    (supported : result ∈ support ((handler wanted request).run before)) : result.2.selected = some site := by
  cases found : before.cache request.address with
  | some reply =>
    rw [hit wanted request before reply found, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | none =>
    simp only [handler, decide, found, prior, reduceCtorEq, and_false, ite_false, StateT.run,
      mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨output, _called, returned⟩ := supported
    cases returned
    rfl

/-- The selected sampler records precisely the current global MISS occurrence and supplied partial response, with no future-test or key-valued descriptor. -/
theorem selected_recorded (wanted : Nat) (request : Request) (before : State) (result : Reply × State)
    (miss : before.cache request.address = none) (ordinary : request.view = .ordinary76)
    (ordinal : before.misses = wanted) (unselected : before.selected = none)
    (supported : result ∈ support ((handler wanted request).run before)) :
    result.2.selected = some ⟨before.misses, request.address⟩ ∧ result.2.misses = wanted + 1 ∧
      ∃ next nonce, result.1 = .selected next nonce ∧ result.2.cache request.address = some (.selected next nonce) := by
  rw [selected_miss wanted request before miss ordinary ordinal unselected] at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨parts, _called, returned⟩ := supported
  cases returned
  exact ⟨rfl, congrArg (· + 1) ordinal, parts.1, parts.2, rfl, Function.update_self _ _ _⟩

/-- Arbitrary adaptive cell schedules retain the same selected first-miss site, including later repeated/refused-attempt continuations. -/
theorem program_selected_preserved {A : Type} (wanted : Nat) (work : OracleComp Spec A)
    (before : State) (result : A × State) (site : Site) (prior : before.selected = some site)
    (supported : result ∈ support ((simulateQ (handler wanted) work).run before)) : result.2.selected = some site := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact prior
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, middle⟩, called, suffix⟩ := supported
    exact ih reply middle (selected_preserved wanted query before (reply, middle) site prior called) suffix


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.hit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_miss' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_miss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.initial_miss' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.initial_miss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.other' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_hit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_hit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.decoded_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.decoded_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.initial_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.initial_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_preserved

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_recorded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.selected_recorded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.program_selected_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedCellTable.program_selected_preserved
