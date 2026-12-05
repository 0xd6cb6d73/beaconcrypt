-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness
/-! The public client keeps old disclosures and its sticky stop flag. Completing a value read records the exact returned chain, so a marked protected read invalidates the world-side event even when the smaller stop answered it. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret note tick)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (known known_note recordValues)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT : Type}

/-- The actual client retains all known values and an already raised flag. -/
def ClientExtends (before after : StateG Root source KemSK) : Prop :=
  (before.flag = true → after.flag = true) ∧
    ∀ value, value ∈ known [] before.history → value ∈ known [] after.history

/-- At completed public queries, marking implies a stop flag or a recorded protected value. -/
def ClientInv (blocked : RatchetChain → Prop) (state : StateG Root source KemSK) (marked : Bool) : Prop :=
  marked = true → state.flag = true ∨ ∃ value, blocked value ∧ value ∈ known [] state.history

/-- Old flags/disclosures survive any actual client extension. -/
theorem clientInv_extend (blocked : RatchetChain → Prop) (before after : StateG Root source KemSK)
    (marked : Bool) (prior : ClientInv blocked before marked) (grows : ClientExtends before after) :
    ClientInv blocked after marked := by
  intro actual
  rcases prior actual with flagged | ⟨value, protectedValue, recorded⟩
  · exact Or.inl (grows.1 flagged)
  · exact Or.inr ⟨value, protectedValue, grows.2 value recorded⟩

/-- Recording an arbitrary actual reply preserves every earlier disclosed value. -/
theorem note_extends (request : Request) (reply : Option (Secret source KemSK))
    (before : StateG Root source KemSK) :
    ClientExtends before {before with history := note request reply before.history} := by
  refine ⟨fun flagged => flagged, ?_⟩
  intro value recorded
  rw [known_note]
  exact List.mem_append_left _ recorded

/-- A policy/stopped reply raises the sticky flag and retains all disclosures. -/
theorem flag_extends (before : StateG Root source KemSK) :
    ClientExtends before {before with flag := true} :=
  ⟨fun _ => rfl, fun _ recorded => recorded⟩

/-- Every actual low callback only ticks disclosure history and retains the flag. -/
theorem low_extends (lastOf : ObsT → Option Root)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : Low.Domain) (reply : Low.Range query) (obs : ObsT) (view : View Root)
    (before : StateG Root source KemSK) :
    ClientExtends before (afterLowG lastOf scope query reply obs view before) :=
  ⟨fun flagged => flagged, fun _ recorded => recorded⟩

/-- A completed value decision records its exact chain and closes the mixed read invariant. -/
theorem value_read_inv (blocked : RatchetChain → Prop) (request : Request)
    (reply : Option (Secret source KemSK)) (before : StateG Root source KemSK) (priorMark nextMark : Bool)
    (prior : ClientInv blocked before priorMark)
    (safe : ReadSafe blocked priorMark nextMark (.value reply)) :
    ClientInv blocked {before with history := note request reply before.history} nextMark := by
  intro marked
  rcases safe marked with earlier | policy | stopped | ⟨value, same, protectedValue⟩
  · exact clientInv_extend blocked before _ priorMark prior (note_extends request reply before) earlier
  · cases policy
  · cases stopped
  · have exactReply : reply = some (.chain value) := by injection same
    subst reply
    exact Or.inr ⟨value, protectedValue, by simp [known_note, recordValues]⟩

/-- The literal read continuation retains the marker invariant for every actual optional KEM reply. -/
theorem readK_inv (blocked : RatchetChain → Prop) (refused : Option Nat) (request : Request)
    (before : StateG Root source KemSK) (priorMark nextMark : Bool) (reply : ReadReply source KemSK)
    (prior : ClientInv blocked before priorMark) (safe : ReadSafe blocked priorMark nextMark reply)
    (result : Option (Secret source KemSK) × StateG Root source KemSK)
    (supported : result ∈ support (readK (ObsT := ObsT) refused request before reply)) :
    ClientInv blocked result.2 nextMark := by
  cases reply with
  | policy =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    simp [ClientInv]
  | stopped =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    simp [ClientInv]
  | value reply =>
    have same := eq_of_mem_support_pure _ supported
    subst result
    exact value_read_inv blocked request reply before priorMark nextMark prior safe
  | kem handle =>
    have oldMark : nextMark = true → priorMark = true := by
      intro marked
      rcases safe marked with earlier | policy | stopped | ⟨value, same, protectedValue⟩
      · exact earlier
      · cases policy
      · cases stopped
      · cases same
    cases handle with
    | none =>
      simp only [readK, pure_bind, mem_support_pure_iff] at supported
      subst result
      exact fun marked => clientInv_extend blocked before _ priorMark prior (note_extends request none before) (oldMark marked)
    | some handle =>
      by_cases refusedHere : refused = some handle
      · simp only [readK, refusedHere, ↓reduceIte, pure_bind, mem_support_pure_iff] at supported
        subst result
        exact fun marked => clientInv_extend blocked before _ priorMark prior (note_extends request none before) (oldMark marked)
      · simp only [readK, refusedHere, ↓reduceIte] at supported
        obtain ⟨reply, _actual, final⟩ := mem_support_bind_peel _ _ supported
        have same := eq_of_mem_support_pure _ final
        subst result
        exact fun marked => clientInv_extend blocked before _ priorMark prior (note_extends request reply before) (oldMark marked)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ClientExtends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ClientExtends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ClientInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.ClientInv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.note_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.note_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.flag_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.flag_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_extends

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.value_read_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.value_read_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.readK_inv
