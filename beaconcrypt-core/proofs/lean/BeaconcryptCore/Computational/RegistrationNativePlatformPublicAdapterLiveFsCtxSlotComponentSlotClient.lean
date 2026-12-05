-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentEagerWorld

/-! The generic upper-client discipline has only local read/core laws and pure output laws. Every syntactic read continuation passes through literal readK and retains its ACTUAL returned core by ClientExtends; private coordinates and use of the returned answer remain arbitrary. Exact transport is only a sufficient concrete-instance lemma. No runtime read journal or source/event/probability certificate is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness (known)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT U R : Type}

/-- A read at any depth of ONE upper-query free program. This is proof-only syntax and adds no runtime record, query, state or answer classifier. Transcripts may depend arbitrarily on the reached upper state and earlier answers. -/
inductive ReadTail : OracleComp (VSpec Root ObsT source KemSK) R →
    List PqxdhDeploymentInterface.Entry → Request →
    (ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) R) → Prop where
  | here (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
      (next : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) R) :
      ReadTail ((VSpec Root ObsT source KemSK).query (.read transcript request) >>= next) transcript request next
  | later (query : VQuery) (next : (VSpec Root ObsT source KemSK).Range query → OracleComp (VSpec Root ObsT source KemSK) R)
      (answer : (VSpec Root ObsT source KemSK).Range query)
      (transcript : List PqxdhDeploymentInterface.Entry) (request : Request)
      (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) R)
      (found : ReadTail (next answer) transcript request tail) :
      ReadTail ((VSpec Root ObsT source KemSK).query query >>= next) transcript request tail

/-- The actual readK reply/core pair is continued without losing ANY recorded key or sticky flag. Clause1214 requires extension from coreAfter, not equality; next may use the returned answer and update arbitrary private state. -/
def ReadContinued (refused : Option Nat) (core : U → StateG Root source KemSK) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) (R × U)) : Prop :=
  ∃ before : StateG Root source KemSK,
  ∃ next : (Option (Secret source KemSK) × StateG Root source KemSK) → OracleComp (VSpec Root ObsT source KemSK) (R × U),
    (∀ reply, tail reply = readK refused request before reply >>= next) ∧
    ∀ reply after, after ∈ support (readK (ObsT := ObsT) refused request before reply) →
      ∀ result, result ∈ support (next after) → ClientExtends after.2 (core result.2)

/-- The four specified per-query/pure upper-client laws. The read law uses the POST-readK core as its extension base; it is not exact transport and does not constrain arbitrary answer use or private coordinates. Neither the selected key nor source/event/invariant/whole-run data occurs in this discipline. -/
structure SlotClient {J A : Type} {Spec : OracleSpec J}
    (upper : QueryImpl Spec (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (core : U → StateG Root source KemSK) (refused : Option Nat)
    (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey) : Prop where
  read : ∀ query before transcript request tail,
    ReadTail ((upper query).run before) transcript request tail → ReadContinued refused core request tail
  grows : ∀ query before result, result ∈ support ((upper query).run before) →
    ClientExtends (core before) (core result.2)
  clear : ∀ result, ok result = true → (core result.2).flag = false
  contains : ∀ result value, value ∈ known [] (core result.2).history →
    RawCtxSelectedQueryTrace.rootVector value ∈ cands result

namespace SlotClient

/-- Core extension is reflexive, with every known value retained. -/
theorem extends_refl (before : StateG Root source KemSK) : ClientExtends before before :=
  ⟨fun flagged => flagged, fun _ present => present⟩

/-- The actual post-readK extension composes with all earlier retained evidence. -/
theorem extends_trans (before middle after : StateG Root source KemSK)
    (first : ClientExtends before middle) (second : ClientExtends middle after) : ClientExtends before after :=
  ⟨fun flagged => second.1 (first.1 flagged), fun value present => second.2 value (first.2 value present)⟩

/-- Exact returned-core transport is a sufficient SPECIAL CASE for a concrete client; it is not required by the general discipline. -/
theorem continued_of_exact (refused : Option Nat) (core : U → StateG Root source KemSK) (request : Request)
    (before : StateG Root source KemSK)
    (next : (Option (Secret source KemSK) × StateG Root source KemSK) → OracleComp (VSpec Root ObsT source KemSK) (R × U))
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) (R × U))
    (literal : ∀ reply, tail reply = readK refused request before reply >>= next)
    (exact_core : ∀ reply after, after ∈ support (readK (ObsT := ObsT) refused request before reply) →
      ∀ result, result ∈ support (next after) → core result.2 = after.2) :
    ReadContinued refused core request tail := by
  refine ⟨before, next, literal, ?_⟩
  intro reply after actual result returned
  rw [exact_core reply after actual result returned]
  exact extends_refl after.2

/-- Literal readK is itself the exact-core concrete continuation, including optional/refused KEM and actual provider replies. -/
theorem readK_continued (refused : Option Nat) (request : Request) (before : StateG Root source KemSK) :
    ReadContinued refused id request (readK (ObsT := ObsT) refused request before) := by
  apply continued_of_exact refused id request before (fun result => pure result)
  · intro reply
    simp only [bind_pure]
  · intro _reply after _actual result returned
    have same := eq_of_mem_support_pure after returned
    subst result
    rfl

/-- A newly marked actual material/policy/stopped read leaves either the sticky flag or its actual blocked material key in the final projected core. Only the LOCAL read-reply evidence is consumed. -/
theorem continued_inv (blocked : RatchetChain → Prop) (refused : Option Nat)
    (core : U → StateG Root source KemSK) (request : Request)
    (tail : ReadReply source KemSK → OracleComp (VSpec Root ObsT source KemSK) (R × U))
    (continued : ReadContinued refused core request tail) (reply : ReadReply source KemSK)
    (safe : ReadHistory.MaterialReadSafe blocked false true reply) (result : R × U)
    (supported : result ∈ support (tail reply)) : ClientInv blocked (core result.2) true := by
  obtain ⟨before, next, literal, grows⟩ := continued
  rw [literal reply] at supported
  obtain ⟨after, actual, returned⟩ := mem_support_bind_peel _ _ supported
  have held : ClientInv blocked before false := by
    intro impossible
    cases impossible
  have reached := ReadHistory.readK_inv blocked refused request before false true reply held safe after actual
  exact clientInv_extend blocked after.2 (core result.2) true reached (grows reply after actual result returned)

/-- A full supported stateful execution supplies output membership in the original free program. This is only membership transport, retaining the actual full supported pair as its input; it makes no joint-distribution inference. -/
theorem run_result_supported {I S : Type} {Spec : OracleSpec I}
    (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (work : OracleComp (VSpec Root ObsT source KemSK) R) (before : S) (result : R × S)
    (supported : result ∈ support ((simulateQ impl work).run before)) : result.1 ∈ support work := by
  apply OracleComp.support_simulateQ_run'_subset impl work before
  rw [StateT.run'_eq, support_map]
  exact Set.mem_image_of_mem _ supported

/-- A newly raised actual marker has an actual supported read at its reached full backend state and a syntactic read continuation containing the SAME final output. This is an internal support lemma, not a caller source/event certificate. -/
theorem marked_read {I S : Type} {Spec : OracleSpec I}
    (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (prot : VQuery → S → Bool)
    (only_read : ∀ query before, prot query before = true →
      ∃ transcript request, query = .read transcript request)
    (work : OracleComp (VSpec Root ObsT source KemSK) R) (before : S) (result : R × (S × Bool))
    (supported : result ∈ support ((simulateQ (ExplicitState.marked prot impl) work).run (before, false)))
    (marked : result.2.2 = true) :
    ∃ transcript request tail reply atRead afterRead,
      ReadTail work transcript request tail ∧ prot (.read transcript request) atRead = true ∧
      (reply, afterRead) ∈ support ((impl (.read transcript request)).run atRead) ∧
      result.1 ∈ support (tail reply) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst result
      cases marked
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at supported
      obtain ⟨head, actualHead, suffix⟩ := mem_support_bind_peel _ _ supported
      change head ∈ support ((fun reached => (reached.1, (reached.2, false || prot query before))) <$>
        (impl query).run before) at actualHead
      obtain ⟨raw, actualRaw, same⟩ := mem_support_map_peel _ _ actualHead
      subst head
      simp only [Bool.false_or] at suffix
      cases current : prot query before with
      | false =>
          rw [current] at suffix
          obtain ⟨transcript, request, tail, reply, atRead, afterRead, found, protectedRead, actualRead, returned⟩ :=
            ih raw.1 raw.2 suffix
          exact ⟨transcript, request, tail, reply, atRead, afterRead,
            .later query next raw.1 transcript request tail found, protectedRead, actualRead, returned⟩
      | true =>
          obtain ⟨transcript, request, sameQuery⟩ := only_read query before current
          subst query
          exact ⟨transcript, request, next, raw.1, before, raw.2, .here transcript request next,
            current, actualRaw, run_result_supported (ExplicitState.marked prot impl) (next raw.1)
              (raw.2, prot (.read transcript request) before) result suffix⟩

/-- The four client laws and actual local backend read evidence imply the completed upper-query invariant. Both old evidence and newly recorded material/flags survive; every full backend state and actual reply remains in the same supported execution. -/
theorem query_inv {I S J A : Type} {Spec : OracleSpec I} {Upper : OracleSpec J}
    (impl : QueryImpl (VSpec Root ObsT source KemSK) (StateT S (OracleComp Spec)))
    (prot : VQuery → S → Bool) (blocked : RatchetChain → Prop)
    (only_read : ∀ query before, prot query before = true → ∃ transcript request, query = .read transcript request)
    (read_safe : ∀ transcript request before result,
      result ∈ support ((impl (.read transcript request)).run before) → prot (.read transcript request) before = true →
      ReadHistory.MaterialReadSafe blocked false true result.1)
    (upper : QueryImpl Upper (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (core : U → StateG Root source KemSK) (refused : Option Nat)
    (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
    (discipline : SlotClient upper core refused ok cands)
    (query : Upper.Domain) (upperBefore : U) (before : S) (oldMark : Bool)
    (prior : ClientInv blocked (core upperBefore) oldMark)
    (result : (Upper.Range query × U) × (S × Bool))
    (supported : result ∈ support ((simulateQ (ExplicitState.marked prot impl) ((upper query).run upperBefore)).run (before, oldMark))) :
    ClientInv blocked (core result.1.2) result.2.2 := by
  intro marked
  cases oldMark with
  | true =>
      have actual := run_result_supported (ExplicitState.marked prot impl) ((upper query).run upperBefore) (before, true) result supported
      exact clientInv_extend blocked (core upperBefore) (core result.1.2) true prior
        (discipline.grows query upperBefore result.1 actual) rfl
  | false =>
      obtain ⟨transcript, request, tail, reply, atRead, afterRead, found, protectedRead, actualRead, returned⟩ :=
        marked_read impl prot only_read ((upper query).run upperBefore) before result supported marked
      have safe := read_safe transcript request atRead (reply, afterRead) actualRead protectedRead
      exact continued_inv blocked refused core request tail (discipline.read query upperBefore transcript request tail found)
        reply safe result.1 returned rfl

/-- The pure output laws preserve the unchanged key-retaining gate for arbitrary final result/state types. -/
theorem marked_event_false {J A : Type} {Spec : OracleSpec J}
    (upper : QueryImpl Spec (StateT U (OracleComp (VSpec Root ObsT source KemSK))))
    (core : U → StateG Root source KemSK) (refused : Option Nat)
    (ok : A × U → Bool) (cands : A × U → List CtxRomAuth.CtxKey)
    (discipline : SlotClient upper core refused ok cands) (key : CtxRomAuth.CtxKey) (result : A × U)
    (held : ClientInv (fun value => value = ReadHistory.keyValue key) (core result.2) true) :
    (ok result && !decide (key ∈ cands result)) = false :=
  ReadHistory.marked_event_false key (fun result : A × U => core result.2) ok cands
    discipline.clear discipline.contains result true held rfl

end SlotClient
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadTail

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadContinued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadContinued

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_refl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_trans

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_of_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_of_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.readK_continued' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.readK_continued

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.run_result_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.run_result_supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.query_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.query_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_event_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_event_false

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_refl includes [
  And.intro]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_trans includes [
  And.intro]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_of_exact includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.extends_refl]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.readK_continued includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_of_exact,
  OracleComp.eq_of_mem_support_pure]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.readK_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.run_result_supported includes [
  OracleComp.support_simulateQ_run'_subset]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_read includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadTail.here,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadTail.later,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.run_result_supported]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.query_inv includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_read,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.continued_inv,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.clientInv_extend]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.SlotClient.marked_event_false includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.ReadHistory.marked_event_false]
