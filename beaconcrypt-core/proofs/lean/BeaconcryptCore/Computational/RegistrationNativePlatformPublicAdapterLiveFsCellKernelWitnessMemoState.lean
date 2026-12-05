-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoToken
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringStart
/-! A later root callback cannot change any previously retained symbolic birth or captured test snapshot. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState
open RegistrationNativeSecretWord (Key)
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore (Valid step)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep (State Related)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (mapRoots)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot (mapSnapshot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

def Referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (symbolic : State Key) : Prop :=
  (∀ owner info, symbolic.roots owner = some info → info.root ∈ memo.used) ∧
  ∀ snapshot ∈ symbolic.snapshots, ∀ info, snapshot.origin = some info → info.root ∈ memo.used

/-- The symbolic witness state starts with the same empty roots and snapshots as the literal live client. -/
def cold : State Key := ⟨fun _ => none, []⟩

theorem cold_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) : Referenced memo cold := by
  constructor
  · intro owner info impossible
    cases impossible
  · intro snapshot impossible
    cases impossible

theorem cold_related (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) :
    Related (n := n) (source := source) (KemSK := KemSK)
      (fun key => (⟨memo.roots key⟩ : ratchet.RatchetChain)) cold
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial := by
  constructor <;> rfl


/-- Stable memo entries preserve both the complete birth table and all captured snapshot representations. -/
theorem map_stable (before after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (symbolic : State Key) (referenced : Referenced before symbolic)
    (stable : ∀ key, key ∈ before.used → after.roots key = before.roots key) :
    mapRoots (fun key => (⟨after.roots key⟩ : ratchet.RatchetChain)) symbolic.roots =
      mapRoots (fun key => (⟨before.roots key⟩ : ratchet.RatchetChain)) symbolic.roots ∧
    symbolic.snapshots.map (mapSnapshot (fun key => (⟨after.roots key⟩ : ratchet.RatchetChain))) =
      symbolic.snapshots.map (mapSnapshot (fun key => (⟨before.roots key⟩ : ratchet.RatchetChain))) := by
  constructor
  · funext owner
    cases found : symbolic.roots owner with
    | none => simp [mapRoots, found]
    | some info => simp [mapRoots, found, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.mapInfo,
        stable info.root (referenced.1 owner info found)]
  · apply List.map_congr_left
    intro snapshot present
    cases found : snapshot.origin with
    | none => simp [mapSnapshot, found]
    | some info => simp [mapSnapshot, found, stable info.root (referenced.2 snapshot present info found)]

/-- Any supported later uniform-root program preserves captured source correspondence and all referenced keys. -/
theorem program_preserves {Value : Type} (hmac : HmacSha512)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo.Spec Value)
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (result : Value × RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (symbolic : State Key) (actual : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (prior : Valid hmac before) (referenced : Referenced before symbolic)
    (related : Related (fun key => (⟨before.roots key⟩ : ratchet.RatchetChain)) symbolic actual)
    (supported : result ∈ support ((simulateQ (step hmac) work).run before)) :
    Referenced result.2 symbolic ∧ Related (fun key => (⟨result.2.roots key⟩ : ratchet.RatchetChain)) symbolic actual := by
  have keep := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program hmac work before result prior supported
  have stable := map_stable before result.2 symbolic referenced (fun key used => (keep.2 key used).2)
  constructor
  · constructor
    · intro owner info found
      exact (keep.2 info.root (referenced.1 owner info found)).1
    · intro snapshot present info found
      exact (keep.2 info.root (referenced.2 snapshot present info found)).1
  · exact ⟨stable.1.trans related.1, stable.2.trans related.2⟩

private theorem last_loop_mem (obs : List (Option Key)) (prior : Option Key) (key : Key)
    (found : obs.foldl (fun previous reply => reply.orElse (fun _ => previous)) prior = some key) :
    prior = some key ∨ some key ∈ obs := by
  induction obs generalizing prior with
  | nil => exact Or.inl found
  | cons first rest ih =>
    simp only [List.foldl_cons] at found
    cases first with
    | none =>
      rcases ih prior found with old | later
      · exact Or.inl old
      · exact Or.inr (List.mem_cons_of_mem _ later)
    | some current =>
      rcases ih (some current) found with here | later
      · exact Or.inr (by simp only [Option.some.injEq] at here; subst current; simp)
      · exact Or.inr (List.mem_cons_of_mem _ later)

/-- The selected final callback reference must really occur in the observations. -/
theorem last_mem (obs : List (Option Key)) (key : Key)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last obs = some key) : some key ∈ obs := by
  rcases last_loop_mem obs none key found with impossible | present
  · cases impossible
  · exact present

/-- A successful Finish adds only a callback reference already recorded in the root memo. -/
theorem finish_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (index : Nat) (reply : Option Pqxdh.Bytes) (obs : List (Option Key))
    (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots Key)
    (prior : ∀ owner info, roots owner = some info → info.root ∈ memo.used)
    (observed : ∀ key, some key ∈ obs → key ∈ memo.used) :
    ∀ owner info, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish index reply obs roots owner = some info → info.root ∈ memo.used := by
  intro owner info found
  cases reply with
  | none => exact prior owner info found
  | some response =>
    by_cases same : owner = .beacon index
    · subst owner
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish, Function.update_self] at found
      cases lastEq : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last obs with
      | none => simp [lastEq] at found
      | some key =>
        simp only [lastEq, Option.map_some, Option.some.injEq] at found
        subst info
        exact observed key (last_mem obs key lastEq)
    · have old : roots owner = some info := by simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.finish, Function.update_of_ne same] using found
      exact prior owner info old

/-- A successful Build adds only its actual retained token reference. -/
theorem build_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (handle : Nat) (reply : Option PqxdhServerRegistrationPublication.Response) (token : Option Key)
    (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots Key)
    (prior : ∀ owner info, roots owner = some info → info.root ∈ memo.used)
    (tokens : ∀ key, token = some key → key ∈ memo.used) :
    ∀ owner info, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build handle reply token roots owner = some info → info.root ∈ memo.used := by
  intro owner info found
  cases reply with
  | none => exact prior owner info found
  | some response =>
    by_cases same : owner = .serverPeer response.keyId
    · subst owner
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build, Function.update_self] at found
      cases tokenEq : token with
      | none => simp [tokenEq] at found
      | some key =>
        simp only [tokenEq, Option.map_some, Option.some.injEq] at found
        subst info
        exact tokens key tokenEq
    · have old : roots owner = some info := by simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.build, Function.update_of_ne same] using found
      exact prior owner info old

/-- Every present token reference comes from an actually retained, memo-associated session. -/
theorem token_reference_used {World : Type} (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (prior : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo store)
    (handle : Nat) (key : Key)
    (found : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference store handle = some key) :
    key ∈ memo.used := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference at found
  cases slot : store.sessions[handle]? with
  | none => simp [slot] at found
  | some entry =>
    cases entry with
    | none => simp [slot] at found
    | some ready =>
      simp only [slot, Option.join_some, Option.map_some, Option.some.injEq] at found
      subst key
      exact prior ready (List.mem_of_getElem? slot)


/-- Every actual low-query root-table update keeps all referenced keys in the same private memo. -/
theorem update_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (obs : List (Option Key)) (tokens : Nat → Option Key) (roots : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Roots Key)
    (prior : ∀ owner info, roots owner = some info → info.root ∈ memo.used)
    (observed : ∀ key, some key ∈ obs → key ∈ memo.used)
    (retained : ∀ handle key, tokens handle = some key → key ∈ memo.used) :
    ∀ owner info, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.update query reply obs tokens roots owner = some info → info.root ∈ memo.used := by
  rcases query with ((coin | command) | refused)
  · exact prior
  · cases command <;> try exact prior
    · exact build_referenced memo _ _ _ roots prior (retained _)
    · exact finish_referenced memo _ _ obs roots prior observed
  · exact prior

/-- Capturing a tested opening preserves the reference invariant using the roots held before that callback. -/
theorem note_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (depth : Option Nat)
    (entries : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster) (symbolic : State Key)
    (prior : Referenced memo symbolic) :
    ∀ snapshot ∈ RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note scope query depth entries symbolic.roots symbolic.snapshots,
      ∀ info, snapshot.origin = some info → info.root ∈ memo.used := by
  cases scope with
  | none => exact prior.2
  | some selected =>
    by_cases send : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend query
    · intro snapshot present info found
      simp only [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send, ↓reduceIte, List.mem_append, List.mem_singleton] at present
      rcases present with old | fresh
      · exact prior.2 snapshot old info found
      · subst snapshot
        exact prior.1 _ info found
    · simpa [RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, send] using prior.2

/-- One real low callback preserves the complete symbolic memo invariant, including its first-test snapshot. -/
theorem step_referenced (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (obs : List (Option Key)) (tokens : Nat → Option Key) (depth : Option Nat)
    (entries : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster) (symbolic : State Key)
    (prior : Referenced memo symbolic)
    (observed : ∀ key, some key ∈ obs → key ∈ memo.used)
    (retained : ∀ handle key, tokens handle = some key → key ∈ memo.used) :
    Referenced memo (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step scope query reply obs tokens depth entries symbolic) :=
  ⟨update_referenced memo query reply obs tokens symbolic.roots prior.1 observed retained,
   note_referenced memo scope query depth entries symbolic prior⟩

/-- Build token references are drawn from the real one-use store, so the per-step invariant needs no separate token membership premise. -/
theorem step_from_store {World : Type} (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (store : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.State World)
    (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (obs : List (Option Key)) (depth : Option Nat)
    (entries : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.Roster) (symbolic : State Key)
    (prior : Referenced memo symbolic)
    (storeReferenced : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStoreMemo.Referenced memo store)
    (observed : ∀ key, some key ∈ obs → key ∈ memo.used) :
    Referenced memo (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessStep.step scope query reply obs
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessTokenStore.reference store) depth entries symbolic) :=
  step_referenced memo scope query reply obs _ depth entries symbolic prior observed
    (token_reference_used memo store storeReferenced)

#guard_full_output_values step_from_store includes [step_referenced, token_reference_used]

#guard_full_output_values step_referenced includes [update_referenced, note_referenced]

#guard_full_output_values finish_referenced includes [last_mem]

#guard_full_output_values program_preserves includes [map_stable, RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.program]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.Referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.Referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.cold' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.cold


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.cold_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.cold_referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.cold_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.cold_related


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.map_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.map_stable


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.program_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.program_preserves


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.last_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.last_mem


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.finish_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.finish_referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.build_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.build_referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.token_reference_used' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.token_reference_used


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.update_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.update_referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.note_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.note_referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.step_referenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.step_referenced


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.step_from_store' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessMemoState.step_from_store
