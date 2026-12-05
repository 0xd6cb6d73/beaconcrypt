-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceInitial
/-! The selected head constructor is exactly its source coordinate at the chosen stable fresh ordinal. Missing heads, missing origins and literal None tags cannot select the root constructor; finite-index comparison uses only the chosen Fin bound, not a global log-length premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open PqxdhCorrelatedExtractFamily (Message)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (freshOrdinal finIndex)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)

theorem origin_root_iff (index : Nat) (log : List Message) (value : RootO) (prior : Origin index log value) :
    value.1 = .root ↔ ∃ coordinate, value.2 = some coordinate ∧ freshOrdinal coordinate log = index := by
  obtain ⟨handle, tag⟩ := value
  obtain ⟨_kind, classified⟩ := prior
  cases tag with
  | none =>
      obtain ⟨chain, rfl⟩ := classified
      simp
  | some coordinate =>
      constructor
      · intro selected
        exact ⟨coordinate, rfl, classified.2.mp selected⟩
      · rintro ⟨other, same, ordinal⟩
        have equal : coordinate = other := Option.some.inj same
        subst other
        exact classified.2.mpr ordinal

def headTagO (state : StateG RootO source KemSK) : Option Message :=
  state.snapshots.head?.bind fun snapshot => snapshot.origin.bind fun info => info.root.2

def HeadRootO (state : StateG RootO source KemSK) : Prop :=
  ∃ snapshot, state.snapshots.head? = some snapshot ∧ ∃ info, snapshot.origin = some info ∧ info.root.1 = .root

theorem finIndex_selected {N : Nat} (index : Fin N) (coordinate : Message) (log : List Message) :
    finIndex N coordinate log = some index ↔ freshOrdinal coordinate log = index.val := by
  by_cases bounded : freshOrdinal coordinate log < N
  · simp only [finIndex, dite_eq_left bounded, Option.some.injEq, Fin.ext_iff]
  · simp only [finIndex, dite_eq_right bounded, reduceCtorEq, false_iff]
    intro equal
    apply bounded
    rw [equal]
    exact index.isLt

theorem tagIndex_root {N : Nat} (index : Fin N) (log : List Message) (value : RootO)
    (prior : Origin index.val log value) :
    value.2.bind (fun coordinate => finIndex N coordinate log) = some index ↔ value.1 = .root := by
  rw [origin_root_iff index.val log value prior]
  simp only [Option.bind_eq_some_iff, finIndex_selected]

theorem headRoot_index_iff {N : Nat} (index : Fin N) (log : List Message) (state : StateG RootO source KemSK)
    (prior : ClientOrigins index.val log state) :
    (headTagO state).bind (fun coordinate => finIndex N coordinate log) = some index ↔ HeadRootO state := by
  cases head : state.snapshots.head? with
  | none => simp [headTagO, HeadRootO, head]
  | some snapshot =>
      cases origin : snapshot.origin with
      | none => simp [headTagO, HeadRootO, head, origin]
      | some info =>
          have classified := prior.snapshots snapshot (List.mem_of_head? head) info origin
          simpa [headTagO, HeadRootO, head, origin] using tagIndex_root index log info.root classified

theorem joint_head_origin (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (state : ClientStateO n source P KemSK) (prior : JointInvO hmac index state)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.Snapshot RootO)
    (head : state.1.snapshots.head? = some snapshot)
    (info : RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.Info RootO)
    (found : snapshot.origin = some info) :
    Origin index (labelsH state.2.1.1.2.2) info.root ∧
      info.kind = ownerKind (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner snapshot.scope.handle) :=
  ⟨prior.origins.snapshots snapshot (List.mem_of_head? head) info found,
    prior.kinds.snapshots snapshot (List.mem_of_head? head) info found⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.origin_root_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.origin_root_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headTagO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headTagO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.HeadRootO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.HeadRootO

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.finIndex_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.finIndex_selected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagIndex_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.tagIndex_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headRoot_index_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.headRoot_index_iff

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_head_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_head_origin
