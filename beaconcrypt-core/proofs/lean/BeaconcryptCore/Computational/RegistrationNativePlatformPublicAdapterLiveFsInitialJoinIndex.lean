-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoinCaptured
/-! The initial finite-index gate uses the actual captured dispatch tag and projected Word log. It retains the same fresh ordinal and reaches the same observer labels without a record-client substitution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
open RegistrationNativePlatformPublicAdapterLiveFsInitialProvenance
open RegistrationNativePlatformPublicAdapterLiveFsInitialTag (dispatchTag)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (capturedRoot StateGI)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (labelsH labels_render mapViewG realizeRootO RootO)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (labels)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexFresh (finIndex freshOrdinal)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (Runtime renderRead)
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The original finite root-index test on the initial GI carrier and its same projected Word log. -/
noncomputable def indexOfI {Value : Type} (N : Nat)
    (point : Value × ByteStateOI n source P KemSK) : Option (Fin N) :=
  (dispatchTag point.2.1).bind fun message => finIndex N message (labels point.2.2.1.1.2.2)

/-- Equality to an existing finite index supplies its own bound, with no caller bound certificate. -/
theorem initial_finIndex_eq (N : Nat) (message : Message) (log : List Message) (index : Fin N) :
    finIndex N message log = some index ↔ freshOrdinal message log = index.val := by
  constructor
  · intro found
    unfold finIndex at found
    split at found
    · exact congrArg Fin.val (Option.some.inj found)
    · cases found
  · intro same
    have below : freshOrdinal message log < N := by
      rw [same]
      exact index.isLt
    unfold finIndex
    split
    · exact congrArg some (Fin.ext same)
    · contradiction

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]

/-- The actual projected Word trace has exactly the same observer coordinate log. -/
theorem initial_projected_labels (cfg : Runtime n source P KemSK E base)
    (root : RootOutput) (before : ClientStateOI n source P KemSK) :
    labels (projectInitialO cfg root before).2.1.1.2.2 = labelsH before.2.1.1.2.2 := by
  change labels (before.2.1.1.2.2.map (renderRead cfg.setup.source root)) = _
  exact labels_render cfg.setup.source root before.2.1.1.2.2

/-- The actual initial finite-index gate agrees with the captured root constructor at the same invariant point. -/
theorem initial_index_root_iff {Value : Type} (cfg : Runtime n source P KemSK E base)
    (N : Nat) (index : Fin N) (root : RootOutput) (point : Value × ClientStateOI n source P KemSK)
    (valid : InitialInvOI cfg.setup.hmac index.val point.2) :
    indexOfI N (Prod.map id (projectInitialO cfg root) point) = some index ↔
      capturedRoot (eraseInitialO point.2).1 = some .root := by
  have mapCaptured {A B : Type} (f : A → B) (state : StateGI A source KemSK) :
      capturedRoot (mapStateGI f state) = (capturedRoot state).map f := by
    cases selected : state.selected with
    | none => simp [capturedRoot, mapStateGI, selected]
    | some held => simp [capturedRoot, mapStateGI, mapDispatchGI, mapViewG, selected]
  change ((dispatchTag (projectInitialO cfg root point.2).1).bind fun message =>
      finIndex N message (labels (projectInitialO cfg root point.2).2.1.1.2.2)) = some index ↔
    capturedRoot (mapStateGI Prod.fst point.2.1) = some .root
  rw [initial_projected_labels]
  change (((capturedRoot (mapStateGI (realizeRootO cfg.setup.source root) point.2.1)).bind Prod.snd).bind
      fun message => finIndex N message (labelsH point.2.2.1.1.2.2)) = some index ↔
    capturedRoot (mapStateGI Prod.fst point.2.1) = some .root
  simp_rw [mapCaptured]
  cases actual : capturedRoot point.2.1 with
  | none => simp
  | some saved =>
    have origin := initial_captured_origin cfg.setup.hmac index.val point.2 valid saved actual
    rcases saved with ⟨handle, tag⟩
    cases tag with
    | none =>
      obtain ⟨chain, same⟩ := origin.2
      have exactHandle : handle = .known chain := same
      simp [realizeRootO, exactHandle]
    | some coordinate =>
      have selected := origin.2.2
      simpa [realizeRootO, initial_finIndex_eq] using selected.symm

#guard_full_output_values indexOfI includes [dispatchTag, finIndex]
#guard_full_output_values initial_finIndex_eq includes [Fin.ext]
#guard_full_output_values initial_projected_labels includes [labels_render]
#guard_full_output_values initial_index_root_iff includes [initial_projected_labels, initial_finIndex_eq, initial_captured_origin]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.indexOfI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.indexOfI
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_finIndex_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_finIndex_eq
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_projected_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_projected_labels
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_index_root_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin.initial_index_root_iff

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialJoin
