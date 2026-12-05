-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
import BeaconcryptCore.Computational.RawCtxSelectedMessageKdf
import BeaconcryptCore.Computational.PqxdhFinalMaterialKeySplit
/-! After the selected eager full76 response has been justified, the opaque cell interpreter is independent of its first32 message-key coordinate. Earlier cells, every future production step, known-input evaluation and all chain reveals remain exact. No independence or output-separation premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (chainAt cellAt)
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (slotAt implementation)
open RawCtxSelectedMessageKdf (response)
open RawCtxFullPreimageTester (production)

private theorem response_parts (key : RootOutput) (nonce : NonceOutput) (next : RootOutput) :
    material (response key nonce next) = (key, nonce) ∧ nextChain (response key nonce next) = next := by
  have split : materialChainEquiv (response key nonce next) =
      (material (response key nonce next), nextChain (response key nonce next)) := rfl
  simp only [response, Equiv.apply_symm_apply] at split
  exact ⟨(Prod.mk.inj split).1.symm, (Prod.mk.inj split).2.symm⟩

private theorem prefix_get (prior rest : List FullOutput) (index : Nat) (fallback : FullOutput)
    (small : index < prior.length) : (prior ++ rest).getD index fallback = prior.getD index fallback := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left small]

private theorem at_get (prior : List FullOutput) (value fallback : FullOutput) :
    (prior ++ [value]).getD prior.length fallback = value := by
  simp [List.getD_eq_getElem?_getD]

private theorem beyond_get (prior : List FullOutput) (index : Nat) (fallback : FullOutput)
    (large : prior.length ≤ index) : prior.getD index fallback = fallback := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none large]

/-- Changing only the selected message key leaves every lineage chain identical, including all later production cells. -/
theorem chains (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (prior : List FullOutput)
    (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) (index : Nat) :
    chainAt source start (prior ++ [response key nonce next]) index =
      chainAt source start (prior ++ [response key' nonce next]) index := by
  induction index with
  | zero => rfl
  | succ index ih =>
    simp only [chainAt]
    rcases Nat.lt_trichotomy index prior.length with small | equal | large
    · rw [prefix_get _ _ _ _ small, prefix_get _ _ _ _ small, ih]
    · subst index
      rw [at_get, at_get, (response_parts key nonce next).2, (response_parts key' nonce next).2]
    · have left : (prior ++ [response key nonce next]).length ≤ index := by simp only [List.length_append, List.length_singleton]; omega
      have right : (prior ++ [response key' nonce next]).length ≤ index := by simp only [List.length_append, List.length_singleton]; omega
      rw [beyond_get _ _ _ left, beyond_get _ _ _ right, ih]

private theorem other_cell (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (prior : List FullOutput)
    (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) (index : Nat) (different : index ≠ prior.length) :
    cellAt source start (prior ++ [response key nonce next]) index =
      cellAt source start (prior ++ [response key' nonce next]) index := by
  unfold cellAt
  rcases Nat.lt_or_gt_of_ne different with small | large
  · rw [prefix_get _ _ _ _ small, prefix_get _ _ _ _ small, chains]
  · have left : (prior ++ [response key nonce next]).length ≤ index := by simp only [List.length_append, List.length_singleton]; omega
    have right : (prior ++ [response key' nonce next]).length ≤ index := by simp only [List.length_append, List.length_singleton]; omega
    rw [beyond_get _ _ _ left, beyond_get _ _ _ right, chains]

/-- Opaque selected material exposes only the retained nonce; all other material remains the identical actual cell value. -/
theorem slots (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (prior : List FullOutput)
    (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) (index : Nat) :
    slotAt source start (prior ++ [response key nonce next]) prior.length index =
      slotAt source start (prior ++ [response key' nonce next]) prior.length index := by
  by_cases selected : index = prior.length
  · subst index
    simp only [slotAt, ite_true, cellAt, at_get, (response_parts key nonce next).1, (response_parts key' nonce next).1]
  · simp only [slotAt, selected, ite_false, other_cell source start prior key key' nonce next index selected]

/-- The entire opaque cell service is independent of the selected uniform message-key coordinate, without excluding equal known keys or reads. -/
theorem service (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (prior : List FullOutput)
    (key key' : RootOutput) (nonce : NonceOutput) (next : RootOutput) (stop : Nat) :
    implementation source start (prior ++ [response key nonce next]) stop prior.length =
      implementation source start (prior ++ [response key' nonce next]) stop prior.length := by
  funext query
  cases query with
  | known address => rfl
  | step index => simp only [implementation, slots source start prior key key' nonce next index]
  | reveal index => simp only [implementation, chains source start prior key key' nonce next index]

/-- The executable cell interpreter retains only the nonce and next chain of the selected eager response. -/
noncomputable def keyFree (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (prior : List FullOutput)
    (nonce : NonceOutput) (next : RootOutput) (stop : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec ProbComp :=
  implementation source start (prior ++ [response default nonce next]) stop prior.length

/-- The justified full76 sample gives the ordinary uniform challenger key after the retained nonce and next chain, with the entire private event observation preserved. -/
theorem selected_draw {I Result : Type} {Other : OracleSpec I}
    (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (prior : List FullOutput) (stop : Nat)
    (other : RootOutput → QueryImpl Other ProbComp)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec + Other) Result) :
    EvalDistEq
      (do let output ← $ᵗ FullOutput
          (fun result => (output, result)) <$> simulateQ
            (implementation source start (prior ++ [output]) stop prior.length + other (material output).1) work)
      (do let nonce ← $ᵗ NonceOutput
          let next ← $ᵗ RootOutput
          let key ← $ᵗ RootOutput
          (fun result => (response key nonce next, result)) <$>
            simulateQ (keyFree source start prior nonce next stop + other key) work) := by
  have split := PqxdhFinalMaterialKeySplit.complete (fun output =>
    (fun result => (output, result)) <$> simulateQ
      (implementation source start (prior ++ [output]) stop prior.length + other (material output).1) work)
  apply split.trans
  apply EvalDistEq.bind_right
  intro nonce
  apply EvalDistEq.bind_right
  intro next
  apply EvalDistEq.bind_right
  intro key
  change EvalDistEq
    ((fun result => (response key nonce next, result)) <$> simulateQ
      (implementation source start (prior ++ [response key nonce next]) stop prior.length + other (material (response key nonce next)).1) work) _
  rw [(response_parts key nonce next).1, service source start prior key default nonce next stop]
  rfl

#guard_full_output_values selected_draw includes [service, PqxdhFinalMaterialKeySplit.complete]
#guard_full_output_values keyFree excludes [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt, RawCtxSelectedMessageKey.interpret]

#guard_full_output_values service includes [slots, chains]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.chains

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.slots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.keyFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.keyFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.selected_draw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCellSampling.selected_draw
