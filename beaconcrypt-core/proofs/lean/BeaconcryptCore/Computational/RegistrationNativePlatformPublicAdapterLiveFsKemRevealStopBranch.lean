-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop
import BeaconcryptCore.Computational.RegistrationNativeKemEarlyOnline
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Early KEM branches with only the selected handle excluded from reveals. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch
open PqxdhKemIndCca
open PqxdhInitializerSecrecy (kemAmbientImpl)
open RegistrationNativeKemInterface (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop (IsSelectedReveal candidate_program_source intercept_quiet)
variable {κ ι KemSK Auxiliary : Type} {ambient : OracleSpec κ} {base : OracleSpec ι}

theorem branch_source (baseImpl : QueryImpl base ProbComp)
    (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (initial : ProbComp Auxiliary)
    (work : OracleComp (Spec ambient KemSK) Bool) (count : Nat) (selected : Fin (count + 1)) (real : Bool)
    (bounded : work.IsQueryBoundP (RegistrationNativeKemReservation.IsCreate (ambient := ambient) (KemSK := KemSK)) count)
    (noReveal : work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected.val) 0) :
    RegistrationNativeKemEarlyGame.branch baseImpl kem other initial work count selected real =
      RegistrationNativeKemEarlyLiveSource.source baseImpl kem other initial work count selected real := by
  rw [RegistrationNativeKemEarlyCandidateSource.branch_source]
  unfold RegistrationNativeKemEarlyCandidateSource.source RegistrationNativeKemEarlyLiveSource.source
  simp only [RegistrationNativeKemTotalChallenge.sourcePrepare, RegistrationNativeKemEarlySource.empty_prepare,
    bind_assoc, pure_bind]
  apply bind_congr
  intro chosen
  apply bind_congr
  intro others
  apply bind_congr
  intro localState
  apply bind_congr
  intro pair
  apply bind_congr
  intro uniform
  have actual := candidate_program_source baseImpl kem other selected.val
    (List.ofFn (selected.insertNth chosen others)) pair.1 (if real then pair.2 else uniform)
    (RegistrationNativeKemEarlyGame.intercept chosen.1 pair.1 (if real then pair.2 else uniform) work) count
    (RegistrationNativeKemEarlyBudget.create_bound _ _ _ work count bounded)
    (intercept_quiet _ _ _ _ work noReveal)
    (localState, PqxdhDynamicKemRouter.empty) rfl (by simp [PqxdhDynamicKemRouter.empty])
  have mapped := congrArg (Functor.map (fun result => result.1.getD false)) actual
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map_def, id_eq,
    RegistrationNativeKemPoolSource.project, PqxdhDynamicKemRouter.sourcePool, PqxdhDynamicKemRouter.empty,
    PqxdhLiveKemBirth.empty, List.take_zero, Option.getD_some, bind_pure_comp] using mapped


theorem branch_online (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
    (other : QueryImpl ambient (StateT Auxiliary ProbComp)) (initial : ProbComp Auxiliary)
    (work : OracleComp (Spec ambient KemSK) Bool) (count : Nat) (selected : Fin (count + 1)) (real : Bool)
    (bounded : work.IsQueryBoundP (RegistrationNativeKemReservation.IsCreate (ambient := ambient) (KemSK := KemSK)) count)
    (noReveal : work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected.val) 0) :
    RegistrationNativeKemEarlyGame.branch baseImpl kem other initial work count selected real =ᵈ (do
      let chosen ← simulateQ (kemAmbientImpl baseImpl) kem.keygen
      let others ← PqxdhLiveKemSelection.sampleFamily (simulateQ (kemAmbientImpl baseImpl) kem.keygen) count
      let localState ← initial
      let pair ← simulateQ (kemAmbientImpl baseImpl) (kem.encaps chosen.1)
      let uniform ← $ᵗ MlKemSharedSecret
      let candidate := if real then pair.2 else uniform
      (simulateQ (RegistrationNativeKemEarlyOnline.online baseImpl kem other selected.val (List.ofFn (selected.insertNth chosen others))
        chosen.1 pair.1 candidate) work).run' ((localState, PqxdhLiveKemBirth.empty), none)) := by
  rw [branch_source baseImpl kem other initial work count selected real bounded noReveal]
  unfold RegistrationNativeKemEarlyLiveSource.source
  apply _root_.EvalDistEq.bind_right
  intro chosen
  apply _root_.EvalDistEq.bind_right
  intro others
  apply _root_.EvalDistEq.bind_right
  intro localState
  apply _root_.EvalDistEq.bind_right
  intro pair
  apply _root_.EvalDistEq.bind_right
  intro uniform
  have result := (RegistrationNativeKemEarlyOnline.program_source baseImpl kem other selected.val (List.ofFn (selected.insertNth chosen others))
    chosen.1 pair.1 (if real then pair.2 else uniform) work (localState, PqxdhLiveKemBirth.empty)).symm.map Prod.fst
  simpa only [StateT.run'_eq, Functor.map_map, Function.comp_def, Prod.map_def, id_eq] using result



example {Result : Type} (work : OracleComp (Spec ambient KemSK) Result) (selected : Nat)
    (quiet : work.IsQueryBoundP (RegistrationNativeKemPoolSource.IsReveal (ambient := ambient) (KemSK := KemSK)) 0) :
    work.IsQueryBoundP (IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected) 0 := by
  apply IsQueryBoundP.of_imp _ quiet
  intro query selectedQuery
  rcases query with query | (query | query)
  · exact False.elim selectedQuery
  · cases query <;> simp_all [IsSelectedReveal, RegistrationNativeKemPoolSource.IsReveal]
  · exact False.elim selectedQuery

#guard_full_output_values branch_source includes [candidate_program_source, intercept_quiet]
#guard_full_output_values branch_online includes [branch_source, RegistrationNativeKemEarlyOnline.program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch.branch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch.branch_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch.branch_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch.branch_online
