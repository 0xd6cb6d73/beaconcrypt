-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch
import BeaconcryptCore.Computational.RegistrationNativeKemEarlySource
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Generic selected-handle KEM hop for the actual source program. -/
open OracleComp OracleSpec CoreModels
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric
open PqxdhKemIndCca
open PqxdhInitializerSecrecy (kemAmbientImpl)
open RegistrationNativeKemInterface (Spec)
variable {κ ι KemSK Auxiliary : Type} {ambient : OracleSpec κ} {base : OracleSpec ι}
variable (baseImpl : QueryImpl base ProbComp) (kem : MlKemScheme (baseSpec := base) (SK := KemSK))
variable (other : QueryImpl ambient (StateT Auxiliary ProbComp))
variable (work : OracleComp (Spec ambient KemSK) Bool) (count : Nat) (selected : Fin (count + 1)) (initial : Auxiliary)

noncomputable def real : ProbComp Bool :=
  Prod.fst <$> (simulateQ (RegistrationNativeKemInterface.source baseImpl kem ambient other) work).run (initial, PqxdhLiveKemBirth.empty)

/-- The complete actual pool source has the selected-first distribution if this particular handle is never revealed. -/
theorem selected_source
    (bounded : work.IsQueryBoundP (RegistrationNativeKemReservation.IsCreate (ambient := ambient) (KemSK := KemSK)) count)
    (quiet : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected.val) 0) :
    EvalDistEq (real baseImpl kem other work initial)
      (RegistrationNativeKemTotalSource.source baseImpl kem other (pure initial) work count selected) := by
  have law := (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.selected_source baseImpl kem other work count selected
    (bounded.mono (Nat.le_succ _)) quiet initial).map (fun result => result.1.getD false)
  simpa only [real, RegistrationNativeKemTotalSource.source, Functor.map_map, Function.comp_def, Option.getD_some,
    map_bind, pure_bind, RegistrationNativeKemPoolSource.project, Prod.map, id_eq, bind_pure_comp] using law

noncomputable def adversary : PqxdhKemIndCca.OneKeyAdversary kem :=
  RegistrationNativeKemEarlyGame.adversary baseImpl kem other (pure initial) work count selected

noncomputable def hybrid : ProbComp Bool :=
  RegistrationNativeKemEarlyGame.branch baseImpl kem other (pure initial) work count selected false

noncomputable def loss : ENNReal := ENNReal.ofReal
  ((kem.IND_CCA_Advantage (PqxdhInitializerSecrecy.runtimeOfImpl (kemAmbientImpl baseImpl))
    (adversary baseImpl kem other work count selected initial).toINDCCA).toReal +
      RegistrationNativeKemEarlyCorrectness.correctnessError baseImpl kem)

/-- The ordinary KEM security hop follows for this exact source client, without forbidding reveals of other handles. -/
theorem kem_bound (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation kem)
    (bounded : work.IsQueryBoundP (RegistrationNativeKemReservation.IsCreate (ambient := ambient) (KemSK := KemSK)) count)
    (quiet : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal (ambient := ambient) (KemSK := KemSK) selected.val) 0) :
    ENNReal.ofReal ((real baseImpl kem other work initial).boolDistance (hybrid baseImpl kem other work count selected initial)) ≤
      loss baseImpl kem other work count selected initial := by
  apply ENNReal.ofReal_le_ofReal
  have equal := (selected_source baseImpl kem other work count selected initial bounded quiet).prEvent_eq (fun result => result = true)
  have bound := RegistrationNativeKemEarlySource.source_close baseImpl kem functional other (pure initial) work count selected
  simpa only [hybrid, loss, adversary, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, equal] using bound

#guard_full_output_values selected_source includes [RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.selected_source]
#guard_full_output_values kem_bound includes [selected_source, RegistrationNativeKemEarlySource.source_close]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.real' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.adversary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.adversary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.hybrid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.kem_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsSelectionGeneric.kem_bound
