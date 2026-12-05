-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedReal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection
import BeaconcryptCore.Computational.RegistrationNativeKemEarlySource
/-! Original public Accept and private-creation coordinates index the complete actual archival ordinary-KEM reduction. The real branch is the unchanged original source client, and its creation/no-reveal bills are derived internally from public admission. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
open RegistrationNativePlatformPublicAdapterArchivalWordModeEarly (RoutedSpec)
open RegistrationNativePlatformPublicAdapterArchivalIndexedCaps (RoutedAmbient)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (checks : Checks)
abbrev Client := RegistrationNativeKemServerState.State n source
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (Client (n := n) (source := source) × P) ProbComp))
variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (book : Book) (past : Archive)

noncomputable def template (initial : RegistrationNativeExperiment.Initial n KemSK source) :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
    (RegistrationNativeKemServerState.project initial.state) past
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)

noncomputable def program (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept : Fin budget.accept) :
    OracleComp (RoutedSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile setup checks selectedAccept.val)
    (template setup bounds mode first after past initial)

noncomputable def other := RegistrationNativePlatformPublicAdapterArchivalIndexedReal.other setup ordinary extractImpl

noncomputable def real (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept : Fin budget.accept) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation setup ordinary extractImpl)
    (program setup checks bounds mode first after budget past initial selectedAccept)).run
      (((RegistrationNativeKemServerState.project initial.state, previous), book), PqxdhLiveKemBirth.empty)

/-- Every selected public Accept ordinal has exactly the original genuine source observation, including full classical archival capture and adaptive later services. -/
theorem real_source (initial : RegistrationNativeExperiment.Initial n KemSK source) (selectedAccept : Fin budget.accept) :
    real setup checks ordinary extractImpl bounds mode first after budget previous book past initial selectedAccept =
      RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ordinary extractImpl bounds mode first after previous book past initial := by
  unfold real program template
  rw [RegistrationNativePlatformPublicAdapterArchivalIndexedReal.client_source]
  rfl

/-- The full root-aware first/capture/post program derives the exact ordinary KEM reservation bills from the original public budget. -/
theorem public_bills (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public)) (selectedAccept : Fin budget.accept) :
    (program (E := E) setup checks bounds mode first after budget past initial selectedAccept).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate (ambient := RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) budget.create ∧
    (program (E := E) setup checks bounds mode first after budget past initial selectedAccept).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal (ambient := RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) 0 := by
  have bills := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.public_client_bills
    (n := n) (source := source) (E := E) setup checks selectedAccept.val initial.created
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds mode (first initial.public) budget bounded
    (RegistrationNativeKemServerState.project initial.state) past (after initial.public)
  have creators := bills.1
  have reveals := bills.2
  constructor
  · apply (isQueryBoundP_congr_pred
      (p := RegistrationNativeKemCompilerFootprint.predicate (RoutedAmbient (n := n) (source := source) (E := E)) KemSK .create)
      (p' := RegistrationNativeKemReservation.IsCreate (ambient := RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) ?_).mp creators
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemReservation.IsCreate]
    · rfl
  · apply (isQueryBoundP_congr_pred
      (p := RegistrationNativeKemCompilerFootprint.predicate (RoutedAmbient (n := n) (source := source) (E := E)) KemSK .reveal)
      (p' := RegistrationNativeKemPoolSource.IsReveal (ambient := RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) ?_).mp reveals
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemPoolSource.IsReveal]
    · rfl


/-- The whole root-aware archival client has the exact selected-first ordinary KEM distribution, retaining complete and unmatched executions. -/
theorem selected_source (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    EvalDistEq (real setup checks ordinary extractImpl bounds mode first after budget previous book past initial selectedAccept)
      (RegistrationNativeKemTotalSource.source setup.baseImpl setup.kem (other setup ordinary extractImpl)
        (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
        (program setup checks bounds mode first after budget past initial selectedAccept) budget.create selected) := by
  have bills := public_bills (E := E) setup checks bounds mode first after budget past initial bounded selectedAccept
  have law := (RegistrationNativeKemSelectedSource.selected_source setup.baseImpl setup.kem
    (other setup ordinary extractImpl) (program setup checks bounds mode first after budget past initial selectedAccept) budget.create selected
    (bills.1.mono (Nat.le_succ _)) bills.2 ((RegistrationNativeKemServerState.project initial.state, previous), book)).map
      (fun result => result.1.getD false)
  simpa only [real, RegistrationNativePlatformPublicAdapterArchivalIndexedReal.implementation, other,
    RegistrationNativeKemTotalSource.source, Functor.map_map, Function.comp_def, Option.getD_some,
    map_bind, pure_bind, RegistrationNativeKemPoolSource.project, Prod.map, id_eq, bind_pure_comp] using law



noncomputable def adversary (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : PqxdhKemIndCca.OneKeyAdversary setup.kem :=
  RegistrationNativeKemEarlyGame.adversary setup.baseImpl setup.kem (other setup ordinary extractImpl)
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after budget past initial selectedAccept) budget.create selected

noncomputable def hybrid (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ProbComp Bool :=
  RegistrationNativeKemEarlyGame.branch setup.baseImpl setup.kem (other setup ordinary extractImpl)
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after budget past initial selectedAccept) budget.create selected false

noncomputable def loss (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ℝ :=
  (setup.kem.IND_CCA_Advantage (PqxdhInitializerSecrecy.runtimeOfImpl (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl))
    (adversary setup checks ordinary extractImpl bounds mode first after budget previous book past initial selectedAccept selected).toINDCCA).toReal +
      RegistrationNativeKemEarlyCorrectness.correctnessError setup.baseImpl setup.kem

/-- Every original admitted public Accept/private-creation coordinate has a complete actual-source ordinary KEM hop, preserving all failed and unmatched histories and paying exactly one ordinary CCA plus unconditional correctness term. -/
theorem source_close (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ordinary extractImpl bounds mode first after previous book past initial).boolDistance
      (hybrid setup checks ordinary extractImpl bounds mode first after budget previous book past initial selectedAccept selected) ≤
      loss setup checks ordinary extractImpl bounds mode first after budget previous book past initial selectedAccept selected := by
  rw [← real_source setup checks ordinary extractImpl bounds mode first after budget previous book past initial selectedAccept]
  have original := selected_source setup checks ordinary extractImpl bounds mode first after budget previous book past initial bounded selectedAccept selected
  have equal := original.prEvent_eq (fun result => result = true)
  have bound := RegistrationNativeKemEarlySource.source_close setup.baseImpl setup.kem functional
    (other setup ordinary extractImpl) (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after budget past initial selectedAccept) budget.create selected
  simpa only [hybrid, loss, adversary, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, equal] using bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.real_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.real_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.public_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.public_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.source_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.source_close

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection
