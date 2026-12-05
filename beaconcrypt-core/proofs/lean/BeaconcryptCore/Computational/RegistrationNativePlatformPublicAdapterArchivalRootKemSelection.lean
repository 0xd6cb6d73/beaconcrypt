-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps
import BeaconcryptCore.Computational.RegistrationNativeKemSelectedSource
import BeaconcryptCore.Computational.RegistrationNativeKemTotalSource
/-! The complete public source-derived root-aware archival client has its ordinary selected KEM comparison in either real or R1 Extract interpretation. Its all-reply creation/no-reveal bills are derived from the original admitted public program, rather than supplied as a whole-client premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (checks : Checks)
abbrev Client := RegistrationNativeKemServerState.State n source
abbrev Ambient := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Ambient (n := n) (source := source) (E := E)
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (Client (n := n) (source := source) × P) ProbComp))
variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (book : Book) (past : Archive)

noncomputable def firstProgram (initial : RegistrationNativeExperiment.Initial n KemSK source) :=
  RegistrationNativePlatformPublicAdapterLedgerCompile.program setup.source.crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds mode (first initial.public)

noncomputable def program (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Bool :=
  RegistrationNativePlatformPublicAdapterArchivalRootKemSource.client (setup := setup) (checks := checks) initial.created
    (RegistrationNativeKemServerState.project initial.state) past (firstProgram setup bounds mode first initial) (after initial.public)

noncomputable def other := RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.other setup ordinary extractImpl

noncomputable def real (initial : RegistrationNativeExperiment.Initial n KemSK source) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation setup ordinary extractImpl)
    (program setup checks bounds mode first after past initial)).run
      (((RegistrationNativeKemServerState.project initial.state, previous), book), PqxdhLiveKemBirth.empty)

noncomputable def adversary (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selected : Fin (budget.create + 1)) (index : Nat) : PqxdhKemIndCca.OneKeyAdversary setup.kem :=
  RegistrationNativeKemTotalGame.adversary setup.baseImpl setup.kem (other setup ordinary extractImpl)
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after past initial) budget.create selected index

noncomputable def hybrid (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selected : Fin (budget.create + 1)) (index : Nat) : ProbComp Bool :=
  RegistrationNativeKemTotalGame.branch setup.baseImpl setup.kem (other setup ordinary extractImpl)
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after past initial) budget.create selected index false

noncomputable def loss (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selected : Fin (budget.create + 1)) (index : Nat) : ℝ :=
  (setup.kem.IND_CCA_Advantage (PqxdhInitializerSecrecy.runtimeOfImpl (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl))
    (adversary setup checks ordinary extractImpl bounds mode first after budget previous book past initial selected index).toINDCCA).toReal +
      RegistrationNativeKemTotalCorrectness.correctnessError setup.baseImpl setup.kem

/-- The full root-aware first/capture/post program derives the exact ordinary KEM reservation bills from the original public budget. -/
theorem public_bills (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public)) :
    (program (E := E) setup checks bounds mode first after past initial).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate (ambient := Ambient (n := n) (source := source) (E := E)) (KemSK := KemSK)) budget.create ∧
    (program (E := E) setup checks bounds mode first after past initial).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal (ambient := Ambient (n := n) (source := source) (E := E)) (KemSK := KemSK)) 0 := by
  have bills := RegistrationNativePlatformPublicAdapterArchivalRootSourceCaps.public_client_bills
    (n := n) (source := source) (E := E) setup checks initial.created
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    initial.public.serverKeyId bounds mode (first initial.public) budget bounded
    (RegistrationNativeKemServerState.project initial.state) past (after initial.public)
  have creators := RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.reassociate_bound .create _ budget.create bills.1
  have reveals := RegistrationNativePlatformPublicAdapterArchivalRootCapabilities.reassociate_bound .reveal _ 0 bills.2
  constructor
  · apply (isQueryBoundP_congr_pred
      (p := RegistrationNativeKemCompilerFootprint.predicate (Ambient (n := n) (source := source) (E := E)) KemSK .create)
      (p' := RegistrationNativeKemReservation.IsCreate (ambient := Ambient (n := n) (source := source) (E := E)) (KemSK := KemSK)) ?_).mp creators
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemReservation.IsCreate]
    · rfl
  · apply (isQueryBoundP_congr_pred
      (p := RegistrationNativeKemCompilerFootprint.predicate (Ambient (n := n) (source := source) (E := E)) KemSK .reveal)
      (p' := RegistrationNativeKemPoolSource.IsReveal (ambient := Ambient (n := n) (source := source) (E := E)) (KemSK := KemSK)) ?_).mp reveals
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemPoolSource.IsReveal]
    · rfl

/-- The whole root-aware archival client has the exact selected-first ordinary KEM distribution, retaining complete and unmatched executions. -/
theorem selected_source (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) :
    EvalDistEq (real setup checks ordinary extractImpl bounds mode first after previous book past initial)
      (RegistrationNativeKemTotalSource.source setup.baseImpl setup.kem (other setup ordinary extractImpl)
        (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
        (program setup checks bounds mode first after past initial) budget.create selected) := by
  have bills := public_bills (E := E) setup checks bounds mode first after budget past initial bounded
  have law := (RegistrationNativeKemSelectedSource.selected_source setup.baseImpl setup.kem
    (other setup ordinary extractImpl) (program setup checks bounds mode first after past initial) budget.create selected
    (bills.1.mono (Nat.le_succ _)) bills.2 ((RegistrationNativeKemServerState.project initial.state, previous), book)).map
      (fun result => result.1.getD false)
  simpa only [real, RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.implementation, other,
    RegistrationNativeKemTotalSource.source, Functor.map_map, Function.comp_def, Option.getD_some,
    map_bind, pure_bind, RegistrationNativeKemPoolSource.project, Prod.map, id_eq, bind_pure_comp] using law

/-- The exact root-aware first/reveal/post client has an ordinary two-sided selected-KEM hop with coefficient-one IND-CCA and correctness losses in either Extract interpretation. -/
theorem source_close (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selected : Fin (budget.create + 1)) (index : Nat) :
    (real setup checks ordinary extractImpl bounds mode first after previous book past initial).boolDistance
      (hybrid setup checks ordinary extractImpl bounds mode first after budget previous book past initial selected index) ≤
        loss setup checks ordinary extractImpl bounds mode first after budget previous book past initial selected index := by
  have original := selected_source setup checks ordinary extractImpl bounds mode first after budget previous book past initial bounded selected
  have reconstruction := RegistrationNativeKemTotalSource.source_real setup.baseImpl setup.kem
    (other setup ordinary extractImpl) (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after past initial) budget.create selected index
  have same := original.trans reconstruction.symm
  have eventEq := same.prEvent_eq (fun result => result = true)
  have bound := RegistrationNativeKemTotalCorrectness.source_close setup.baseImpl setup.kem functional
    (other setup ordinary extractImpl) (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (program setup checks bounds mode first after past initial) budget.create selected index
  simpa only [hybrid, loss, adversary, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, eventEq] using bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.public_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.public_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.source_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.source_close
