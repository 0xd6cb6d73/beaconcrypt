-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedSelection
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource
/-! The actual ordinary-KEM preparation sampler belongs inside the constructed correlated Extract adversary. One challenger candidate drives the complete ordinal-indexed native archival observation; no averaged keygen-support shortcut or source-game residual is introduced. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : Setup base KemSK) (checks : Checks)
abbrev Client := RegistrationNativeKemServerState.State n source
abbrev Book := RegistrationNativePlatformPublicAdapterArchivalRootService.State
variable (ordinary : QueryImpl (RegistrationNativePlatformPublicAdapterArchivalRootKemInterface.OldAmbient (n := n) (source := source) (E := E))
  (StateT (Client (n := n) (source := source) × P) ProbComp))
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P) (book : Book) (past : Archive)

structure Prepared (KemSK : Type) where
  publicKey : MlKem768PublicKey
  challenge : MlKem768Ciphertext
  pairs : List (MlKem768PublicKey × KemSK)

noncomputable def prepare (count : Nat) (selected : Fin (count + 1)) : ProbComp (Prepared KemSK) := do
  let chosen ← simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen
  let others ← PqxdhLiveKemSelection.sampleFamily (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen) count
  let pair ← simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) (setup.kem.encaps chosen.1)
  pure ⟨chosen.1, pair.1, List.ofFn (selected.insertNth chosen others)⟩

noncomputable def client (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool := do
  let prepared ← PqxdhCorrelatedExtractFamily.coins (prepare setup budget.create selected)
  RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val
    (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
      (RegistrationNativeKemServerState.project initial.state, previous))) initial.created past
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)

/-- The correlated Extract client samples the actual whole chosen/other-key and encapsulation preparation itself, then runs the same cold native source and complete normalized archival post observation. -/
theorem client_real (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) = (do
        let prepared ← prepare setup budget.create selected
        Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.actual setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val candidate)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.template setup bounds mode first after past initial)).run
            (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.project setup.hmac candidate
              (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (RegistrationNativeKemServerState.project initial.state, previous)))) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real]
  apply bind_congr
  intro prepared
  simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.template, RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold, pure_bind] using
    RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.client_real setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val correct candidate
      (pure (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (RegistrationNativeKemServerState.project initial.state, previous))) initial.created past
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)


noncomputable def onlineGame (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) : ProbComp Bool := do
  let prepared ← prepare setup budget.create selected
  let candidate ← $ᵗ MlKemSharedSecret
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online setup ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge candidate)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program setup checks bounds mode first after budget past initial selectedAccept)).run
      ((((RegistrationNativeKemServerState.project initial.state, previous), book), PqxdhLiveKemBirth.empty), none)

/-- The real family challenger runs the exact complete early KEM online source from the same native sample and arbitrary incoming Book. -/
theorem client_online (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) = (do
        let prepared ← prepare setup budget.create selected
        Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online setup ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge candidate)
          (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program setup checks bounds mode first after budget past initial selectedAccept)).run
            ((((RegistrationNativeKemServerState.project initial.state, previous), book), PqxdhLiveKemBirth.empty), none)) := by
  rw [client_real setup checks ordinary bounds mode first after budget previous past correct]
  apply bind_congr
  intro prepared
  exact RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.archive_cold_source setup checks ordinary selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val correct candidate
    initial.created (RegistrationNativeKemServerState.project initial.state, previous) book past
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial) (after initial.public)


/-- Moving the independent challenger candidate past the actual whole preparation sampler changes no source distribution. The full prepared secret-key family and native continuation remain inside the reduction. -/
theorem realGame_online (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    PqxdhCorrelatedExtractFamily.realGame setup.hmac
      (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) =ᵈ
      onlineGame setup checks ordinary bounds mode first after budget previous book past initial selectedAccept selected := by
  unfold PqxdhCorrelatedExtractFamily.realGame onlineGame
  simp only [client_online setup checks ordinary bounds mode first after budget previous book past correct]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _


/-- The actual complete ordinary-KEM hybrid is its literal whole preparation and indexed online source; source-derived public capability bills discharge router stopping internally. -/
theorem hybrid_online (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.hybrid setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after budget previous book past initial selectedAccept selected =ᵈ
      onlineGame setup checks ordinary bounds mode first after budget previous book past initial selectedAccept selected := by
  have bills := RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.public_bills (E := E) setup checks bounds mode first after budget past initial bounded selectedAccept
  have sourceLaw := RegistrationNativePlatformPublicAdapterArchivalEarlyPlainSource.branch_source setup.baseImpl setup.kem
    (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.other setup ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    (pure ((RegistrationNativeKemServerState.project initial.state, previous), book))
    (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.program setup checks bounds mode first after budget past initial selectedAccept)
    budget.create selected false bills.1 bills.2
  have identityMap (work : ProbComp Bool) : (fun bit : Bool => bit) <$> work = work := id_map work
  simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.hybrid, onlineGame, prepare,
    RegistrationNativeKemEarlyObservedSource.source, bind_assoc, pure_bind, Bool.false_eq_true, ite_false,
    StateT.run'_eq, identityMap, RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online,
    RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.other, RegistrationNativePlatformPublicAdapterArchivalIndexedReal.other] using sourceLaw


/-- The unchanged ordinary-KEM source hybrid is the real game of the one explicitly constructed correlated Extract adversary, including its actual complete preparation sampler. -/
theorem hybrid_family (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.hybrid setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after budget previous book past initial selectedAccept selected =ᵈ
      PqxdhCorrelatedExtractFamily.realGame setup.hmac
        (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) :=
  (hybrid_online setup checks ordinary bounds mode first after budget previous book past initial bounded selectedAccept selected).trans
    (realGame_online setup checks ordinary bounds mode first after budget previous book past correct initial selectedAccept selected).symm

/-- Every original public Accept/private-creation coordinate has an actual-source archival bound with explicit ordinary KEM, unconditional correctness and existing correlated Extract primitive summands. There is no caller whole-run or source-game residual term. -/
theorem source_bound (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (bounded : RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first initial.public))
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.real setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after previous book past initial).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected)) ≤
      RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.loss setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
        bounds mode first after budget previous book past initial selectedAccept selected +
      PqxdhCorrelatedExtractFamily.advantage setup.hmac (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) := by
  have kem := RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.source_close setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
    bounds mode first after budget previous book past functional initial bounded selectedAccept selected
  have equal := (hybrid_family setup checks ordinary bounds mode first after budget previous book past correct initial bounded selectedAccept selected).prEvent_eq (fun result => result = true)
  have extract : (RegistrationNativePlatformPublicAdapterArchivalIndexedSelection.hybrid setup checks ordinary (PqxdhJointDhExtractFamily.actualExtract setup.hmac)
      bounds mode first after budget previous book past initial selectedAccept selected).boolDistance
      (PqxdhCorrelatedExtractFamily.randomGame (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected)) =
      PqxdhCorrelatedExtractFamily.advantage setup.hmac (client setup checks ordinary bounds mode first after budget previous past initial selectedAccept selected) := by
    simp only [PqxdhCorrelatedExtractFamily.advantage, ProbComp.boolDistance, ← prEvent_eq_evalDist_singleton, equal]
  exact (ProbComp.boolDistance_triangle _ _ _).trans (add_le_add kem (le_of_eq extract))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.client_online

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.realGame_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.realGame_online

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.hybrid_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.hybrid_online

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.hybrid_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.hybrid_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.source_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.source_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract
