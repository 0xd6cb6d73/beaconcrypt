-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The actual KEM preparation sampler remains inside one private live correlated-family client. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (Book cold)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (native : Native (n := n) (source := source) (P := P)) (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool)

noncomputable def client : OracleComp PqxdhCorrelatedExtractFamily.FamilySpec Bool := do
  let prepared ← PqxdhCorrelatedExtractFamily.coins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
  RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept (pure (cold native)) template

noncomputable def onlineGame (book : Book) : ProbComp Bool := do
  let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected
  let candidate ← $ᵗ MlKemSharedSecret
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online setup ambient selected.val prepared.pairs prepared.publicKey prepared.challenge candidate)
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) template)).run (((native, book), PqxdhLiveKemBirth.empty), none)

/-- The actual prepared private client uses precisely the same online source for every challenge candidate. -/
theorem client_online (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (candidate : MlKemSharedSecret) (book : Book) :
    simulateQ (PqxdhCorrelatedExtractFamily.realImpl setup.hmac candidate)
      (client setup checks ambient count selected selectedAccept native template) = (do
        let prepared ← RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected
        Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online setup ambient selected.val prepared.pairs prepared.publicKey prepared.challenge candidate)
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) template)).run (((native, book), PqxdhLiveKemBirth.empty), none)) := by
  simp only [client, simulateQ_bind, PqxdhCorrelatedExtractFamily.coins_real]
  apply bind_congr
  intro prepared
  simpa only [pure_bind, RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold_source] using
    RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric.client_online setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept candidate correct (pure (cold native)) book template

/-- The independent uniform candidate commutes with the actual complete preparation sampler. -/
theorem realGame_online (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (book : Book) :
    PqxdhCorrelatedExtractFamily.realGame setup.hmac (client setup checks ambient count selected selectedAccept native template) =ᵈ
      onlineGame setup checks ambient count selected selectedAccept native template book := by
  unfold PqxdhCorrelatedExtractFamily.realGame onlineGame
  simp only [client_online setup checks ambient count selected selectedAccept native template correct _ book]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-- The real early KEM hybrid runs the same prepared online game when the selected handle stays private. -/
theorem hybrid_online (book : Book)
    (bounded : (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept) template).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) count)
    (quiet : (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept) template).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK) selected.val) 0) :
    RegistrationNativeKemEarlyGame.branch setup.baseImpl setup.kem
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (pure (native, book)) (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) template) count selected false =ᵈ
      onlineGame setup checks ambient count selected selectedAccept native template book := by
  have sourceLaw := RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch.branch_online setup.baseImpl setup.kem
    (RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
    (pure (native, book)) (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) template)
    count selected false bounded quiet
  have identityMap (work : ProbComp Bool) : (fun bit : Bool => bit) <$> work = work := id_map work
  simpa only [onlineGame, RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare, bind_assoc, pure_bind,
    Bool.false_eq_true, ite_false, StateT.run'_eq, identityMap, RegistrationNativePlatformPublicAdapterArchivalWordModeEarly.online,
    RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other] using sourceLaw


/-- The selected-handle KEM hybrid is the real family game for the very same prepared private template. -/
theorem hybrid_family (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) (book : Book)
    (bounded : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.Active (n := n) (source := source) (KemSK := KemSK) .create) count)
    (quiet : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.SelectedActive (n := n) (source := source) (KemSK := KemSK) selected.val) 0) :
    RegistrationNativeKemEarlyGame.branch setup.baseImpl setup.kem
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedRouting.other setup ambient (PqxdhJointDhExtractFamily.actualExtract setup.hmac))
      (pure (native, book)) (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile setup checks selectedAccept) template) count selected false =ᵈ
      PqxdhCorrelatedExtractFamily.realGame setup.hmac (client setup checks ambient count selected selectedAccept native template) := by
  have creates := RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound (n := n) (source := source) (E := E) setup checks selectedAccept .create template count bounded
  have creates' : (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedEarly.compile (E := E) setup checks selectedAccept) template).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E)) (KemSK := KemSK)) count := by
    apply (isQueryBoundP_congr_pred _).mp creates
    intro query
    rcases query with query | (query | key)
    · rfl
    · cases query <;> simp [RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.predicate,
        RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate,
        RegistrationNativeKemCompilerFootprint.predicate, RegistrationNativeKemReservation.IsCreate]
    · rfl
  have selectedQuiet := RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected (n := n) (source := source) (E := E) setup checks selectedAccept selected.val template 0 quiet
  exact (hybrid_online setup checks ambient count selected selectedAccept native template book creates' selectedQuiet).trans
    (realGame_online setup checks ambient count selected selectedAccept native template correct book).symm

#guard_full_output_values client_online includes [RegistrationNativePlatformPublicAdapterLiveFsExtractGeneric.client_online]
#guard_full_output_values hybrid_online includes [RegistrationNativePlatformPublicAdapterLiveFsKemRevealStopBranch.branch_online]
#guard_full_output_values hybrid_family includes [hybrid_online, realGame_online,
  RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_bound,
  RegistrationNativePlatformPublicAdapterLiveFsIndexedCaps.program_selected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.onlineGame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.onlineGame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client_online

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.realGame_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.realGame_online

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_online' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_online

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.hybrid_family
