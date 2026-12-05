-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The private live template compiles from the root service into the identical correlated family. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat)

noncomputable def client (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) : OracleComp PqxdhCorrelatedExpand.RootSpec Bool := do
  let before ← PqxdhCorrelatedExpand.rootCoins initial
  Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks ambient selected pairs publicKey challenge selectedAccept) template).run before

/-- Compiling the root service preserves the exact family client and internal template. -/
theorem client_compile (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template) =
      RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client setup checks ambient selected pairs publicKey challenge selectedAccept initial template := by
  simp only [client, RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client, simulateQ_bind,
    PqxdhCorrelatedExpand.compile_coins, simulateQ_map, RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expand_compile]

/-- The same root query cap carries through initial sampling and the complete adaptive template. -/
theorem client_roots (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) (cap : Nat)
    (bounded : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK)) cap) :
    (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _)
  intro before _
  apply (isQueryBoundP_map_iff _ _ _).2
  exact RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.program_roots setup checks ambient selected pairs publicKey challenge selectedAccept template cap bounded before

noncomputable def loss (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) (cap : Nat) : ENNReal :=
  ∑ index ∈ Finset.range cap, ENNReal.ofReal
    ((PqxdhSecretInputKdf.hmacPrfRealGame setup.hmac (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template) index)).boolDistance
      (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
        (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template) index)))

/-- The random correlated family reaches the uniform-root game with the existing ordered HMAC losses. -/
theorem expand_bound (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool) (cap : Nat)
    (bounded : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK)) cap) :
    ENNReal.ofReal ((PqxdhCorrelatedExtractFamily.randomGame
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamily.client setup checks ambient selected pairs publicKey challenge selectedAccept initial template)).boolDistance
      (PqxdhCorrelatedExpandHybrid.uniformGame (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template))) ≤
      loss setup checks ambient selected pairs publicKey challenge selectedAccept initial template cap := by
  rw [← client_compile setup checks ambient selected pairs publicKey challenge selectedAccept initial template,
    PqxdhCorrelatedExpand.expandedGame_eq]
  have bound := PqxdhCorrelatedExpandHybrid.expanded_uniform_bound setup.hmac
    (client setup checks ambient selected pairs publicKey challenge selectedAccept initial template) cap
    (client_roots setup checks ambient selected pairs publicKey challenge selectedAccept initial template cap bounded)
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  unfold loss ProbComp.boolDistance at *
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]

#guard_full_output_values expand_bound includes [client_compile, client_roots, PqxdhCorrelatedExpandHybrid.expanded_uniform_bound]
#guard_full_output_values client_compile includes [RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expand_compile]
#guard_full_output_values client_roots includes [RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.program_roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.expand_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.expand_bound
