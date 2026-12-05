-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! The root reduction retains the actual complete KEM preparation and one private live template. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface (cold)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {I KemSK E P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (count : Nat) (selected : Fin (count + 1)) (selectedAccept : Nat)
variable (native : Native (n := n) (source := source) (P := P)) (template : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Bool)

noncomputable def client : OracleComp PqxdhCorrelatedExpand.RootSpec Bool := do
  let prepared ← PqxdhCorrelatedExpand.rootCoins (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected)
  RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept (pure (cold native)) template

/-- Compilation preserves the actual whole KEM sampler and the exact family client. -/
theorem client_compile :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac) (client setup checks ambient count selected selectedAccept native template) =
      RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client setup checks ambient count selected selectedAccept native template := by
  simp only [client, RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client, simulateQ_bind,
    PqxdhCorrelatedExpand.compile_coins, RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_compile]

/-- The actual preparation adds no root calls to the internal template allowance. -/
theorem client_roots (cap : Nat)
    (bounded : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK)) cap) :
    (client setup checks ambient count selected selectedAccept native template).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _)
  intro prepared _
  exact RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_roots setup checks ambient selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept (pure (cold native)) template cap bounded

noncomputable def loss (cap : Nat) : ENNReal :=
  ∑ index ∈ Finset.range cap, ENNReal.ofReal
    ((PqxdhSecretInputKdf.hmacPrfRealGame setup.hmac (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
      (client setup checks ambient count selected selectedAccept native template) index)).boolDistance
      (PqxdhSecretInputKdf.hmacPrfRandomGame (PqxdhCorrelatedExpandHybrid.indexedReduction setup.hmac
        (client setup checks ambient count selected selectedAccept native template) index)))

/-- The prepared random-family game reaches uniform roots at the ordered HMAC cost. -/
theorem expand_bound (cap : Nat)
    (bounded : template.IsQueryBoundP (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK)) cap) :
    ENNReal.ofReal ((PqxdhCorrelatedExtractFamily.randomGame
      (RegistrationNativePlatformPublicAdapterLiveFsExtractPrepared.client setup checks ambient count selected selectedAccept native template)).boolDistance
      (PqxdhCorrelatedExpandHybrid.uniformGame (client setup checks ambient count selected selectedAccept native template))) ≤
      loss setup checks ambient count selected selectedAccept native template cap := by
  rw [← client_compile setup checks ambient count selected selectedAccept native template, PqxdhCorrelatedExpand.expandedGame_eq]
  have bound := PqxdhCorrelatedExpandHybrid.expanded_uniform_bound setup.hmac
    (client setup checks ambient count selected selectedAccept native template) cap
    (client_roots setup checks ambient count selected selectedAccept native template cap bounded)
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  unfold loss ProbComp.boolDistance at *
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]

#guard_full_output_values client_compile includes [RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_compile]
#guard_full_output_values client_roots includes [RegistrationNativePlatformPublicAdapterLiveFsExpandGeneric.client_roots]
#guard_full_output_values expand_bound includes [client_compile, client_roots, PqxdhCorrelatedExpandHybrid.expanded_uniform_bound]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.client_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.loss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.expand_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsExpandPrepared.expand_bound
