-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExpand
/-! The actual whole ordinal-indexed uniform-root source client has its own constructed private token/root receipt execution and retained Server atom capacity. The proof preserves the full Word/native/provider poststate and persistent uniform-root cache. It does not infer this invariant from real-to-uniform statistical distance or any byte/root/material injectivity. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot
open PqxdhKemIndCca
open PqxdhCorrelatedExpand (RootOracle)
open PqxdhCorrelatedExpandHybrid (uniformImpl)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (TraceState)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word exposed)
open RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot (root)
open RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel (plain service cold)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {I KemSK E P Value : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (candidate : MlKemSharedSecret) (selectedAccept : Nat)

/-- Every actual indexed uniform-root callback has exactly the executable changed-root query with the same complete native/provider and cache coordinates. -/
theorem query (query : (Spec (n := n) (source := source)).Domain)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache) :
    (simulateQ uniformImpl ((RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept query).run before)).run cache =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (plain setup checks ambient selected pairs publicKey challenge candidate selectedAccept (root setup.hmac) query).run (before, cache) :=
  RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.program setup ambient selected pairs publicKey challenge candidate
    (exposed selectedAccept query) (word setup checks query) before cache

/-- The complete adaptive indexed root-valued program retains its entire source continuation and operational/cache poststate in the actual uniform-root experiment. -/
theorem program (work : OracleComp (Spec (n := n) (source := source)) Value)
    (before : TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) (cache : RootOracle.QueryCache) :
    (simulateQ uniformImpl ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before)).run cache =
      (fun result => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (plain setup checks ambient selected pairs publicKey challenge candidate selectedAccept (root setup.hmac)) work).run (before, cache) := by
  induction work using OracleComp.inductionOn generalizing before cache with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind selectedQuery next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [query]
    simp only [bind_map_left, ih]
    rfl

/-- Every supported actual cold uniform-root run has the same complete Word/native/provider/cache result in an executable receipt extension with at most one retained Server atom origin. -/
theorem cold_lift (work : OracleComp (Spec (n := n) (source := source)) Value)
    (native : Native (n := n) (source := source) (P := P)) (cache : RootOracle.QueryCache)
    (result : (Value × TraceState (n := n) (source := source) (P := P) (KemSK := KemSK)) × RootOracle.QueryCache)
    (supported : result ∈ support ((simulateQ uniformImpl
      ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedExpand.service setup checks ambient selected pairs publicKey challenge selectedAccept) work).run
        (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold native))).run cache)) :
    ∃ receipts : RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State,
      (result.1.1, ((result.1.2, result.2), receipts)) ∈ support ((simulateQ
        (service setup checks ambient selected pairs publicKey challenge candidate selectedAccept (root setup.hmac)) work).run (cold native cache)) ∧
      RegistrationNativePlatformPublicAdapterArchivalWordNoAtomRetention.atoms receipts ≤ 1 := by
  rw [program setup checks ambient selected pairs publicKey challenge candidate selectedAccept] at supported
  obtain ⟨plainResult, plainCalled, same⟩ := mem_support_map_peel _ _ supported
  have plainRestore : (result.1.1, (result.1.2, result.2)) = plainResult := by rw [same]
  have erased := RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.program_erase setup checks ambient selected pairs publicKey challenge candidate selectedAccept
    (root setup.hmac) work (cold native cache)
  simp only [cold] at erased
  rw [← erased] at plainCalled
  obtain ⟨extended, called, erasedSame⟩ := mem_support_map_peel _ _ plainCalled
  have common := plainRestore.trans erasedSame
  have value : result.1.1 = extended.1 := congrArg Prod.fst common
  have state : (result.1.2, result.2) = extended.2.1 := congrArg Prod.snd common
  have restore : (result.1.1, ((result.1.2, result.2), extended.2.2)) = extended := by rw [value, state]
  refine ⟨extended.2.2, ?_, ?_⟩
  · rw [restore]
    exact called
  · exact RegistrationNativePlatformPublicAdapterArchivalIndexedRootModel.cold_atoms setup checks ambient selected pairs publicKey challenge candidate selectedAccept
      (root setup.hmac) work extended.1 native cache extended.2 called

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.cold_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot.cold_lift

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedUniformRoot
