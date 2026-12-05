-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand
import BeaconcryptCore.Computational.PqxdhCorrelatedExpandQueryBounds
/-! Complete selected/ordinary source modes and original-root traces factor through root-valued replies. The compiler preserves the entire candidate-free continuation and counts every source root attempt before ordinary Expand switching. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (Spec)
open RegistrationNativePlatformPublicAdapterArchivalWordTraceFamily (instrument update)
open PqxdhCorrelatedExpand (RootSpec)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)

noncomputable def family := instrument (RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation setup.hmac
  (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed))

/-- The root-valued service compiles exactly to the existing shared full-output Extract family, including the same private original-root trace and native/provider state. -/
theorem query_compile (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      ((family setup ambient selected pairs publicKey challenge exposed query).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup ambient selected pairs publicKey challenge exposed query).run before := by
  change simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
    ((fun result => (result.1, update query before result.1 result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordExpand.implementation setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed) query).run before) =
    (fun result => (result.1, update query before result.1 result.2)) <$>
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation setup.hmac
        (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.ordinary setup ambient selected pairs publicKey challenge exposed) query).run before
  rw [simulateQ_map, RegistrationNativePlatformPublicAdapterArchivalWordExpand.query_compile]

/-- All adaptive source continuations and full private root histories commute with the root-valued factorization. -/
theorem program_compile (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    simulateQ (PqxdhCorrelatedExpand.compile setup.hmac)
      ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup ambient selected pairs publicKey challenge exposed) work).run before :=
  simulateQ_StateT_compose (family setup ambient selected pairs publicKey challenge exposed) (PqxdhCorrelatedExpand.compile setup.hmac)
    (RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.family setup ambient selected pairs publicKey challenge exposed)
    (query_compile setup ambient selected pairs publicKey challenge exposed) work before


private theorem root_bound (hmac : PqxdhSecretInputKdf.HmacSha512) (request : agreement.RootKdfRequest)
    (word : RegistrationNativeSecretWord.Word) :
    (RegistrationNativePlatformPublicAdapterArchivalWordExpand.root hmac request word).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot 1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordExpand.root
  split
  · cases word <;> simp [PqxdhCorrelatedExpandHybrid.IsRoot, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
  · trivial

/-- Each instrumented source request spends its exact zero/one honest-root allowance, including literal and rejected requests. -/
theorem query_roots (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((family setup ambient selected pairs publicKey challenge exposed query).run before).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot
      (if RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery query then 1 else 0) := by
  apply (isQueryBoundP_map_iff _ _ _).2
  rcases query with ambientQuery | ((primitive | request) | publicQuery)
  · exact PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _
  · exact PqxdhCorrelatedExpandQueryBounds.rootCoins_roots _
  · apply (isQueryBoundP_map_iff _ _ _).2
    exact root_bound setup.hmac request.1 request.2
  · trivial

/-- Every complete adaptive mode-specific source program keeps its actual honest-root cap under the ordinary Expand compiler. -/
theorem program_roots (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (n := n) (source := source) (E := E) (KemSK := KemSK)) cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((simulateQ (family setup ambient selected pairs publicKey challenge exposed) work).run before).IsQueryBoundP PqxdhCorrelatedExpandHybrid.IsRoot cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_roots setup ambient selected pairs publicKey challenge exposed query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_roots setup ambient selected pairs publicKey challenge exposed query state) before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.query_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.query_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.query_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.query_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_roots

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordModeExpand
