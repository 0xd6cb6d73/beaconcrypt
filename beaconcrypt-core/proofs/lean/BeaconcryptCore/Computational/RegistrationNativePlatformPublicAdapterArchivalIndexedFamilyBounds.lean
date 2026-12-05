-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamily
/-! Root-family requests and challenger bytes are charged along the actual indexed capture/reveal/post client. The first-phase low-source cap is transported internally; the local operational coin bill remains an explicit independent resource certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterArchivalIndexedFamily (Spec word family client exposed)
open RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate (Low Post annotated post program)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Counted : (Spec (n := n) (source := source)).Domain → Prop
  | .inl _ => True
  | .inr _ => False
instance : DecidablePred (Counted (n := n) (source := source))
  | .inl _ => inferInstanceAs (Decidable True)
  | .inr _ => inferInstanceAs (Decidable False)

/-- Every actual indexed low callback asks at most one honest root; native boundary reads and all adaptive post services ask none. -/
theorem word_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source)).Domain) :
    (word (E := E) setup checks query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK))
        (if Counted (n := n) (source := source) query then 1 else 0) := by
  rcases query with ⟨ordinal, lowQuery⟩ | (getQuery | postQuery)
  · simpa only [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalWordClient.word, Counted, ite_true] using
      RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.low_program_bound (n := n) (source := source) (E := E)
        setup checks (Low.query lowQuery) 1 (by simp [IsTotalQueryBound, isQueryBound_query_iff])
  · simp [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery, Counted, isQueryBoundP_query_iff]
  · simp only [word, QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      simulateQ_spec_query, Counted, ite_false]
    exact RegistrationNativePlatformPublicAdapterArchivalWordRootBounds.literal_zero _ _

private theorem annotated_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (query : Low.Domain) (past : Archive) :
    ((annotated (n := n) (source := source) created query).run past).IsQueryBoundP (Counted (n := n) (source := source)) 1 := by
  simp [annotated, StateT.run, Counted, isQueryBoundP_query_bind_iff]

private theorem annotated_program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (first : OracleComp Low Value)
    (cap : Nat) (bounded : first.IsTotalQueryBound cap) (past : Archive) :
    ((simulateQ (annotated (n := n) (source := source) created) first).run past).IsQueryBoundP (Counted (n := n) (source := source)) cap := by
  have counted := (isQueryBoundP_true_iff first cap).2 bounded
  exact counted.simulateQ_run_of_step (fun query _ state => annotated_counted created query state)
    (fun _ impossible _ => False.elim (impossible trivial)) past

private theorem post_counted (work : OracleComp Post Value) :
    (simulateQ (post (n := n) (source := source)) work).IsQueryBoundP (Counted (n := n) (source := source)) 0 := by
  apply (isQueryBoundP_false work 0).simulateQ_of_step (fun _ impossible => impossible.elim)
  intro query _
  simp [post, Counted, isQueryBoundP_query_iff]

/-- Complete indexed archival capture and adaptive post work add no low-source call beyond the actual first-phase allowance. -/
theorem program_counted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) (cap : Nat) (bounded : first.IsTotalQueryBound cap) :
    (program created initial past first after).IsQueryBoundP (Counted (n := n) (source := source)) cap := by
  unfold program
  rw [← Nat.add_zero cap]
  apply isQueryBoundP_bind (annotated_program_counted created first cap bounded past)
  intro result _
  rw [← Nat.zero_add 0]
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · simp [Counted, isQueryBoundP_query_iff]
  · intro terminal _
    exact post_counted _



section Family
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (selectedAccept : Nat)

/-- The actual family service charges exactly the internally derived zero/one root allowance for each indexed operation. -/
theorem query_family (query : (Spec (n := n) (source := source)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((family setup checks ambient selected pairs publicKey challenge selectedAccept query).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily (if Counted (n := n) (source := source) query then 1 else 0) :=
  RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_family setup ambient selected pairs publicKey challenge
    (exposed selectedAccept query) _ _ before (word_roots (n := n) (source := source) (E := E) setup checks query)

/-- Arbitrary adaptive indexed template execution keeps its original low-source allowance in the correlated Extract family. -/
theorem program_family (work : OracleComp (Spec (n := n) (source := source)) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (Counted (n := n) (source := source)) cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap :=
  bounded.simulateQ_run_of_step
    (fun query counted state => by simpa only [counted, ite_true] using query_family setup checks ambient selected pairs publicKey challenge selectedAccept query state)
    (fun query uncounted state => by simpa only [uncounted, ite_false] using query_family setup checks ambient selected pairs publicKey challenge selectedAccept query state) before

/-- The exact complete actual indexed client derives its family cap internally from the admitted first-phase call bound, retaining the actual sampler and all adaptive post work. -/
theorem client_family (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) (cap : Nat) (bounded : first.IsTotalQueryBound cap) :
    (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap := by
  unfold client
  rw [← Nat.zero_add cap]
  apply isQueryBoundP_bind (PqxdhCorrelatedExtractQueryBounds.coins_family initial)
  intro before _
  apply (isQueryBoundP_map_iff _ _ _).2
  exact program_family setup checks ambient selected pairs publicKey challenge selectedAccept _ cap
    (program_counted created before.1.1 past first after cap bounded) before

/-- The whole indexed reduction bills hidden candidate32, actual128-byte family operands, 64-byte outputs and random64-per-root replies. Operational coins are accounted separately by the explicit local resource certificate. -/
theorem experiment_bills (initial : ProbComp (WordState (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (past : Archive) (first : OracleComp Low Value)
    (after : RustM Value → Reveal → OracleComp Post Bool) (qCoins cap : Nat)
    (coins : (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsCoin qCoins) (bounded : first.IsTotalQueryBound cap) :
    (PqxdhCorrelatedExtractFamily.realGame setup.hmac
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after)).IsTotalQueryBound (32 + qCoins) ∧
    (PqxdhCorrelatedExtractFamily.randomGame
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after)).IsTotalQueryBound (qCoins + 64 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 128 else 0)
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after) (128 * cap) ∧
    PqxdhRecordLiftCtxProgramBounds.Weighted
      (fun query => if PqxdhCorrelatedExtractQueryBounds.IsFamily query then 64 else 0)
      (client setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after) (64 * cap) := by
  have calls := client_family setup checks ambient selected pairs publicKey challenge selectedAccept initial created past first after cap bounded
  exact ⟨PqxdhCorrelatedExtractQueryBounds.realGame_uniform_bound setup.hmac _ qCoins coins,
    PqxdhCorrelatedExtractQueryBounds.randomGame_uniform_bound _ qCoins cap coins calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 128 _ cap calls,
    PqxdhRecordLiftCtxProgramBounds.weighted_indicator _ 64 _ cap calls⟩

end Family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.word_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.word_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.program_counted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.program_counted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.query_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.query_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.program_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.program_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.client_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.client_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.experiment_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds.experiment_bills

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedFamilyBounds
