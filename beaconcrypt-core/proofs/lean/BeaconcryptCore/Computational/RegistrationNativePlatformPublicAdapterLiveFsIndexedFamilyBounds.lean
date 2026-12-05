-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds
/-! The observed live word template forwards actual root queries once and inherits the source Accept-or-Finish allowance. Get, post and pool reveal add none. Correlated-family and ordinary-Expand bounds are transported through arbitrary template programs; the final public A+F client transport is a later obligation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive (WordState)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec exposed liveWord)
open RegistrationNativePlatformPublicAdapterLiveFsIndexedWord (family expandService)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

def Active : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl (_, query)) => RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement query
  | _ => False

instance instDecidableActive : DecidablePred (Active (n := n) (source := source) (KemSK := KemSK))
  | .inl (.inl (_, query)) => inferInstanceAs (Decidable
      (RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement query))
  | .inl (.inr _) | .inr _ => inferInstanceAs (Decidable False)

/-- Recording the optional root replies preserves the original zero/one source-root bill on every live route. -/
theorem word_roots (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    (liveWord (E := E) setup checks query).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK))
      (if Active (n := n) (source := source) (KemSK := KemSK) query then 1 else 0) := by
  rcases query with ((⟨ordinal, low⟩ | nonlow) | handle)
  · exact RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_bound _ _ _ []
      (RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.low_roots setup checks low)
  · simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_nonlow, Active,
      RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.Active, ite_false] using
      RegistrationNativePlatformPublicAdapterArchivalIndexedAgreementBounds.word_roots (E := E) setup checks (.inr nonlow)
  · simp [liveWord, Active, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery,
      isQueryBoundP_query_iff]

/-- Private observation preserves every root or routed-query predicate bill of the original low callback. -/
theorem observed_low_bills (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (checks : PqxdhServerAuthExperiment.Checks) (ordinal : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (predicate : (RegistrationNativePlatformPublicAdapterLiveFsRootFree.WordSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain → Prop) [DecidablePred predicate] (cap : Nat) :
    (liveWord setup checks (.inl (.inl (ordinal, query)))).IsQueryBoundP predicate cap ↔
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query).IsQueryBoundP predicate cap := by
  simpa only [RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_low_forget
    (n := n) (source := source) (E := E) setup checks (ordinal, query)] using
    (isQueryBoundP_map_iff (p := predicate) (liveWord setup checks (.inl (.inl (ordinal, query)))) Prod.fst cap).symm

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E))
  (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (selectedAccept : Nat)

/-- The complete observed callback spends at most its original zero/one correlated-family allowance. -/
theorem query_family (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((family setup checks ambient selected pairs publicKey challenge selectedAccept query).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily
      (if Active (n := n) (source := source) (KemSK := KemSK) query then 1 else 0) := by
  exact RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_family
    setup ambient selected pairs publicKey challenge (exposed selectedAccept query) _ _ before
    (word_roots setup checks query)

/-- Ordinary Expand forwards the same original zero/one root-query allowance through every live route. -/
theorem query_roots (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((expandService setup checks ambient selected pairs publicKey challenge selectedAccept query).run before).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot
      (if Active (n := n) (source := source) (KemSK := KemSK) query then 1 else 0) := by
  exact RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_roots
    setup ambient selected pairs publicKey challenge (exposed selectedAccept query) _ _
    (word_roots setup checks query) before

/-- An arbitrary adaptive live template retains its source-derived correlated-family cap in every incoming Word state. -/
theorem program_family (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK)) cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((simulateQ (family setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before).IsQueryBoundP
      PqxdhCorrelatedExtractQueryBounds.IsFamily cap := by
  apply bounded.simulateQ_run_of_step
  all_goals intro query counted state
  all_goals simpa only [counted, ite_true, ite_false] using
    query_family setup checks ambient selected pairs publicKey challenge selectedAccept query state

/-- An arbitrary adaptive live template retains its source-derived root cap under ordinary Expand. -/
theorem program_roots (work : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)) Value) (cap : Nat)
    (bounded : work.IsQueryBoundP (Active (n := n) (source := source) (KemSK := KemSK)) cap)
    (before : WordState (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    ((simulateQ (expandService setup checks ambient selected pairs publicKey challenge selectedAccept) work).run before).IsQueryBoundP
      PqxdhCorrelatedExpandHybrid.IsRoot cap := by
  apply bounded.simulateQ_run_of_step
  all_goals intro query counted state
  all_goals simpa only [counted, ite_true, ite_false] using
    query_roots setup checks ambient selected pairs publicKey challenge selectedAccept query state

/-- Actual getter and post routes introduce no root query. -/
theorem nonlow_no_roots
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain) :
    (liveWord (n := n) (source := source) (E := E) setup checks (.inl (.inr query))).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) 0 := by
  simpa only [Active, ite_false] using word_roots (n := n) (source := source) (E := E) setup checks (.inl (.inr query))

/-- The literal existing pool reveal, with its optional key reply, introduces no root query. -/
theorem reveal_no_roots (handle : Nat) :
    (liveWord (n := n) (source := source) (E := E) setup checks (.inr handle)).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.RootQuery (KemSK := KemSK)) 0 := by
  simpa only [Active, ite_false] using word_roots (n := n) (source := source) (E := E) setup checks (.inr handle)

-- Kernel classifier controls cover every low route, getter/post route and reveal handle.
example (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    Active (n := n) (source := source) (KemSK := KemSK) (.inl (.inl (ordinal, query))) ↔
      RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.LowAgreement query := Iff.rfl
example (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Get (n := n) (source := source) +
    RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Post).Domain) :
    ¬ Active (n := n) (source := source) (KemSK := KemSK) (.inl (.inr query)) := fun impossible => impossible
example (handle : Nat) :
    ¬ Active (n := n) (source := source) (KemSK := KemSK) (.inr handle) := fun impossible => impossible

#guard_full_output_values word_roots includes [
  RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_bound,
  RegistrationNativePlatformPublicAdapterArchivalAgreementBudgets.low_roots]
#guard_full_output_values observed_low_bills includes [isQueryBoundP_map_iff,
  RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.word_low_forget]
#guard_full_output_values query_family includes [word_roots,
  RegistrationNativePlatformPublicAdapterArchivalWordModeFamily.program_family]
#guard_full_output_values query_roots includes [word_roots,
  RegistrationNativePlatformPublicAdapterArchivalWordModeExpand.program_roots]
#guard_full_output_values program_family includes [query_family]
#guard_full_output_values program_roots includes [query_roots]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.word_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.word_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.observed_low_bills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.observed_low_bills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.query_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.query_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.query_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.query_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.program_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.program_family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.program_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.program_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.nonlow_no_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.nonlow_no_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.reveal_no_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.reveal_no_roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.instDecidableActive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.instDecidableActive
