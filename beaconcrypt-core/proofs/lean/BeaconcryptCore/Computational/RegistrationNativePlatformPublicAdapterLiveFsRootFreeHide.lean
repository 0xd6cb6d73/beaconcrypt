-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! The external callback client receives only ordinary replies. This adapter does not expose or use the internal observation; a later capture-aware ledger lowering must retain it privately. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide
open RegistrationNativePlatformPublicAdapterLiveFsRootFree
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev PlainSpec := RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source) + RevealSpec KemSK

def hide : QueryImpl (PlainSpec (n := n) (source := source) (KemSK := KemSK))
    (OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)))
  | .inl (.inl query) => Prod.fst <$> (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inl query))
  | .inl (.inr query) => (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inr query))
  | .inr handle => (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inr handle)

noncomputable def plainRoot (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (PlainSpec (n := n) (source := source) (KemSK := KemSK)) (OracleComp (RootSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root setup checks query
  | .inr handle => simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.Spec n source E KemSK).query (.inr (.inl (.reveal handle))))

/-- Each external request sees exactly the old reply; fixed-root observations are private. -/
theorem query_root (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (PlainSpec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    simulateQ (liveRoot (E := E) setup checks) (hide query) = plainRoot (E := E) setup checks query := by
  rcases query with ((⟨ordinal, low⟩ | other) | handle)
  · simp only [hide, simulateQ_map, simulateQ_spec_query, plainRoot,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.root, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.actual]
    exact root_low_forget setup checks (ordinal, low)
  · simp only [hide, simulateQ_spec_query, root_nonlow, plainRoot]
  · rfl

/-- Every adaptive external plain client has the same exact root-service program. -/
theorem program_root (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp (PlainSpec (n := n) (source := source) (KemSK := KemSK)) Value) :
    simulateQ (liveRoot (E := E) setup checks) (simulateQ hide work) = simulateQ (plainRoot (E := E) setup checks) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, query_root, ih]

noncomputable def plainWord (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks) :
    QueryImpl (PlainSpec (n := n) (source := source) (KemSK := KemSK)) (OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word setup checks query
  | .inr handle => (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))

/-- Word-mode external requests receive only their original replies. -/
theorem query_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (PlainSpec (n := n) (source := source) (KemSK := KemSK)).Domain) :
    simulateQ (liveWord (E := E) setup checks) (hide query) = plainWord (E := E) setup checks query := by
  rcases query with ((⟨ordinal, low⟩ | other) | handle)
  · simp only [hide, simulateQ_map, simulateQ_spec_query, plainWord,
      RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, RegistrationNativePlatformPublicAdapterArchivalWordClient.word]
    exact word_low_forget setup checks (ordinal, low)
  · simp only [hide, simulateQ_spec_query, word_nonlow, plainWord]
  · rfl

/-- Every adaptive external plain client has the same exact word-service program. -/
theorem program_word (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (work : OracleComp (PlainSpec (n := n) (source := source) (KemSK := KemSK)) Value) :
    simulateQ (liveWord (E := E) setup checks) (simulateQ hide work) = simulateQ (plainWord (E := E) setup checks) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, query_word, ih]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.hide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.hide

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.plainRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.plainRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.query_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.query_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.program_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.program_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.plainWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.plainWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.query_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.query_word

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.program_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeHide.program_word
