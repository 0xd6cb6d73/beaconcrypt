-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds
import BeaconcryptCore.Computational.PqxdhCorrelatedExpandHybrid
/-! A candidate-free root-valued compiler factors the actual mixed literal/opaque source requests through the existing ordinary HMAC Expand hybrids. Literal source requests keep fixed actual HMAC; opaque family roots retain their exact source coordinates and full continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand
open RegistrationNativeSecretWord (Word)
open PqxdhSecretInputKdf
open PqxdhCorrelatedExpand (RootSpec rootCoins)
variable {n : Nat} {KemSK E S Value : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def root (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    OracleComp RootSpec (core.option.Option (Array Std.U8 32#usize)) :=
  if RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request then match word with
    | .literal value => pure (.Some (PqxdhRootTableInitialization.rootArray (expandRoot hmac
        (extract hmac ((absBytes request.input).take 160 ++ value.toList)))))
    | .atom => (fun derived => .Some (PqxdhRootTableInitialization.rootArray derived)) <$>
        RootSpec.query (.inr (RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.message request))
  else pure .None

/-- Compiling the root-valued request gives exactly the existing full64-byte Extract-family construction, retaining literal source HMAC and opaque source coordinates. -/
theorem compile_root (hmac : HmacSha512) (request : agreement.RootKdfRequest) (word : Word) :
    simulateQ (PqxdhCorrelatedExpand.compile hmac) (root hmac request word) =
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root hmac request word := by
  by_cases admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted request
  · cases word <;> simp [root, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root,
      RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.prk, admitted,
      PqxdhCorrelatedExpand.compile, map_eq_bind_pure_comp, bind_assoc]
  · simp [root, RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.root, admitted]


open RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient (LocalSpec)
abbrev WordSpec := RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

noncomputable def implementation (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp)) :
    QueryImpl (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S (OracleComp RootSpec))
  | .inl query => fun before => rootCoins ((ordinary (.inl query)).run before)
  | .inr (.inl (.inl query)) => fun before => rootCoins ((ordinary (.inr query)).run before)
  | .inr (.inl (.inr selected)) => fun before => (fun reply => (reply, before)) <$> root hmac selected.1 selected.2
  | .inr (.inr selected) => pure (hmac.eval selected.1 selected.2)

/-- Every actual source operation factors through a root-valued oracle with identical replies and full operational state; local source coins remain the same explicit sampler. -/
theorem query_compile (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (query : (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain) (before : S) :
    simulateQ (PqxdhCorrelatedExpand.compile hmac) ((implementation hmac ordinary query).run before) =
      (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation hmac ordinary query).run before := by
  rcases query with ambient | ((primitive | selected) | publicQuery)
  · exact PqxdhCorrelatedExpand.compile_coins hmac _
  · exact PqxdhCorrelatedExpand.compile_coins hmac _
  · simp only [implementation, RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation,
      StateT.run, simulateQ_map]
    rw [compile_root]
  · rfl

/-- Complete adaptive candidate-free source programs retain their exact continuation and operational state under the root-valued factorization. -/
theorem program_compile (hmac : HmacSha512)
    (ordinary : QueryImpl (LocalSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) (StateT S ProbComp))
    (work : OracleComp (WordSpec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) (before : S) :
    simulateQ (PqxdhCorrelatedExpand.compile hmac) ((simulateQ (implementation hmac ordinary) work).run before) =
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation hmac ordinary) work).run before :=
  simulateQ_StateT_compose (implementation hmac ordinary) (PqxdhCorrelatedExpand.compile hmac)
    (RegistrationNativePlatformPublicAdapterArchivalWordFamilyClient.implementation hmac ordinary)
    (query_compile hmac ordinary) work before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.compile_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.compile_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.query_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.query_compile

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.program_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand.program_compile

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordExpand
