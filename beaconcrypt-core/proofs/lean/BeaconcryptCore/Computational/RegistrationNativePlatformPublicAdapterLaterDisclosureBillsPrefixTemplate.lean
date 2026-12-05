-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixCount
/-! The actual ordinal-indexed template retains two pure boundary reads per low callback and its final native read. Its syntactic fee combines the source-derived low callback envelope with the original adaptive post uniform budget. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicExternalCaps (Caps)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- Actual low callbacks pay their derived native envelope, boundary reads cost zero, and post calls retain their original real-HMAC uniform fee. -/
def PrefixTemplateCost (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat) :
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)).Domain → Nat
  | .inl _ => PrefixCallbackFee qSign caps qKeygen qEncap
  | .inr (.inl _) => 0
  | .inr (.inr query) => RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformCost false query
private theorem post_word_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : RegistrationNativePlatformPublicAdapterArchivalPost.Spec.Domain) :
    Weighted (PrefixWordCost qSign caps qKeygen qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalWordClient.word (n := n) (source := source) (E := E)
        setup checks (.inr (.inr query)))
      (RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformCost false query) := by
  rcases query with coin | command
  · change Weighted _ (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
      (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.world (.inl coin)))))) 1
    simp [PrefixWordCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates,
      Weighted, isQueryBound_query_iff]
  · cases command with
    | hmac key message =>
      change Weighted _ (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr (key, message))))) 0
      simp [PrefixWordCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates,
        Weighted, isQueryBound_query_iff]
    | hash bytes =>
      change Weighted _ (liftM ((RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
        (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inl (.inl (.world (.inr (.hash bytes))))))) 64
      simp [PrefixWordCost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates,
        Weighted, isQueryBound_query_iff]
/-- Every actual indexed source query compiles to its derived native Word fee independently of private ordinal or source state. -/
theorem prefix_indexed_query_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (query : (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.Spec (n := n) (source := source)).Domain) :
    Weighted (PrefixWordCost qSign caps qKeygen qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word (E := E) setup checks query)
      (PrefixTemplateCost qSign caps qKeygen qEncap query) := by
  rcases query with ⟨ordinal, low⟩ | (getQuery | postQuery)
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, PrefixTemplateCost] using
      prefix_low_fee (n := n) (E := E) qSign caps qKeygen qEncap setup checks low
  · simp [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word,
      RegistrationNativePlatformPublicAdapterArchivalWordAmbient.wordAmbient,
      PrefixWordCost, PrefixTemplateCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCost.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAmbient.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeOther.cost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceWordCreates.Creates,
      Weighted, isQueryBound_query_iff]
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalIndexedFamily.word, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.forget, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterArchivalWordClient.word, PrefixTemplateCost] using
      post_word_fee (n := n) (E := E) qSign caps qKeygen qEncap setup checks postQuery
private theorem annotated_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (past : Archive) :
    Weighted (PrefixTemplateCost qSign caps qKeygen qEncap)
      ((RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated (n := n) (source := source) created query).run past)
      (PrefixCallbackFee qSign caps qKeygen qEncap) := by
  simp [RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.annotated, StateT.run,
    PrefixTemplateCost, Weighted, isQueryBound_query_bind_iff]
/-- The actual template pays one derived native callback envelope per source low query plus its original adaptive post uniform budget; all metadata reads are free. -/
theorem prefix_template_fee (qSign : Nat) (caps : Caps) (qKeygen qEncap : Nat)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (initial : RegistrationNativeKemServerState.State n source) (past : Archive)
    (first : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (after : RustM Value → Reveal → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (cap : Nat) (firstBound : first.IsTotalQueryBound cap) (postCaps : Fin 3 → Nat)
    (postBound : ∀ result reveal, RegistrationNativePlatformPublicAdapterArchivalPostBounds.Respects postCaps (after result reveal)) :
    Weighted (PrefixTemplateCost qSign caps qKeygen qEncap)
      (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program created initial past first after)
      (PrefixCallbackFee qSign caps qKeygen qEncap * cap +
        RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformBill false postCaps) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _
    (PrefixCallbackFee qSign caps qKeygen qEncap * cap)
    (RegistrationNativePlatformPublicAdapterArchivalPostBounds.uniformBill false postCaps)
  · apply PqxdhRecordLiftCtxProgramBounds.weighted_run _ _ _ _ _ past
    · simpa only [ite_true] using PqxdhRecordLiftCtxProgramBounds.weighted_indicator (fun _ => True)
        (PrefixCallbackFee qSign caps qKeygen qEncap) first cap ((isQueryBoundP_true_iff _ _).mpr firstBound)
    · exact annotated_fee qSign caps qKeygen qEncap created
  · intro result
    simp only [Weighted, isQueryBound_query_bind_iff, PrefixTemplateCost, Nat.zero_le, Nat.sub_zero, true_and]
    intro terminal
    change Weighted (PrefixTemplateCost qSign caps qKeygen qEncap)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post _) _
    apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate _ _ _ _ _
      (RegistrationNativePlatformPublicAdapterArchivalPostBounds.weighted_uniform false postCaps _ (postBound _ _))
    intro query
    simp [RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.post, PrefixTemplateCost,
      Weighted, isQueryBound_query_iff]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixTemplateCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixTemplateCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_indexed_query_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_indexed_query_fee
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_template_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_template_fee
