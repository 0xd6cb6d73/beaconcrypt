-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWordWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsKemLift
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordLiteral
/-! A proof interpreter fuses the original literal compiler with the fixed pinned Word source. Only certified ambient, public pool and HMAC branches have a correspondence claim; the excluded branches are eliminated by the original syntax certificate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhSecretInputKdf (RootOutput)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)
local notation "ActualSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "LiteralSpec" => RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "word" => RegistrationNativePlatformPublicAdapterLiveFsHandleRecords.sourceWord cfg index root exposed

noncomputable def literalSource : QueryImpl ActualSpec (StateT (StateB n source P KemSK) ProbComp)
  | .inl (.inl query) => word (.inl query)
  | .inl (.inr (.inl .create)) => word (.inr (.inl (.inl (.inr (.inl .create)))))
  | .inl (.inr (.inl (.reveal handle))) => word (.inr (.inl (.inl (.inr (.inl (.reveal handle))))))
  | .inl (.inr (.inl (.decapsulate _ _))) => pure none
  | .inl (.inr (.inr _)) => pure (List.Vector.replicate 1088 0, List.Vector.replicate 32 0)
  | .inr (.inl _) => pure .None
  | .inr (.inr query) => word (.inr (.inr query))

private theorem literal_query_source (query : (LiteralSpec).Domain) :
    simulateQ word (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery query) =
      literalSource cfg index root exposed query.val :=
  match query with
  | ⟨.inl (.inl _), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, literalSource, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl .create)), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, literalSource, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl (.reveal _))), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, literalSource, simulateQ_spec_query]
  | ⟨.inl (.inr (.inl (.decapsulate _ _))), valid⟩ => False.elim valid
  | ⟨.inl (.inr (.inr _)), valid⟩ => False.elim valid
  | ⟨.inr (.inl _), valid⟩ => False.elim valid
  | ⟨.inr (.inr _), _⟩ => by
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery, literalSource, simulateQ_spec_query]

theorem literal_program_source {Value : Type} (work : OracleComp ActualSpec Value)
    (safe : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalWordLiteral.Literal) :
    simulateQ word (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile work safe) =
      simulateQ (literalSource cfg index root exposed) work := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile
  rw [← QueryImpl.simulateQ_compose]
  have same : (word ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.wordQuery) =
      (literalSource cfg index root exposed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery) :=
    funext fun query => by
      simpa only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.sourceQuery,
        simulateQ_spec_query] using literal_query_source cfg index root exposed query
  rw [same, QueryImpl.simulateQ_compose, RegistrationNativePlatformPublicAdapterArchivalWordLiteral.restrict_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literalSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literalSource
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.literal_program_source
