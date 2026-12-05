-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWriter
/-! The original Bundle World-and-writer capability certificate supplies an exact adaptive body comparison. Every local owner/environment result and reached private Word coordinate is retained. -/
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

noncomputable def bundleEmbed : QueryImpl (RegistrationNativePlatformGenericBundle.Spec E n KemSK)
    (OracleComp (RegistrationNativePlatformPublicAdapterArchivalWordLiteral.ActualSpec
      (n := n) (source := source) (E := E) (KemSK := KemSK))) :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.embed ∘ₛ
    RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler

variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : RootOutput) (exposed : Bool)
local notation "handlerH" => bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created
  cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer

theorem bundle_query_source (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (allowed : RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed (E := E) (KemSK := KemSK) query)
    (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root) ((handlerH query).run before) =
      (simulateQ (literalSource cfg index root exposed) (bundleEmbed query)).run
        (projW cfg.setup.source root before) := by
  rcases query with (world | other) | writer
  · simpa only [bundleHandlerH, bundleEmbed, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.actualOld,
      QueryImpl.simulateQ_compose] using
      trusted_query_source cfg index root exposed (.inl world) trivial before
  · exact False.elim allowed
  · simpa only [bundleHandlerH, bundleEmbed, QueryImpl.compose,
      RegistrationNativePlatformPublicAdapterArchivalKemBundle.handler,
      RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed,
      simulateQ_spec_query, literalSource] using writer_source cfg index root exposed writer before

theorem bundle_program_source {Value : Type}
    (work : OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK) Value)
    (safe : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordLiteralBundle.Allowed
      (E := E) (KemSK := KemSK))) (before : StateH n source P KemSK) :
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ handlerH work).run before) =
      (simulateQ (literalSource cfg index root exposed) (simulateQ bundleEmbed work)).run
        (projW cfg.setup.source root before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      rfl
  | query_bind query next ih =>
      obtain ⟨head, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, map_bind]
      rw [← bundle_query_source cfg index root exposed query head before, bind_map_left]
      exact bind_congr fun result => ih result.1 (tail result.1) result.2

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundleEmbed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundleEmbed
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_query_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.bundle_program_source
