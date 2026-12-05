-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsCreateEffect
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalWriters
/-! The actual archival writer interpreter forwards the complete original probability program and returned platform state. In particular, the literal Init encoder has one1490 packet reservation, including its original failure result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {E KemSK P X : Type} {source : RegistrationNativeMldsa.Source}

private theorem bind_apply {S A B : Type} {m : Type → Type} [Monad m]
    (work : StateT S m A) (next : A → StateT S m B) (before : S) :
    (work >>= next) before = work before >>= fun result => next result.1 result.2 := rfl

/-- Every actual writer program commutes with the concrete Env coin reification while retaining its complete returned platform coordinate and all other native state fields. -/
theorem writer_core_program (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (work : OracleComp (AdapterRegistrationWriterRequestMonad.Spec E) X)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore writer) work).run before) =
      (fun result => (result.1, { before with platform := result.2 })) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins ((simulateQ writer work).run before.platform) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, map_pure]
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, bind_apply,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
      StateT.run, bind_map_left, map_bind]
    apply bind_congr
    intro result
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins, StateT.run] using
      ih result.1 { before with platform := result.2 }

/-- The complete actual Init writer has precisely its original one-reservation coin allowance and no hash/admin request, including reservation failure and its returned platform state. -/
theorem init_writer_core_effect (reserve : Usize → StateT P ProbComp (core.result.Result Unit E))
    (qPacket : Nat) (packetsBound : ∀ amount previous, ((reserve amount).run previous).IsTotalQueryBound qPacket)
    (view : registration.InitView) (kind : PqxdhRecordLiftInterface.EffectKind)
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Core n source KemSK P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.writerCore
      (RegistrationNativePlatformConcreteSource.writer reserve))
      (AdapterRegistrationWriterRequestExtraction.encodeInit
        (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
        (RegistrationNativePlatformWriter.initPacket view)).run).run before).IsQueryBoundP
      (fun effect => PqxdhRecordLiftInterface.effectKind effect = kind)
      (RegistrationNativePrimitiveCosts.coinCost qPacket kind) := by
  rw [writer_core_program, isQueryBoundP_map_iff]
  have sourceBound : ((simulateQ (RegistrationNativePlatformConcreteSource.writer reserve)
      (AdapterRegistrationWriterRequestExtraction.encodeInit
        (E := E) (m := AdapterRegistrationWriterRequestMonad.Program E)
        (RegistrationNativePlatformWriter.initPacket view)).run).run before.platform).IsTotalQueryBound qPacket := by
    rw [RegistrationNativePlatformConcreteSource.init_writer]
    simpa only [StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using packetsBound 1490#usize before.platform
  have actual := RegistrationWorldCoinCompiler.env_bound (n := n) _ qPacket sourceBound kind
  cases kind <;> simpa [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
    RegistrationNativePrimitiveCosts.coinCost, StateT.run] using actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.writer_core_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.writer_core_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.init_writer_core_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.init_writer_core_effect
