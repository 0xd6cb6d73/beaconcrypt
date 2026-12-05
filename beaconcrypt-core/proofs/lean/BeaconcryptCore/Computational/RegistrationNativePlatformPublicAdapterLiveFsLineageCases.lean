-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesReceive
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesWindow
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesIndices
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesSourceFloor
/-! Exact directional and eager-window cases of the actual Handle client. Look-ahead retains its original native terminal callback and all reached state; optional failure retries the same directional coordinates without resetting either attempt's effects. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
variable {P I KemSK E Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- Every actual receive retains at most 51 exact eager requests and one opening. None restores the same eager coordinates; retry keeps the first reached state and executes all second-attempt charges. -/
theorem lookahead (world : CellService.World) (stop : Direction → Nat)
    (kernel : KernelH) (target : U64) (context : RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames) :
    let planned := receivePlan setup.source world (RawCtxChainReceive.normalBegin kernel target context)
    planned.1.length ≤ 51 ∧
    ((RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context).IsQueryBoundP
      (fun request => request.isLeft = true) 51 ∧
      (RawCtxChainReceive.execute (Plaintext := RawCtxWholeOwner.Decrypted) kernel target context).IsQueryBoundP
        (fun request => request.isRight = true) 1) ∧
    ((∃ entry savedContext, planned.2 = .rejected entry savedContext) ∨
      ∃ pending, planned.2 = .openRequested pending) ∧
    (∀ direction index, kernel.receive_chain = (direction, .lineage index) →
      planned.1 = eagerRequests direction index planned.1.length) ∧
    ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive kernel target context).run primitive).run before) =
      (simulateQ (receiveHandler setup codec reserve world stop) (RawCtxChainReceive.program planned.2)).run
        (chargeMany planned.1.length primitive, before)) ∧
    ∀ result : ((KernelH × core.option.Option RawCtxWholeOwner.Decrypted) × PqxdhRecordLiftWorld.Primitive) × (P × Frames),
      result ∈ support (simulateQ (CellService.impl setup.source world stop + CellService.coins)
        ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive kernel target context).run primitive).run before)) →
      result.1.1.2 = .None →
      result.1.1.1 = kernel ∧
      receivePlan setup.source world (RawCtxChainReceive.normalBegin result.1.1.1 target context) = planned ∧
      (∀ direction index, kernel.receive_chain = (direction, .lineage index) →
        chainStep result.1.1.1.receive_chain = (do
          let value ← (CellService.Spec + unifSpec).query (.inl (.step direction index))
          pure ((direction, .lineage (index + 1)), RawCtxFreshChainCut.concreteMaterial value))) ∧
      ((fun second => (second.1.1, (second.1.2, second.2))) <$>
        simulateQ (CellService.impl setup.source world stop + CellService.coins)
          ((((callsH (cellH (P := P)) (nativeBackendH setup codec reserve)).receive result.1.1.1 target context).run result.1.2).run result.2) =
        (simulateQ (receiveHandler setup codec reserve world stop) (RawCtxChainReceive.program planned.2)).run
          (chargeMany planned.1.length result.1.2, result.2)) := by
  dsimp only
  have planned := receive_plan setup.source world kernel target context
  refine ⟨planned.1, receive_bounds kernel target context, planned.2.1, planned.2.2, ?_, ?_⟩
  · exact (actual_receive_run setup codec reserve world stop kernel target context primitive before).trans
      (actual_plan_run setup codec reserve world stop (RawCtxChainReceive.normalBegin kernel target context) primitive before)
  · intro result supported failed
    have saved := actual_receive_failure setup codec reserve world stop kernel target context primitive before result supported failed
    refine ⟨saved, ?_, ?_, ?_⟩
    · rw [saved]
    · intro direction index chain
      rw [saved, chain]
      exact chain_step direction index
    · rw [saved]
      exact (actual_receive_run setup codec reserve world stop kernel target context result.1.2 result.2).trans
        (actual_plan_run setup codec reserve world stop (RawCtxChainReceive.normalBegin kernel target context) result.1.2 result.2)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.lookahead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.lookahead
