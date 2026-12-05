-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCasesPlan
/-! The actual fixed-World receive executes its exact eager prefix before the unchanged native rejection/opening suffix. Every KDF charge and complete primitive/platform/frame state is retained. -/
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

/-- The literal actual receive callbacks retain complete Primitive and P/frame state under any fixed World/stop. -/
noncomputable def receiveHandler (world : CellService.World) (stop : Direction → Nat) :
    QueryImpl (RawCtxChainReceive.ReceiveSpec ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext RawCtxWholeOwner.Decrypted)
      (StateT (PqxdhRecordLiftWorld.Primitive × (P × Frames)) ProbComp) :=
  (CellService.impl setup.source world stop + CellService.coins).mapStateTBase
    (receiveLabelsH (cellH (P := P)) (nativeBackendH setup codec reserve)).flattenStateT

/-- Every actual derivation returns the same eager reply, charges the reached primitive once, and retains reached platform/frame state. -/
theorem actual_kdf_run (world : CellService.World) (stop : Direction → Nat) (chain : ChainH)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames) :
    ((receiveHandler setup codec reserve world stop) (.inl chain)).run (primitive, before) =
      pure (fixedStep setup.source world chain,
        (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive, before)) := by
  rcases chain with ⟨direction, handle⟩
  cases handle <;> rfl

/-- Every actual eager derivation contributes its original primitive charge, starting at the current reached state. -/
def chargeMany (count : Nat) (before : PqxdhRecordLiftWorld.Primitive) : PqxdhRecordLiftWorld.Primitive :=
  match count with
  | 0 => before
  | count + 1 => chargeMany count
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive before)

/-- Exact actual receive factorization executes the original terminal callback once from the complete KDF poststate. No callback law is a premise. -/
theorem actual_plan_run (world : CellService.World) (stop : Direction → Nat)
    (effect : RawCtxChainReceive.Effect ChainH ChainH RatchetMaterial RawCtxWholeOwner.OpenContext)
    (primitive : PqxdhRecordLiftWorld.Primitive) (before : P × Frames) :
    (simulateQ (receiveHandler setup codec reserve world stop) (RawCtxChainReceive.program effect)).run (primitive, before) =
    (simulateQ (receiveHandler setup codec reserve world stop)
      (RawCtxChainReceive.program (receivePlan setup.source world effect).2)).run
        (chargeMany (receivePlan setup.source world effect).1.length primitive, before) := by
  generalize hdepth : RawCtxChainReceive.effectRank effect = depth
  induction depth using Nat.strong_induction_on generalizing effect primitive with
  | h depth ih =>
    cases effect with
    | rejected entry context => rw [receivePlan]; rfl
    | openRequested pending => rw [receivePlan]; rfl
    | kdfRequested pending =>
      rw [RawCtxChainReceive.program, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        actual_kdf_run, pure_bind]
      have tail := ih _ (hdepth ▸ RawCtxChainReceive.normalResume_rank pending
        (fixedStep setup.source world pending.request)) _
          (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellWorld.chargePrimitive primitive) rfl
      rw [tail, receivePlan]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receiveHandler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.receiveHandler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_kdf_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_kdf_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.chargeMany' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.chargeMany

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_plan_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLineageCases.actual_plan_run
