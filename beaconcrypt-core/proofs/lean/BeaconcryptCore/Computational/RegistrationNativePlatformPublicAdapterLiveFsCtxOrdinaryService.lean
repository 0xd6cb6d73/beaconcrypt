-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryProtect
/-! One private CTX service interprets the executable ordinary World AST. Its cache is authoritative, known and selected requests share that cache, and the actual frame allocator remains in the same external platform state. The executable controller receives only opaque material slots and original optional results. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls (Spec ControllerState)
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (Kernel)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldPublic (State)
variable {P E : Type}

/-- Platform allocation and CTX sampling share their original probability space. -/
def coinLift : QueryImpl unifSpec (StateT P ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT P ProbComp)

/-- Original coins are forwarded without changing either their sampler or external state. -/
theorem coin_program {Value : Type} (work : ProbComp Value) :
    simulateQ (coinLift (P := P)) work = (StateT.lift work : StateT P ProbComp Value) := by
  rw [coinLift, simulateQ_liftTarget, simulateQ_ofLift_eq_self]
  rfl

noncomputable def ctx (real : Bool) (crypto : Pqxdh.Crypto) (key : RootOutput) :
    QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (StateT AdaptiveCtxDynamicKnownKeys.SourceState (StateT P ProbComp)) :=
  (coinLift (P := P)).mapStateTBase (AdaptiveCtxDynamicKnownKeys.sourceImpl real
    RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key)

/-- Every adaptive CTX program retains its complete source history and shared cache; the external allocator is untouched. -/
theorem ctx_program (real : Bool) (crypto : Pqxdh.Crypto) (key : RootOutput) {Value : Type}
    (work : OracleComp AdaptiveCtxDynamicKnownKeys.Spec Value) (before : AdaptiveCtxDynamicKnownKeys.SourceState) :
    (simulateQ (ctx (P := P) real crypto key) work).run before =
      (StateT.lift ((simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real
        RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder crypto key) work).run before) : StateT P ProbComp _) := by
  rw [ctx, ← QueryImpl.simulateQ_mapStateTBase_run, coin_program]

/-- Only this private interpreter uses the source, eager cells or selected key. All reached frame writes use the real allocator. -/
noncomputable def service (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target : Nat) (real : Bool)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) :
    QueryImpl Spec (StateT AdaptiveCtxDynamicKnownKeys.SourceState (StateT P ProbComp)) := fun request before =>
  match request with
  | .inl (.inl (.inl query)) => StateT.lift ((fun reply => (reply, before)) <$>
      RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation source start cells stop target query)
  | .inl (.inl (.inr query)) => (ctx real source.crypto
      (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt source start cells target) query).run before
  | .inl (.inr frame) => do
      let reply ← RegistrationNativePlatformOrdinaryWriter.write reserve frame
      pure (reply, before)
  | .inr () => pure ((), before)

/-- The complete original routing AST evolves its opaque World and controller under this one shared private service. -/
noncomputable def compiled (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target slot : Nat) (real : Bool)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O)
      (StateT (State Kernel × ControllerState) (StateT AdaptiveCtxDynamicKnownKeys.SourceState (StateT P ProbComp))) :=
  (service source start cells stop target real reserve).mapStateTBase
    ((RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.handler source.crypto slot route decode).flattenStateT)

/-- The complete adaptive ordinary record program is interpreted literally, with no caller method, parser or source law. -/
theorem compiled_program (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (start : RootOutput) (cells : List FullOutput) (stop target slot : Nat) (real : Bool)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    {Value : Type} (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) Value)
    (before : State Kernel × ControllerState) :
    (simulateQ (compiled source start cells stop target slot real reserve route decode) work).run before =
      simulateQ (service source start cells stop target real reserve)
        ((simulateQ ((RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.handler source.crypto slot route decode).flattenStateT) work).run before) :=
  (QueryImpl.simulateQ_mapStateTBase_run _ _ _ _).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.coinLift' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.coinLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.coin_program' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.coin_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.ctx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.ctx

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.service' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.service

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.compiled

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.compiled_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.compiled_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.ctx_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.coin_program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.service includes [BeaconcryptCore.Computational.AdaptiveCtxDynamicKnownKeys.sourceImpl, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell.implementation, BeaconcryptCore.Computational.RegistrationNativePlatformOrdinaryWriter.write]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.compiled includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryWorld.handler]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.compiled_program includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryService.service]
