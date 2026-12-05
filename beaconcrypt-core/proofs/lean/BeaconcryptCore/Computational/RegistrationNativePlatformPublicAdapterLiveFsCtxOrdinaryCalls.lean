-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxCell
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpeningBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSealingBounds
import BeaconcryptCore.Computational.RawCtxChainOwner
/-! Executable ordinary send/receive callbacks use opaque chain handles and material slots. The CTX service owns the private cache and source primitive counters. Frame encoding/allocation remains a separate reached writer query after the protected payload exists, including actual writer failure. Nonce refusal sets a sticky analysis stop flag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls
open RegistrationNativePlatformPublicAdapterLiveFsCtxCell (Kernel)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle)
open RawCtxSelectedMessageKey (Slot)
open RawCtxSelectedMessageSealing (SealResult)

abbrev WriterSpec := RawCtxReceive.DecodedFrame →ₒ Option Pqxdh.Bytes
abbrev Spec := ((RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec + AdaptiveCtxDynamicKnownKeys.Spec) + WriterSpec) + (Unit →ₒ Unit)
structure ControllerState where
  nonceStopped : Bool
  frames : List RawCtxReceive.DecodedFrame

abbrev M := StateT ControllerState (OracleComp Spec)

def cellLift : QueryImpl RegistrationNativePlatformPublicAdapterLiveFsCtxCell.Spec (OracleComp Spec) :=
  fun query => Spec.query (.inl (.inl (.inl query)))

def ctxLift : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp Spec) :=
  fun query => Spec.query (.inl (.inl (.inr query)))

/-- Public operation-kind accounting is deterministic and never exposes the hidden commitment branch. -/
def sealCharge : M Unit := StateT.lift (Spec.query (.inr ()))

/-- Payload protection ends before the real frame writer is invoked. -/
def payloadWriter : RawCtxMixedShared.Writer := fun frame => some frame.payload

noncomputable def derive (handle : Handle) : M (Handle × Slot) :=
  StateT.lift (simulateQ cellLift (RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step handle))

noncomputable def opening (slot : Nat) (input : RawCtxInterpretedArguments.Input Slot RawCtxWholeOwner.OpenContext) : M (Option Pqxdh.Bytes) :=
  StateT.lift (simulateQ ctxLift (RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call slot input))

/-- The protected record is obtained first; nonce refusal is terminal for the private decision and ordinary writer None remains a reached optional result. -/
noncomputable def sealing (crypto : Pqxdh.Crypto)
    (input : RawCtxInterpretedArguments.Input Slot RawCtxSourceSend.SealContext) : M (Option Pqxdh.Bytes) := do
  let _ ← sealCharge
  let sealed ← StateT.lift (simulateQ ctxLift (RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call crypto payloadWriter input))
  match sealed with
  | .repeatedNonce =>
      modify fun before => {before with nonceStopped := true}
      pure none
  | .completed none => pure none
  | .completed (some payload) => do
      let frame : RawCtxReceive.DecodedFrame := ⟨input.sequence, input.context.senderId, payload⟩
      modify fun before => {before with frames := before.frames ++ [frame]}
      StateT.lift (Spec.query (.inl (.inr frame)))

/-- The actual controller retains both directional handles, skipped slots and exact source metadata while asking no source-key interpretation. -/
noncomputable def calls (crypto : Pqxdh.Crypto) (slot : Nat) : RawCtxChainOwner.Calls Kernel M :=
  { receive := fun entry requested context => simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.receiveLabels derive (opening slot))
      (RawCtxChainReceive.execute entry requested context)
    send := fun entry context => simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCtxKernelLabels.sendLabels derive (sealing crypto))
      (RawCtxChainSend.execute entry context) }

#guard_full_output_values calls excludes [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.keyAt,
  RawCtxSelectedMessageKey.interpret, RegistrationNativePlatformPublicAdapterLiveFsCellKernel.nativeKernel]
#guard_full_output_values calls includes [RegistrationNativePlatformPublicAdapterLiveFsCtxCell.step,
  RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadOpening.call, RegistrationNativePlatformPublicAdapterLiveFsCtxSealing.call]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.cellLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.cellLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.ctxLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.ctxLift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.payloadWriter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.derive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.derive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.opening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.opening

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.sealing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.sealing

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.calls

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.ControllerState' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.ControllerState

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.sealCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.sealCharge

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.sealing includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxOrdinaryCalls.sealCharge]
