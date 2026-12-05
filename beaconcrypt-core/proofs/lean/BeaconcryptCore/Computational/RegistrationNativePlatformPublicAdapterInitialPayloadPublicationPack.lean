-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformServerPublication
import BeaconcryptCore.Computational.RegistrationNativePlatformPackedState
/-! Flattening the actual native/platform state stack commutes with the complete current hash/sign/publication controller. Both poststates and every Rust failure/refusal remain unchanged; the encoder stays stateful. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack
open RegistrationNativePlatformServerPublication
open RegistrationNativePlatformPackedState (pack pure_pack bind_pack)
open RegistrationWorldServerPublication (Result)
variable {S P Encoded :Type} {m :Type→Type} [Monad m] [LawfulMonad m]

private theorem with_pack {Input :Type} (action :RustM Input)
    (next :Input→StateT S (StateT P m) (RustM (Result Encoded))) :
    pack (continueWith action next)=continueWith action (fun value=>pack (next value)):=by
  cases action <;>simp only [continueWith,pure_pack]

private theorem result_pack {Input :Type} (action :RustM (core.result.Result Input pqxdh.ServerState))
    (next :Input→StateT S (StateT P m) (RustM (Result Encoded))) :
    pack (continueResult action next)=continueResult action (fun value=>pack (next value)):=by
  cases action with
  | fail error | div=>simp only [continueResult,pure_pack]
  | ok result=>cases result <;>simp only [continueResult,pure_pack]

/-- The literal response writer and its native publication continuation retain both states under packing. -/
theorem ready_pack
    (encode :registration.SignedResponseView→StateT S (StateT P m) (RustM (core.option.Option Encoded)))
    (pending :registration.ServerResponseReady):
    pack (ready encode pending)=ready (fun view=>pack (encode view)) pending:=by
  unfold ready
  rw [with_pack]
  apply congrArg (continueWith pending.message)
  funext view
  simp only [bind_pack,pure_pack]

/-- Packing preserves the actual optional signature and complete stateful writer continuation. -/
theorem signing_pack (impl :QueryImpl RegistrationSigningShared.Spec (StateT S (StateT P m)))
    (encode :registration.SignedResponseView→StateT S (StateT P m) (RustM (core.option.Option Encoded)))
    (payload :MldsaTranscriptAuth.Payload) (digest :CtxRomAuth.CtxDigest)
    (pending :registration.ServerResponseSigning):
    pack (signing impl encode payload digest pending)=
      signing (fun query=>pack (impl query)) (fun view=>pack (encode view)) payload digest pending:=by
  unfold signing
  rw [with_pack]
  apply congrArg (continueWith pending.request)
  funext request
  rw [bind_pack]
  apply congrArg (Bind.bind (pack (impl (.sign request payload digest))))
  funext signature
  rw [result_pack]
  congr 1
  funext ready
  exact ready_pack encode ready

/-- The full current source hash/sign/publication body commutes with packing its same physical source/platform execution. -/
theorem program_pack (impl :QueryImpl RegistrationSigningShared.Spec (StateT S (StateT P m)))
    (encode :registration.SignedResponseView→StateT S (StateT P m) (RustM (core.option.Option Encoded)))
    (pending :registration.ServerResponseHash):
    pack (program impl encode pending)=program (fun query=>pack (impl query)) (fun view=>pack (encode view)) pending:=by
  unfold program
  rw [with_pack]
  apply congrArg (continueWith pending.request)
  funext request
  rw [bind_pack]
  apply congrArg (Bind.bind (pack (impl (.hash request))))
  funext digest
  rw [result_pack]
  congr 1
  funext signing
  exact signing_pack impl encode _ digest signing

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.ready_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.ready_pack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.signing_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.signing_pack

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack
