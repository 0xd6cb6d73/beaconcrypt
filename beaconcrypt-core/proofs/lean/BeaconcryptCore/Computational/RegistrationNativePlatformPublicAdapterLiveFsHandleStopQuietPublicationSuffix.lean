-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBranches
/-! The original publication controller sequences its real hash, signature and encoder callbacks while retaining every failure, refusal and reached state. Concrete source callbacks discharge the local structural certificates before the complete Build theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (CellSpec)
variable {State Encoded : Type}
variable (encode : registration.SignedResponseView → StateT State (OracleComp CellSpec) (RustM (core.option.Option Encoded)))
variable (quietEncode : ∀ view state, ((encode view).run state).AllQueriesSatisfy NonReveal)
include quietEncode

/-- Encoding passes its complete poststate to the original publication finish. -/
theorem publication_ready_quiet (pending : registration.ServerResponseReady) (state : State) :
    ((RegistrationNativePlatformServerPublication.ready encode pending).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformServerPublication.ready RegistrationNativePlatformServerPublication.continueWith
  cases message : pending.message with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok view =>
    apply state_bind_quiet
    · exact quietEncode view
    · intro _ _
      exact allQueriesSatisfy_pure _ _

variable (sign : QueryImpl RegistrationSigningShared.Spec (StateT State (OracleComp CellSpec)))
variable (quietSign : ∀ query state, ((sign query).run state).AllQueriesSatisfy NonReveal)
include quietSign

/-- The original signing continuation keeps every source signature outcome and reached state. -/
theorem publication_sign_quiet (payload : MldsaTranscriptAuth.Payload) (digest : CtxRomAuth.CtxDigest)
    (pending : registration.ServerResponseSigning) (state : State) :
    ((RegistrationNativePlatformServerPublication.signing sign encode payload digest pending).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformServerPublication.signing RegistrationNativePlatformServerPublication.continueWith
  cases requestEq : pending.request with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok request =>
    apply state_bind_quiet
    · exact quietSign (.sign request payload digest)
    · intro signature before
      unfold RegistrationNativePlatformServerPublication.continueResult
      cases resumed : pending.resume signature with
      | fail error => exact allQueriesSatisfy_pure _ _
      | div => exact allQueriesSatisfy_pure _ _
      | ok outcome => cases outcome with
        | Err previous => exact allQueriesSatisfy_pure _ _
        | Ok ready => exact publication_ready_quiet encode quietEncode ready before

/-- The complete original publication program keeps the exact hash/sign/encode order. -/
theorem publication_program_quiet (pending : registration.ServerResponseHash) (state : State) :
    ((RegistrationNativePlatformServerPublication.program sign encode pending).run state).AllQueriesSatisfy NonReveal := by
  unfold RegistrationNativePlatformServerPublication.program RegistrationNativePlatformServerPublication.continueWith
  cases requestEq : pending.request with
  | fail error => exact allQueriesSatisfy_pure _ _
  | div => exact allQueriesSatisfy_pure _ _
  | ok request =>
    apply state_bind_quiet
    · exact quietSign (.hash request)
    · intro digest before
      unfold RegistrationNativePlatformServerPublication.continueResult
      cases resumed : pending.resume (.Some (RegistrationAuthenticationShared.digestArray digest)) with
      | fail error => exact allQueriesSatisfy_pure _ _
      | div => exact allQueriesSatisfy_pure _ _
      | ok outcome => cases outcome with
        | Err previous => exact allQueriesSatisfy_pure _ _
        | Ok signing => exact publication_sign_quiet encode quietEncode sign quietSign _ digest signing before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.publication_ready_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.publication_ready_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.publication_sign_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.publication_sign_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.publication_program_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.publication_program_quiet
