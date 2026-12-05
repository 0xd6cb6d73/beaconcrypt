-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeUniform
import BeaconcryptCore.Computational.RegistrationNativePlatformViewStable
/-! The complete corrected Native callback and arbitrary adaptive continuations preserve every operational Native/platform coordinate when only the private analysis uniform count is projected. This functional law does not replace the primitive resource bills or assert cryptographic KEM indistinguishability. -/
open OracleComp OracleSpec CoreModels Aeneas beaconcrypt_core
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform
open PqxdhServerAuthExperiment (Setup Checks)
open BeaconcryptCore.Refinement
open RegistrationNativePlatformViewStable
open RegistrationNativePlatformPublicAdapterArchivalNativeUniform (mask mask_idempotent)
open RegistrationNativeKemServerState (maskServer)
variable {n : Nat} {I KemSK P E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

private theorem server_stable (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) Value)
    (same : Stable maskServer work) :
    Stable mask (RegistrationNativePlatformExperiment.server (KemSK := KemSK) (source := source) work) := by
  intro before
  have changed := congrArg (fun computation =>
    (fun result => (result.1, { before with server := result.2 })) <$> computation) (same before.server)
  simpa only [RegistrationNativePlatformExperiment.server, StateT.run, Functor.map_map,
    mask, RegistrationNativeKemServerState.toNative, RegistrationNativeKemServerState.ofNative,
    RegistrationNativeKemServerState.mask, maskServer, RegistrationNativeKemWorldUniform.mask,
    Prod.map, id_eq] using changed

private theorem map_apply {S A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : A → B) (work : StateT S m A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

private theorem lift_native_stable (work : RegistrationNativeExperiment.M n KemSK source Value)
    (same : Stable mask work) :
    Stable mask (RegistrationNativePlatformExperiment.liftNative (m := StateT P ProbComp)
      RegistrationNativePlatformMldsaProgram.coins work) := by
  intro before
  funext previous
  simpa only [RegistrationNativePlatformExperiment.liftNative, RegistrationNativePlatformMldsaProgram.lift_coins,
    map_apply, StateT.run, StateT.lift, bind_pure_comp, Functor.map_map, Prod.map, id_eq] using
    congrArg (fun computation => (fun result => (result, previous)) <$> computation) (same before)

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Every actual corrected callback, including shared platform writers and registration failures, retains the complete operational observation under uniform-only projection. -/
theorem handler_input (selected : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    Stable mask (RegistrationNativePlatformOrdinaryExperiment.handler (n := n)
      setup checks wire route representation created source credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer selected) := by
  cases selected with
  | inl coin =>
      exact lift_native_stable _ (RegistrationNativePlatformPublicAdapterArchivalNativeUniform.trusted_input
        setup checks wire route representation created (.inl (.inl coin)))
  | inr command =>
      cases command with
      | build handle application =>
          exact bind_stable mask _ _
            (server_stable _ (RegistrationNativePlatformPublicAdapterArchivalBuildOuterUniform.build_input setup
              (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
              (RegistrationNativeMldsa.owned source credential) helper writer handle application))
            (fun _ => pure_stable mask mask_idempotent _)
      | accept packet =>
          exact bind_stable mask _ _
            (modify_stable mask (fun before => { before with parsedAccepts := before.parsedAccepts + 1 }) (fun _ => rfl))
            (fun _ => server_stable _ (RegistrationNativePlatformPublicAdapterArchivalServerUniform.accept_input
              setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) checks reserveRegistration route source.verify
              representation created packet))
      | create edPin mlPin keyId =>
          exact lift_native_stable _ (RegistrationNativePlatformPublicAdapterArchivalNativeUniform.beacon_input
            setup checks wire route representation created _)
      | finish owner packet =>
          exact lift_native_stable _ (RegistrationNativePlatformPublicAdapterArchivalNativeUniform.beacon_input
            setup checks wire route representation created _)
      | bundle owner =>
          exact RegistrationNativePlatformPublicAdapterArchivalNativeUniform.bundle_input
            setup checks wire route representation created writer owner
      | serverSend keyId plaintext =>
          exact RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input
            setup wire reserveFrame route (.inl (.inl (plaintext, keyId)))
      | serverRaw raw =>
          exact RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input
            setup wire reserveFrame route (.inl (.inr raw))
      | beaconSend owner plaintext =>
          exact RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input
            setup wire reserveFrame route (.inr (owner, .inl plaintext))
      | beaconRaw owner raw =>
          exact RegistrationNativePlatformPublicAdapterArchivalNativeUniform.record_input
            setup wire reserveFrame route (.inr (owner, .inr raw))
      | hmac key message => exact lift_native_stable _ (pure_stable mask mask_idempotent _)
      | hash bytes =>
          exact lift_native_stable _ (RegistrationNativePlatformPublicAdapterArchivalNativeUniform.trusted_input
            setup checks wire route representation created (.inl (.inr (.hash bytes))))

/-- Arbitrary adaptive corrected Native continuations inherit the actual callback projection, retaining their same first-phase reply and shared physical state. -/
theorem program_input (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) :
    Stable mask (simulateQ (RegistrationNativePlatformOrdinaryExperiment.handler (n := n)
      setup checks wire route representation created source credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer) work) :=
  program_stable mask mask_idempotent _
    (handler_input setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer) work

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform.handler_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform.handler_input

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform.program_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalCallbackUniform.program_input
