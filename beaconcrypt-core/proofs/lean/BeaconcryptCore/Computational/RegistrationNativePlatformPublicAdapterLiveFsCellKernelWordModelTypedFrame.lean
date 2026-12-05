-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
import BeaconcryptCore.Computational.RegistrationNativeParsedCounterSource
/-! Every actual typed callback updates the parsed selector by its actual Accept classification under arbitrary private root replies. This source counter law supplies the initialized selected-getter window. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelQuiet
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconFinish
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelBeaconCreateBundle
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
variable (exposed : Bool)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root exposed


/-- The two callbacks which can change the retained Server roster are handled separately. -/
def NonRoster (query : RegistrationNativeRawAdapter.TypedSpec.Domain) : Prop := match query with
  | .inr (.accept _) | .inr (.build _ _) => False
  | _ => True

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain
  RegistrationNativePlatformSourceSeal.build RegistrationNativeKemBeaconCompiler.beacon
  RegistrationNativeBeaconFrontend.create RegistrationNativePlatformPublicAdapterArchivalKemBundle.program

/-- Every actual typed callback increments the parsed selector exactly at Accept entry and preserves it otherwise, for every return under arbitrary private root replies. -/
theorem typed_callback_sessions (typedWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ModelState) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState)
    (allowed : NonRoster query)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire query)).run before)) :
    result.2.1.1.1.server.sessions = before.1.1.1.server.sessions := by
  cases query with
  | inl coin =>
    change result ∈ support ((simulateQ modelService
      (liftM ((WordSpec).query (.inl (.inl (.world (.inl coin))))))).run before) at called
    exact root_model_sessions setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inl (.inl (.world (.inl coin)))) before result True.intro (by simpa only [simulateQ_spec_query] using called)
  | inr command =>
    cases command with
    | build _ _ => exact False.elim allowed
    | create edPin mlPin keyId =>
      exact create_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        edPin mlPin keyId before result called
    | bundle index =>
      exact bundle_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        index before result called
    | accept _ => exact False.elim allowed
    | finish index packet =>
      exact finish_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire typedWire) index packet before result called
    | hmac key message =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inr (.inr (key, message)))))).run before) at called
      exact root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inr (.inr (key, message))) before result True.intro (by simpa only [simulateQ_spec_query] using called)
    | hash bytes =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inl (.world (.inr (.hash bytes)))))))).run before) at called
      exact root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inl (.world (.inr (.hash bytes))))) before result True.intro (by simpa only [simulateQ_spec_query] using called)
    | serverSend key plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inl (plaintext, key))))))))).run before) at called
      exact root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inl (.inl (plaintext, key)))))) before result True.intro (by simpa only [simulateQ_spec_query] using called)
    | serverRaw raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inr raw)))))))).run before) at called
      exact root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inl (.inr raw))))) before result True.intro (by simpa only [simulateQ_spec_query] using called)
    | beaconSend owner plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inl plaintext)))))))).run before) at called
      exact root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inr (owner, .inl plaintext))))) before result True.intro (by simpa only [simulateQ_spec_query] using called)
    | beaconRaw owner raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inr raw)))))))).run before) at called
      exact root_model_sessions setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inr (owner, .inr raw))))) before result True.intro (by simpa only [simulateQ_spec_query] using called)


#guard_full_output_values typed_callback_sessions includes [create_sessions, bundle_sessions, finish_sessions, root_model_sessions]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.NonRoster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.NonRoster

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.typed_callback_sessions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelTypedFrame.typed_callback_sessions
