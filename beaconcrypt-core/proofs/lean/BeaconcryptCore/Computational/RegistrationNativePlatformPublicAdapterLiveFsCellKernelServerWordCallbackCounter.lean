-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordNativeCounter
import BeaconcryptCore.Computational.RegistrationNativeParsedCounterSource
/-! Every actual typed callback updates the parsed selector by its actual Accept classification under arbitrary private root replies. This source counter law supplies the initialized selected-getter window. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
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


private theorem mapped_callback_counter {Value : Type} (query : (WordSpec).Domain)
    (observe : (WordSpec).Range query → Value) (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (observe <$> (liftM ((WordSpec).query query)))).run before)) :
    result.2.1.1.1.parsedAccepts = afterWordCounter query before.1 := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
  exact let ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
    (congrArg (fun value : Value × ModelState => value.2.1.1.1.parsedAccepts) same).trans
      (root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        query before actual supported)

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain
  RegistrationNativePlatformSourceSeal.build RegistrationNativeKemBeaconCompiler.beacon
  RegistrationNativeBeaconFrontend.create RegistrationNativePlatformPublicAdapterArchivalKemBundle.program

/-- Every actual typed callback increments the parsed selector exactly at Accept entry and preserves it otherwise, for every return under arbitrary private root replies. -/
theorem typed_callback_counter (typedWire : RegistrationNativeWire.Wire) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : ModelState) (result : RegistrationNativeRawAdapter.TypedSpec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire query)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + (RegistrationNativeParsedCounterSource.isAccept query).toNat := by
  cases query with
  | inl coin =>
    change result ∈ support ((simulateQ modelService
      (liftM ((WordSpec).query (.inl (.inl (.world (.inl coin))))))).run before) at called
    exact root_model_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      (.inl (.inl (.world (.inl coin)))) before result (by simpa only [simulateQ_spec_query] using called)
  | inr command =>
    cases command with
    | build handle application =>
      let observe : RustM (Option (U64 × alloc.vec.Vec U8)) → RustM (Option (U64 × Pqxdh.Bytes)) := fun value => do
        let optional ← value
        .ok (optional.map fun entry => (entry.1, TranscriptAuthParts.absSlice entry.2))
      change result ∈ support ((simulateQ modelService
        (observe <$> (liftM ((WordSpec).query (.inl (.inr (.build handle application))))))).run before) at called
      exact mapped_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.build handle application))) observe before result called
    | create edPin mlPin keyId =>
      exact create_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        edPin mlPin keyId before result called
    | bundle index =>
      exact bundle_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        index before result called
    | accept packet =>
      exact typedAccept_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        packet before result called
    | finish index packet =>
      exact finish_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire typedWire) index packet before result called
    | hmac key message =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inr (.inr (key, message)))))).run before) at called
      exact root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inr (.inr (key, message))) before result (by simpa only [simulateQ_spec_query] using called)
    | hash bytes =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inl (.world (.inr (.hash bytes)))))))).run before) at called
      exact root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inl (.world (.inr (.hash bytes))))) before result (by simpa only [simulateQ_spec_query] using called)
    | serverSend key plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inl (plaintext, key))))))))).run before) at called
      exact root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inl (.inl (plaintext, key)))))) before result (by simpa only [simulateQ_spec_query] using called)
    | serverRaw raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inl (.inr raw)))))))).run before) at called
      exact root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inl (.inr raw))))) before result (by simpa only [simulateQ_spec_query] using called)
    | beaconSend owner plaintext =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inl plaintext)))))))).run before) at called
      exact root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inr (owner, .inl plaintext))))) before result (by simpa only [simulateQ_spec_query] using called)
    | beaconRaw owner raw =>
      change result ∈ support ((simulateQ modelService
        (liftM ((WordSpec).query (.inl (.inr (.record (.inr (owner, .inr raw)))))))).run before) at called
      exact root_model_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        (.inl (.inr (.record (.inr (owner, .inr raw))))) before result (by simpa only [simulateQ_spec_query] using called)

#guard_full_output_values typed_callback_counter includes [typedAccept_counter, create_counter,
  bundle_counter, finish_counter, root_model_counter]
#guard_full_output_values mapped_callback_counter includes [root_model_counter]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler includes [
  RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
  RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish,
  RegistrationNativePlatformPublicAdapterArchivalWordLiteral.compile]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typed_callback_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.typed_callback_counter
