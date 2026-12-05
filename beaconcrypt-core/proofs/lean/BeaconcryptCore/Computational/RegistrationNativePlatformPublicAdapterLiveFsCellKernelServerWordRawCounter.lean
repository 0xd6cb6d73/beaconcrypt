-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordCallbackCounter
/-! The actual raw parser preserves typed callback counter effects and counts only parsed Accept entries. Native failures and every full private/root poststate remain in the execution. -/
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

/-- Only a successfully parsed raw Init enters the typed Accept counter update. -/
def raw_increment (rawWire : RegistrationNativeWire.Wire) : RegistrationNativeInterface.Spec.Domain → Nat
  | .inr (.accept raw) => (RegistrationNativeWire.readInit rawWire raw).isSome.toNat
  | _ => 0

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



private theorem mapped_typed_counter {Value : Type} (typedWire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (observe : RegistrationNativeRawAdapter.TypedSpec.Range query → Value)
    (before : ModelState) (result : Value × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire)
        (observe <$> (liftM (RegistrationNativeRawAdapter.TypedSpec.query query))))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + (RegistrationNativeParsedCounterSource.isAccept query).toNat := by
  simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
  exact let ⟨actual, supported, same⟩ := mem_support_map_peel _ _ called
    (congrArg (fun value : Value × ModelState => value.2.1.1.1.parsedAccepts) same).trans
      (typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire query before actual supported)

attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate
  RegistrationServerNativeSource.authenticate RegistrationServerNativeSource.retain
  RegistrationNativePlatformSourceSeal.build RegistrationNativeKemBeaconCompiler.beacon
  RegistrationNativeBeaconFrontend.create RegistrationNativePlatformPublicAdapterArchivalKemBundle.program

/-- The actual raw adapter increments only for a parsed Init; typed failures retain their reached state and malformed Init bytes perform no typed Accept. -/
theorem raw_callback_counter (typedWire rawWire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeInterface.Spec.Domain) (before : ModelState)
    (result : RegistrationNativeInterface.Spec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire)
        (RegistrationNativeRawAdapter.adapter rawWire query))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + raw_increment rawWire query := by
  cases query with
  | inl coin =>
    exact typed_callback_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      typedWire (.inl coin) before result
      (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)
  | inr command =>
    cases command with
    | accept raw =>
      cases parsed : RegistrationNativeWire.readInit rawWire raw with
      | none =>
        simp only [RegistrationNativeRawAdapter.adapter, parsed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
        simpa [raw_increment, parsed] using
          (congrArg (fun value : Option Nat × ModelState => value.2.1.1.1.parsedAccepts) called)
      | some packet =>
        simp only [raw_increment, parsed]
        exact mapped_typed_counter setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
          typedWire (.inr (.accept packet)) RegistrationNativeRawAdapter.resultOption before result
          (by simpa only [RegistrationNativeRawAdapter.adapter, parsed] using called)
    | create edBytes mlBytes keyId =>
      cases edParsed : PqxdhDeploymentInterface.parsePin edBytes with
      | none =>
        simp only [RegistrationNativeRawAdapter.adapter, edParsed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
        exact congrArg (fun value : Option Nat × ModelState => value.2.1.1.1.parsedAccepts) called
      | some edPin =>
        cases mlParsed : RegistrationNativeWire.parseMldsaPin mlBytes with
        | none =>
          simp only [RegistrationNativeRawAdapter.adapter, edParsed, mlParsed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
          exact congrArg (fun value : Option Nat × ModelState => value.2.1.1.1.parsedAccepts) called
        | some mlPin =>
          exact mapped_typed_counter setup checks wire route representation created credential view failure allocation
            reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
            typedWire (.inr (.create edPin mlPin keyId)) RegistrationNativeRawAdapter.resultOption before result
            (by simpa only [RegistrationNativeRawAdapter.adapter, edParsed, mlParsed] using called)
    | bundle index =>
      exact mapped_typed_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.bundle index)) RegistrationNativeRawAdapter.resultOption before result
        (by simpa only [RegistrationNativeRawAdapter.adapter] using called)
    | build handle payload =>
      exact mapped_typed_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.build handle (RegistrationNativeRawAdapter.application payload))) RegistrationNativeRawAdapter.responseOption before result
        (by simpa only [RegistrationNativeRawAdapter.adapter] using called)
    | finish owner raw =>
      exact mapped_typed_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.finish owner (RegistrationNativeWire.readResponse rawWire raw))) RegistrationNativeRawAdapter.resultOption before result
        (by simpa only [RegistrationNativeRawAdapter.adapter] using called)
    | hmac key message =>
      exact typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.hmac key message)) before result
        (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)
    | hash bytes =>
      exact typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.hash bytes)) before result
        (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)
    | serverSend key plaintext =>
      exact typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.serverSend key plaintext)) before result
        (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)
    | serverRaw raw =>
      exact typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.serverRaw raw)) before result
        (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)
    | beaconSend owner plaintext =>
      exact typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.beaconSend owner plaintext)) before result
        (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)
    | beaconRaw owner raw =>
      exact typed_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        typedWire (.inr (.beaconRaw owner raw)) before result
        (by simpa only [RegistrationNativeRawAdapter.adapter, simulateQ_spec_query] using called)

#guard_full_output_values raw_increment includes [RegistrationNativeWire.readInit]
#guard_full_output_values mapped_typed_counter includes [typed_callback_counter]
#guard_full_output_values raw_callback_counter includes [typed_callback_counter,
  RegistrationNativeWire.readInit, RegistrationNativeWire.parseMldsaPin, PqxdhDeploymentInterface.parsePin]
#guard_full_output_values RegistrationNativeRawAdapter.adapter includes [RegistrationNativeWire.readInit,
  RegistrationNativeWire.readResponse, RegistrationNativeRawAdapter.application,
  RegistrationNativeWire.parseMldsaPin, PqxdhDeploymentInterface.parsePin]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_increment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_callback_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_callback_counter
