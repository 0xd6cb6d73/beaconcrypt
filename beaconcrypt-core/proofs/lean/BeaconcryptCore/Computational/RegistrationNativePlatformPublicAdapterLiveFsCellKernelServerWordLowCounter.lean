-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordRawCounter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! The actual public/refused Low adapter and private callback observations preserve the source parsed-attempt counter. Observation projection retains the complete native/provider/root-cache state and is local to each callback. -/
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

/-- The source selector increment of the actual concrete Low parser. -/
noncomputable def low_increment (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) : Nat :=
  raw_increment RegistrationNativeConcreteCodec.wire (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query)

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



/-- The actual public/refused Low callback has exactly its concrete parser's selector increment, including every ordinary reply and full private poststate. -/
theorem low_callback_counter (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ModelState) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + low_increment query := by
  rcases query with (coin | command) | refused
  case inl.inl =>
    exact raw_callback_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire (.inl coin) before result
      (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] using called)
  case inl.inr =>
    exact raw_callback_counter setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) before result
      (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] using called)
  case inr =>
    cases refused with
    | serverSend key bytes oversized =>
      exact raw_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire (.inr (.serverSend key bytes)) before result
        (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] using called)
    | beaconSend owner bytes oversized =>
      exact raw_callback_counter setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire (.inr (.beaconSend owner bytes)) before result
        (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] using called)

/-- Erasing only a callback’s added observation preserves its same ordinary result and complete actual model backend. -/
theorem observed_program_support {Value : Type} (work : OracleComp WordSpec Value)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs)
    (before : ModelState) (result : (Value × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord work).run past)).run before)) :
    (result.1.1, result.2) ∈ support ((simulateQ modelService work).run before) := by
  have projected : (result.1.1, result.2) ∈ support
      ((fun value : (Value × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState => (value.1.1, value.2)) <$> ((simulateQ modelService
        ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord work).run past)).run before)) := by
    simpa only [support_map, Prod.map_def, id_eq] using (Set.mem_image_of_mem (Prod.map Prod.fst id) called)
  rw [← StateT.run_map Prod.fst
    (simulateQ modelService ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord work).run past)) before] at projected
  simpa only [← simulateQ_map, RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase] using projected

/-- Private observations retain the actual Low selector update, for arbitrary prior observations and the entire reached backend. -/
theorem observed_low_counter (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run past)).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + low_increment query :=
  low_callback_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    query before (result.1.1, result.2)
    (observed_program_support setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      _ past before result called)

/-- The literal indexed live Low route keeps the exact actual parsed-attempt increment, with its ordinary reply, private observations and entire backend. -/
theorem indexed_low_counter (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inl (ordinal, query))))).run before)) :
    result.2.1.1.1.parsedAccepts = before.1.1.1.parsedAccepts + low_increment query :=
  observed_low_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    query [] before result called

#guard_full_output_values low_increment includes [raw_increment,
  RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativeConcreteCodec.wire]
#guard_full_output_values low_callback_counter includes [raw_callback_counter]
#guard_full_output_values observed_low_counter includes [low_callback_counter, observed_program_support]
#guard_full_output_values indexed_low_counter includes [observed_low_counter]
#guard_full_output_values observed_program_support includes [RegistrationNativePlatformPublicAdapterLiveFsRootFree.word_observe_erase]
#guard_full_output_values RegistrationNativePlatformPublicAdapterArchivalWordTyped.free includes [
  RegistrationNativeRawAdapter.adapter, RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler,
  RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_increment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_increment

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_callback_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_callback_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_low_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_low_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.indexed_low_counter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.indexed_low_counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_program_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_program_support
