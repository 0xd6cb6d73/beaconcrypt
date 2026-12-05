-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordLowCounter
/-! Source parser routes without a typed Accept cannot use the exposed getter. Their complete actual arbitrary-root callbacks frame its phase, including failures and private observations. -/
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



local notation "NonAccept" => RegistrationNativePlatformPublicAdapterArchivalWordRetainedQuiet.NonAccept

private theorem typed_noAccept_phase {Value : Type} (typedWire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) (before : ModelState) (result : Value × ModelState) :
    work.AllQueriesSatisfy NonAccept →
    result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire) work)).run before) →
    result.2.1.2.1.2 = before.1.2.1.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    intro _quiet called
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    exact congrArg (fun value : Value × ModelState => value.2.1.2.1.2) called
  | query_bind query next ih =>
    intro quiet called
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    exact let ⟨⟨reply, middle⟩, first, rest⟩ := called
      let conditions := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
      (ih reply middle result (conditions.2 reply) rest).trans
        (nonAccept_model_phase setup nativeAmbient selected pairs publicKey challenge candidate root exposed checks typedWire
          query conditions.1 before (reply, middle) first)

omit primitives in
private theorem nonAccept_of_kind (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    RegistrationNativeRawAdapter.kind query ≠ (3 : Fin 12) → NonAccept query :=
  match query with
  | .inl _ => fun _ => True.intro
  | .inr (.accept _) => fun excluded => False.elim (excluded rfl)
  | .inr (.create _ _ _) => fun _ => True.intro
  | .inr (.bundle _) => fun _ => True.intro
  | .inr (.build _ _) => fun _ => True.intro
  | .inr (.finish _ _) => fun _ => True.intro
  | .inr (.hmac _ _) => fun _ => True.intro
  | .inr (.hash _) => fun _ => True.intro
  | .inr (.serverSend _ _) => fun _ => True.intro
  | .inr (.serverRaw _) => fun _ => True.intro
  | .inr (.beaconSend _ _) => fun _ => True.intro
  | .inr (.beaconRaw _ _) => fun _ => True.intro

omit primitives in
private theorem nonAccept_adapter (rawWire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeInterface.Spec.Domain)
    (ordinary : RegistrationNativeLedgerCaps.coreKind query ≠ (3 : Fin 12)) :
    (RegistrationNativeRawAdapter.adapter rawWire query).AllQueriesSatisfy NonAccept := by
  have bounded : (RegistrationNativeRawAdapter.adapter rawWire query).IsQueryBoundP
      (fun typed => RegistrationNativeRawAdapter.kind typed = (3 : Fin 12)) 0 := by
    simpa only [ite_eq_right ordinary] using (RegistrationNativeRawAdapter.query_bound rawWire query (3 : Fin 12))
  have excluded := (isQueryBoundP_zero_iff (RegistrationNativeRawAdapter.adapter rawWire query)
    (fun typed => RegistrationNativeRawAdapter.kind typed ≠ (3 : Fin 12))).1
    (by simpa only [not_not] using bounded)
  exact excluded.mono nonAccept_of_kind

omit primitives in
private theorem zero_raw_route (rawWire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeInterface.Spec.Domain) (zero : raw_increment rawWire query = 0) :
    (RegistrationNativeRawAdapter.adapter rawWire query).AllQueriesSatisfy NonAccept := by
  cases query with
  | inl coin => exact nonAccept_adapter rawWire (.inl coin) (by
      simp [RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore, PqxdhDeploymentCompileBudget.commandKind])
  | inr command =>
    cases command with
    | accept raw =>
      cases parsed : RegistrationNativeWire.readInit rawWire raw with
      | none => simp [RegistrationNativeRawAdapter.adapter, parsed]
      | some packet => simp [raw_increment, parsed] at zero
    | _ =>
      apply nonAccept_adapter
      simp [RegistrationNativeLedgerCaps.coreKind, RegistrationNativeInterface.eraseCore,
        RegistrationNativeInterface.eraseCommand, PqxdhDeploymentCompileBudget.commandKind]

/-- A raw route whose actual parser issues no Accept frames the selected getter phase, with arbitrary private root replies and all failures. -/
theorem raw_zero_phase (typedWire rawWire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeInterface.Spec.Domain) (zero : raw_increment rawWire query = 0)
    (before : ModelState) (result : RegistrationNativeInterface.Spec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordTyped.handler setup checks typedWire)
        (RegistrationNativeRawAdapter.adapter rawWire query))).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 :=
  typed_noAccept_phase setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    typedWire _ before result (zero_raw_route rawWire query zero) called

/-- Zero-increment actual public/refused Low routes preserve the selected getter phase. -/
theorem low_zero_phase (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (zero : low_increment query = 0)
    (before : ModelState) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 := by
  rcases query with (coin | command) | refused
  case inl.inl =>
    exact raw_zero_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire (.inl coin) zero before result
      (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] using called)
  case inl.inr =>
    exact raw_zero_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire
      (.inr (RegistrationNativePlatformPublicAdapterInterface.nativeCommand command)) zero before result
      (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter,
        RegistrationNativePlatformPublicAdapterInterface.adapter, simulateQ_spec_query] using called)
  case inr =>
    cases refused with
    | serverSend key bytes oversized =>
      exact raw_zero_phase setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire (.inr (.serverSend key bytes)) zero before result
        (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] using called)
    | beaconSend owner bytes oversized =>
      exact raw_zero_phase setup checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
        RegistrationNativeConcreteCodec.wire RegistrationNativeConcreteCodec.wire (.inr (.beaconSend owner bytes)) zero before result
        (by simpa only [RegistrationNativePlatformPublicAdapterArchivalWordTyped.free,
          RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, simulateQ_spec_query] using called)


/-- Private observations retain zero-increment Low phase preservation for the complete reached backend. -/
theorem observed_low_zero_phase (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (zero : low_increment query = 0)
    (past : RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run past)).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 :=
  low_zero_phase setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    query zero before (result.1.1, result.2)
    (observed_program_support setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
      _ past before result called)


/-- The literal indexed live zero-increment Low route preserves the phase with every reply and complete poststate. -/
theorem indexed_low_zero_phase (ordinal : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (zero : low_increment query = 0)
    (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState)
    (called : result ∈ support ((simulateQ modelService
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks (.inl (.inl (ordinal, query))))).run before)) :
    result.2.1.2.1.2 = before.1.2.1.2 :=
  observed_low_zero_phase setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root exposed
    query zero [] before result called


#guard_full_output_values raw_zero_phase includes [RegistrationNativeRawAdapter.query_bound,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.nonAccept_model_phase]
#guard_full_output_values low_zero_phase includes [raw_zero_phase]
#guard_full_output_values observed_low_zero_phase includes [low_zero_phase, observed_program_support]
#guard_full_output_values indexed_low_zero_phase includes [observed_low_zero_phase]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_zero_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.raw_zero_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_zero_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.low_zero_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_low_zero_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.observed_low_zero_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.indexed_low_zero_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.indexed_low_zero_phase
