-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterCtxTargetFraming
/-! The executable current frontend closes its masked backend and canonical World into one dynamic CTX client. The frontend retains the single actual platform state. The closure retains material-free backend state and the complete counter-projected canonical World, and has no selected key or hash-cache field. Stage-origin effects are charged separately from already-counted World effects. This compiler alone does not assert source nonce freshness or an eligible-event secrecy bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (WorldSpec Slot EffectKind)
open RegistrationNativeHiddenInterpreter (Provider)
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding erase
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

abbrev State (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState ×
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n
abbrev M (n : Nat) (KemSK ProviderState A : Type) := StateT (State n KemSK ProviderState) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) A

def charge (kind : EffectKind) (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n :=
  { before with effects := Function.update before.effects kind (before.effects kind + 1) }

/-- Only reached source commitment work is charged. A rejected selected seal has no commitment hash; malformed raw bytes have no private suffix lookup. -/
def chargeRequest (decode : RawDecoder) (query : ReceiveSpec.Domain) (answer : ReceiveSpec.Range query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n :=
  match query with
  | .inl (.inl _) => charge .coin before
  | .inl (.inr (.inl _)) => charge .hash before
  | .inl (.inr (.inr _)) => if answer.isSome then charge .hash before else before
  | .inr raw => if (decode raw).isSome then charge .hash before else before

def chargeCtx (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (answer : AdaptiveCtxDynamicKnownKeys.Spec.Range query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n :=
  match query with
  | .inl request => chargeRequest RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode request answer before
  | .inr call => chargeRequest call.decode call.request answer before

noncomputable def world (setup : Setup base KemSK) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) : QueryImpl (WorldSpec n) (M n KemSK ProviderState) := fun query before =>
  (fun result => (result.1, (before.1, result.2))) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route ((WorldSpec n).query query : OracleComp (WorldSpec n) _) before.2

noncomputable def backend (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxNonce) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK) (M n KemSK ProviderState) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider nonces query).run before.1) before.2

def ctx : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (M n KemSK ProviderState) := fun query before => do
  let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query query
  pure (answer, (before.1, chargeCtx query answer before.2))

noncomputable def handler (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (M n KemSK ProviderState)
  | .inl query => backend setup codec route wire sign seed scalar candidate provider nonces query
  | .inr (.inl query) => world setup codec route query
  | .inr (.inr query) => ctx query

noncomputable def client (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (A × State n KemSK ProviderState) :=
  (simulateQ (handler setup codec route wire sign seed scalar candidate provider nonces) work).run before

/-- Every actual nonmaterial callback and masked material demand uses the same canonical World/cache under the constructed closure. Completed material cells occur only in the source-side embedding. -/
theorem backend_source (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (materials : Slot n → PqxdhDeploymentHiddenLayout.Material)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState)
    (worldBefore : PqxdhRecordLiftWorld.State n) (component : SourceState) (key : CtxKey) :
    (fun result => (result.1.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials result.1.2.1,
        (result.1.2.2, result.2.cache)))) <$>
      (simulateQ (sourceImpl true RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        ((backend setup codec route wire sign seed scalar candidate provider (fun slot => (materials slot).2) query).run
          (before, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase worldBefore))).run
        { component with cache := worldBefore.primitive.2 } =
    (fun result => (result.1.1, (result.1.2,
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2, result.2.primitive.2)))) <$>
      (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route)
        ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.actual setup wire sign seed scalar candidate provider query).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials before))).run worldBefore := by
  have compiled := congrArg (Functor.map (fun result => (result.1.1,
      (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.embed materials result.1.2, result.2))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client_source setup codec key
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode route
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider
        (fun slot => (materials slot).2) query).run before) worldBefore component)
  have actual := congrArg (fun work =>
    (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical codec) route) work).run worldBefore)
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.query_source setup wire sign seed scalar candidate provider materials query before)
  simp only [simulateQ_map, StateT.run_map] at actual
  have observed := congrArg (Functor.map (fun result => (result.1.1, (result.1.2,
    (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2, result.2.primitive.2))))) actual
  simp only [Functor.map_map, Prod.map_def, id_eq] at compiled observed
  simp only [backend, StateT.run, simulateQ_map, map_apply, Functor.map_map]
  exact compiled.symm.trans observed

/-- Saving and then interpreting the executable client retains every backend/World coordinate and the entire selected component. -/
theorem interpretation (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) (component : SourceState) (real : Bool) (key : CtxKey) :
    (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (sourceImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (client setup codec route wire sign seed scalar candidate provider nonces work before)).run component =
      (simulateQ (((sourceImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key).mapStateTBase
        (handler setup codec route wire sign seed scalar candidate provider nonces)).flattenStateT) work).run (before, component) := by
  have natural := congrArg (Functor.map (fun result => (result.1.1, (result.1.2, result.2))))
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      (sourceImpl real RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (handler setup codec route wire sign seed scalar candidate provider nonces) work before component)
  simpa only [client, Functor.map_map, Prod.mk.eta, id_map'] using natural

/-- Direct Stage coins increase the original effect ledger once. World-internal coins bypass this branch. -/
theorem stage_coin (coin : unifSpec.Domain) (answer : unifSpec.Range coin)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    (chargeCtx (.inl (.inl (.inl coin))) answer before).effects .coin = before.effects .coin + 1 := by
  simp only [chargeCtx, chargeRequest, charge, Function.update_self]

/-- A selected nonce rejection charges no commitment hash and leaves the source protocol World untouched. -/
theorem rejected_seal (input : CtxSealInput)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    chargeCtx (.inl (.inl (.inr (.inr input)))) none before = before := rfl

/-- A malformed raw target has no commitment lookup, independently of any hypothetical reply bytes. -/
theorem malformed_raw (raw : Pqxdh.Bytes) (answer : Option Pqxdh.Bytes)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n)
    (malformed : RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode raw = none) :
    chargeCtx (.inl (.inr raw)) answer before = before := by
  simp only [chargeCtx, chargeRequest, malformed, Option.isSome_none, Bool.false_eq_true, ite_false]

def initial (provider : ProviderState) : State n KemSK ProviderState :=
  (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.initial provider,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase PqxdhRecordLiftWorld.initial)

variable [primitive : AdapterSealPrimitive.Operations]

noncomputable def typedClient (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (selectedOwner selectedAccept : Nat) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (before : State n KemSK ProviderState) :
    OracleComp AdaptiveCtxDynamicKnownKeys.Spec
      ((A × RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) × State n KemSK ProviderState) :=
  client setup codec route wire sign seed scalar candidate provider nonces
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign
      selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder) work).run front) before

/-- The complete closed typed client cannot read the selected key from its auxiliary table. Its sole actual platform coordinate remains inside the frontend. -/
theorem typed_selected_cell (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (selectedOwner selectedAccept : Nat) (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (replacement : CtxKey) (placeholder : ratchet.RatchetMaterial)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (before : State n KemSK ProviderState) :
    typedClient setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
      (Function.update knownKeys selectedSlot replacement) placeholder work front before =
    typedClient setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder work front before := by
  unfold typedClient
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.program_selected_cell]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.interpretation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.interpretation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.stage_coin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.stage_coin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.rejected_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.rejected_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.malformed_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.malformed_raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typed_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.typed_selected_cell
