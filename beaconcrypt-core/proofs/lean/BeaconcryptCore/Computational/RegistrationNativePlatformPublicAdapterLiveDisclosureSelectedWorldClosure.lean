-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped
/-! The literal current free frontend closes against the ongoing opaque record World. Masked backend, administrative work, both record roles and explicit CTX calls share this single World and component. The real platform and terminal frame reservation remain exclusively in the frontend; the World uses Unit and its derived successful internal reservation. The outer OptionT retains private state on stopping and does not turn a selected-component stop into an ordinary optional source failure. No selected key is an executable parameter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open PqxdhRecordLiftInterface (WorldSpec Slot EffectKind)
open RegistrationNativeHiddenInterpreter (Provider)
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding erase
variable {n : Nat} {I KemSK ProviderState Reader Response A : Type} {base : OracleSpec I}

abbrev State (n : Nat) (KemSK ProviderState : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.State n KemSK ProviderState ×
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n
abbrev M (n : Nat) (KemSK ProviderState A : Type) :=
  OptionT (StateT (State n KemSK ProviderState) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)) A

def charge (kind : EffectKind) (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n :=
  { before with effects := Function.update before.effects kind (before.effects kind + 1) }

def chargeRequest (decode : RawDecoder) (query : ReceiveSpec.Domain) (answer : ReceiveSpec.Range query)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n :=
  match query with
  | .inl (.inl _) => charge .coin before
  | .inl (.inr (.inl _)) => charge .hash before
  | .inl (.inr (.inr _)) => if answer.isSome then charge .hash before else before
  | .inr raw => if (decode raw).isSome then charge .hash before else before

def chargeCtx (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (answer : AdaptiveCtxDynamicKnownKeys.Spec.Range query)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n :=
  match query with
  | .inl request => chargeRequest RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode request answer before
  | .inr call => chargeRequest call.decode call.request answer before

noncomputable def world (source : FixedHkdfSha512NoSaltSource)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (WorldSpec n) (M n KemSK ProviderState) := fun query => OptionT.mk fun before =>
  (fun result => (result.1.1, (before.1, result.1.2))) <$>
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.retain
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.guarded
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldRecords.handler source
          (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit))
          prior parent target nonce next route read) query)).run.run before.2).run ())

noncomputable def backend (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK) (M n KemSK ProviderState) := fun query => do
  let before ← OptionT.lift get
  let result ← simulateQ (world setup.source prior parent target nonce next route read)
    ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider nonces query).run before.1)
  OptionT.lift (modify fun current => (result.2, current.2))
  pure result.1

def ctx : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (M n KemSK ProviderState) := fun query => OptionT.mk fun before => do
  let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query query
  pure (some answer, (before.1, chargeCtx query answer before.2))

noncomputable def handler (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (M n KemSK ProviderState)
  | .inl query => backend setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read query
  | .inr (.inl query) => world setup.source prior parent target nonce next route read query
  | .inr (.inr query) => ctx query

noncomputable def client (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : PqxdhFullSecretInputKdf.NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) A)
    (before : State n KemSK ProviderState) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec (Option A × State n KemSK ProviderState) :=
  ((simulateQ (handler setup wire sign seed scalar candidate provider nonces prior parent target nonce next route read) work).run).run before

/-- Stage accounting commutes with complete mathematical kernel interpretation; its executable update reads only public query/reply shape and counters. -/
theorem charge_source (key : RootOutput) (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain)
    (answer : AdaptiveCtxDynamicKnownKeys.Spec.Range query)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key (chargeCtx query answer before) =
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeCtx query answer
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key before) := by
  have request_source (decode : RawDecoder) (request : ReceiveSpec.Domain) (reply : ReceiveSpec.Range request) :
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key (chargeRequest decode request reply before) =
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest decode request reply
          (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key before) := by
    rcases request with (coin | bytes | input) | raw
    all_goals simp only [chargeRequest, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.chargeRequest]
    all_goals first | rfl | split <;> rfl
  cases query with
  | inl request => exact request_source _ request answer
  | inr call => exact request_source call.decode call.request answer

/-- The complete explicit CTX tree is retained and its actual reply charges exactly the same World; no selected key or hash-cache field is made available to this closure. -/
theorem ctx_run (query : AdaptiveCtxDynamicKnownKeys.Spec.Domain) (before : State n KemSK ProviderState) :
    (ctx query).run.run before = (do
      let answer ← AdaptiveCtxDynamicKnownKeys.Spec.query query
      pure (some answer, (before.1, chargeCtx query answer before.2))) := rfl

/-- A refused selected seal has no commitment hash to charge and leaves the entire opaque World unchanged. -/
theorem rejected_seal (input : CtxSealInput)
    (before : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.State n) :
    chargeCtx (.inl (.inl (.inr (.inr input)))) none before = before := rfl

/-- Administrative and record steps use a Unit-only internal reservation; the literal platform reservation is not executed a second time inside this World. -/
theorem internal_reservation (size : Nat) :
    RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit) size =
      (pure (.Ok ()) : StateT Unit ProbComp (core.result.Result Unit Unit)) := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.charge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.charge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.ctx_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.ctx_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.rejected_seal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.rejected_seal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.internal_reservation' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.internal_reservation
