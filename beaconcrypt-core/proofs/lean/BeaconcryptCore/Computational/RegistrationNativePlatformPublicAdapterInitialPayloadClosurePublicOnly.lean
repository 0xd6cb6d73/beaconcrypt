-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure
/-! The actual masked backend and canonical World prefix use no selected-private initial-key operation. Their complete component nonce/seal/raw/private/replay history therefore survives, including all opaque provider, allocation and publication branches. Selected initial Build/Finish CTX seams remain separately charged. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot WorldSpec)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

/-- Every actual masked backend command uses only the public component surface, including its real material demand, KEM provider and publication code. -/
theorem backend_bound
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider nonces query).run before).IsQueryBoundP IsPrivate 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend, StateT.run,
    isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_bound setup codec route
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.handler setup wire sign seed scalar candidate provider nonces query).run before.1) before.2

/-- Every actual canonical World prefix has the same zero selected-private query bill. -/
theorem world_bound (query : (WorldSpec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world setup codec route query).run before).IsQueryBoundP IsPrivate 0 := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.world, StateT.run,
    isQueryBoundP_map_iff] using
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.client_bound setup codec route
      ((WorldSpec n).query query : OracleComp (WorldSpec n) _) before.2

/-- Every leaf of the unchanged frontend lowering, including public refusal of its excluded material command, uses only shared public effects. -/
theorem lower_query_bound (query : (RegistrationNativePlatformPublicFrontend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower query)).run before).IsQueryBoundP IsPrivate 0 := by
  cases query with
  | inl query =>
    rcases query with (message | (message | common) | kem) | record
    all_goals
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.original,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend,
        simulateQ_spec_query, simulateQ_pure, StateT.run_pure,
        RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler]
      first
      | exact backend_bound setup codec route wire sign seed scalar candidate provider nonces _ before
      | exact isQueryBoundP_pure _ _ 0
  | inr coin =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.world, PqxdhRecordLiftInterface.coinLift,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler]
    exact world_bound setup codec route (.inr (.inl (.inl coin))) before

/-- Adaptive original frontend programs retain this public-only bill without restricting the user's public command choices. -/
theorem lower_program_bound (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work)).run before).IsQueryBoundP IsPrivate 0 := by
  rw [← QueryImpl.simulateQ_compose]
  apply (isQueryBoundP_false work 0).simulateQ_run_of_step
  · intro query impossible
    exact impossible.elim
  · intro query _free previous
    exact lower_query_bound setup codec route wire sign seed scalar candidate provider nonces query previous

/-- Actual material preparation/demand and every other backend command retain the selected operational component history in both source modes. -/
theorem backend_frame (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (component : AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : ((RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) × AdaptiveCtxDynamicKnownKeys.SourceState)
    (supported : result ∈ support ((simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.backend setup codec route wire sign seed scalar candidate provider nonces query).run before)).run component)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.Keeps component result.2 :=
  RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program real decode crypto key _
    (backend_bound setup codec route wire sign seed scalar candidate provider nonces query before) component result supported

/-- Complete original-prefix continuations preserve nonce/seal/raw/private/dictionary and known histories, including every supported refusal or failure value. -/
theorem lower_program_frame (real : Bool) (decode : AdaptiveCtxReceive.RawDecoder) (crypto : Pqxdh.Crypto) (key : CtxRomAuth.CtxKey)
    (work : OracleComp (RegistrationNativePlatformPublicFrontend.Spec n KemSK) A)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (component : AdaptiveCtxDynamicKnownKeys.SourceState)
    (result : (A × RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) ×
      AdaptiveCtxDynamicKnownKeys.SourceState)
    (supported : result ∈ support ((simulateQ (AdaptiveCtxDynamicKnownKeys.sourceImpl real decode crypto key)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
        (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lower work)).run before)).run component)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.Keeps component result.2 :=
  RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnlyFrame.program real decode crypto key _
    (lower_program_bound setup codec route wire sign seed scalar candidate provider nonces work before) component result supported

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable [primitive : BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]
variable {P E : Type}

/-- The actual fallback frontend callback retains its full original platform computation while issuing no selected-private initial-key request. -/
theorem other_bound (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (BeaconcryptCore.Refinement.AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (BeaconcryptCore.Refinement.AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run front)).run before).IsQueryBoundP IsPrivate 0 := by
  have bill := lower_program_bound setup codec route wire sign seed scalar candidate provider nonces
    ((RegistrationNativePlatformPublicFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run front.1) before
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other, StateT.run,
    simulateQ_map, map_apply, isQueryBoundP_map_iff] using bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.world_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.world_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_query_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_query_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_program_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_program_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.other_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.other_bound
