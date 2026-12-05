-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds
/-! The actual adaptive typed frontend preserves the joined source Slice cap in every selected sealing submission, including all Build and Finish failures. Backend/World work has no selected plaintext; no caller input-size or whole-run law is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextBase (Sized free_sized)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextStage (StageSized)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer (ServerSized)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish (FinishSized)
variable {n : Nat} {P E I KemSK ProviderState Reader Response A : Type} {base : OracleSpec I}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem true_queries {J X : Type} {spec : OracleSpec J} (work : OracleComp spec X) :
    work.AllQueriesSatisfy (fun _ => True) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih => exact ⟨trivial, ih⟩

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)


private theorem stage_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n).Domain)
    (fits : StageSized Usize.max query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.stage query)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.query setup codec route wire sign seed scalar candidate provider nonces]
  cases query with
  | inl effect =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      StateT.run, AllQueriesSatisfy, isQueryBound_map_iff] using
      free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldPublicOnly.effects_bound effect before.2)
  | inr query =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureExecution.stage,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.ctx, StateT.run, allQueriesSatisfy_query_bind_iff]
    exact ⟨fits, fun _ => by trivial⟩

private theorem server_query (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain)
    (fits : ServerSized Usize.max query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server query)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  cases query with
  | inl message =>
    simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.backend, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler, AllQueriesSatisfy] using
      free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.backend_bound setup codec route wire sign seed scalar candidate provider nonces (.inr message) before)
  | inr query => exact stage_query setup codec route wire sign seed scalar candidate provider nonces query fits before

private theorem server_program (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) A)
    (bounded : work.AllQueriesSatisfy (ServerSized Usize.max))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server work)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  rw [← QueryImpl.simulateQ_compose]
  apply RegistrationNativePlaintextPredicates.simulate_run_queries _ _ _ work bounded _ before
  intro query current fits
  exact server_query setup codec route wire sign seed scalar candidate provider nonces query fits current

private theorem finish_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain)
    (fits : FinishSized Usize.max query)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar query)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  cases query with
  | inl query =>
    exact free_sized _ Usize.max
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.prefix_query setup codec route wire sign seed scalar candidate provider nonces ownerScalar query before)
  | inr query =>
    cases query with
    | inl message => exact server_query setup codec route wire sign seed scalar candidate provider nonces (.inl message) trivial before
    | inr query => exact server_query setup codec route wire sign seed scalar candidate provider nonces (.inr query) fits before

private theorem finish_program (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) A)
    (bounded : work.AllQueriesSatisfy (FinishSized Usize.max))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar) work)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  rw [← QueryImpl.simulateQ_compose]
  apply RegistrationNativePlaintextPredicates.simulate_run_queries _ _ _ work bounded _ before
  intro query current fits
  exact finish_query setup codec route wire sign seed scalar candidate provider nonces ownerScalar query fits current

private theorem finish (mldsa : RegistrationNativeMldsa.Source) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire mldsa selectedSlot knownKeys index packet).run front)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run]
  cases present : front.1.1.beacons[index]? with
  | none => trivial
  | some owner =>
    simp only [simulateQ_map, map_apply, AllQueriesSatisfy, isQueryBound_map_iff]
    exact finish_program setup codec route wire sign seed scalar candidate provider nonces owner.scalar _
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFinish.finish setup wire selectedSlot knownKeys packet owner.view front.1.1.environment) before

variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other


private theorem build (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign view failure allocation reservePeer erased helper writer
        selectedSlot knownKeys placeholder handle application).run front)).run before).AllQueriesSatisfy (Sized Usize.max) :=
  server_program setup codec route wire sign seed scalar candidate provider nonces _
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextServer.native setup.source view failure allocation erased helper sign writer reservePeer
      selectedSlot knownKeys placeholder handle application front) before

private theorem handler (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run front)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  cases query with
  | inl coin =>
    exact free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.other_bound setup codec route wire sign seed scalar candidate provider nonces
      checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inl coin) front before)
  | inr command => cases command with
    | build handle application => exact build setup codec route wire sign seed scalar candidate provider nonces mldsa view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application front before
    | finish owner packet => exact finish setup codec route wire sign seed scalar candidate provider nonces mldsa selectedSlot knownKeys owner packet front before
    | create _ _ _ | bundle _ | accept _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ =>
      exact free_sized _ Usize.max (RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.other_bound setup codec route wire sign seed scalar candidate provider nonces
        checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ front before)

/-- The actual full adaptive typed frontend derives the selected plaintext cap from joined source Slices on every reply branch. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run front)).run before).AllQueriesSatisfy (Sized Usize.max) := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
  let close := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces
  let flat := (close.mapStateTBase inner).flattenStateT
  have steps : ∀ query state, ((flat query).run state).AllQueriesSatisfy (Sized Usize.max) := by
    intro query state
    simpa only [flat, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, AllQueriesSatisfy, isQueryBound_map_iff] using
      handler setup codec route wire sign seed scalar candidate provider nonces checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query state.1 state.2
  have sized := RegistrationNativePlaintextPredicates.simulate_run_queries flat (fun _ => True) (Sized Usize.max) work (true_queries work)
    (fun query state _ => steps query state) (front, before)
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT close inner work front before
  rw [natural]
  exact (isQueryBound_map_iff _ _ _ _ _).mpr sized

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSlotResourcesPlaintextFrontend.program
