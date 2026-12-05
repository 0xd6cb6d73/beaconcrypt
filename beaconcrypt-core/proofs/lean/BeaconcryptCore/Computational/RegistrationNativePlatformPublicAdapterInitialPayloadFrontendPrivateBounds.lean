-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicMaterialCaps
/-! Complete current frontend private initial-key charges follow the actual masked compiler. Initial Build and Finish have their own charge; ordinary World work, backend work and response preparation remain public-only. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicOnly (IsPrivate)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds (FinishPrivate)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce)

/-- Every actual response-preparation leaf, including scalar materialization and indexed KEM routing, uses only shared public effects. -/
theorem prefix_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix setup ownerScalar query)).run before).IsQueryBoundP IsPrivate 0 := by
  rcases query with ⟨message | ((message | common) | kem), excluded⟩
  · cases ownerScalar with
    | none =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_query_bound setup codec route wire sign seed scalar candidate provider nonces
        (.inl (.inl (.inl message))) before
    | some ownerScalar =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
      cases RegistrationNativeLocalMessage.materialize setup.joint setup.dh ownerScalar message with
      | none => exact isQueryBoundP_pure _ _ _
      | some message =>
        exact RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_query_bound setup codec route wire sign seed scalar candidate provider nonces
          (.inl (.inl (.inl message))) before
  · exact (excluded trivial).elim
  · exact RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_query_bound setup codec route wire sign seed scalar candidate provider nonces
      (.inl (.inl (.inr (.inl (.inr common))))) before
  · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.lowerPrefix]
    rw [← QueryImpl.simulateQ_compose]
    apply (isQueryBoundP_false (RegistrationNativeKemRouting.route false kem) 0).simulateQ_run_StateT_of_step
    intro request current
    exact RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.lower_query_bound setup codec route wire sign seed scalar candidate provider nonces
      (.inl (.inl (.inr (.inr request)))) current

/-- The actual Finish embedding retains selected-call charges; preparation and material demand add zero. -/
theorem finish_query (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar query)).run before).IsQueryBoundP IsPrivate
        (if FinishPrivate query then 1 else 0) := by
  cases query with
  | inl query => exact prefix_query setup codec route wire sign seed scalar candidate provider nonces ownerScalar query before
  | inr query =>
    cases query <;>
      simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding, FinishPrivate,
        RegistrationNativePlatformPublicAdapterInitialPayloadStageServerBounds.ServerPrivate] using
        RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.server_query setup codec route wire sign seed scalar candidate provider nonces _ before

/-- Every adaptive actual Finish continuation keeps the same private initial-key allowance under the complete saved closure. -/
theorem finish_program (ownerScalar : Option PqxdhJointGapDh.ScalarBytes)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) A)
    (budget : Nat) (bounded : work.IsQueryBoundP FinishPrivate budget)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finishEmbedding setup ownerScalar) work)).run before).IsQueryBoundP IsPrivate budget := by
  rw [← QueryImpl.simulateQ_compose]
  apply bounded.simulateQ_run_StateT_of_step
  intro query current
  exact finish_query setup codec route wire sign seed scalar candidate provider nonces ownerScalar query current

/-- One complete actual public Finish callback has at most one private initial-key call, retaining consumed owner lookup and all native application results. -/
theorem finish (mldsa : RegistrationNativeMldsa.Source) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (index : Nat) (packet : Option registration.ResponsePacket)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire mldsa selectedSlot knownKeys index packet).run front)).run before).IsQueryBoundP IsPrivate 1 := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish, StateT.run]
  cases present : front.1.1.beacons[index]? with
  | none => exact isQueryBoundP_pure _ _ _
  | some owner =>
    simp only [simulateQ_map, map_apply, isQueryBoundP_map_iff]
    exact finish_program setup codec route wire sign seed scalar candidate provider nonces owner.scalar _ 1
      (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinishBounds.finish setup wire selectedSlot knownKeys packet owner.view front.1.1.environment) before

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

/-- Every literal current callback is billed once exactly when it can execute an initial Build or Finish; all other callback classes consume zero private initial-key queries. -/
theorem handler (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query).run front)).run before).IsQueryBoundP IsPrivate
        (if RegistrationNativePublicCaps.IsMaterial query then 1 else 0) := by
  cases query with
  | inl coin =>
    exact RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.other_bound setup codec route wire sign seed scalar candidate provider nonces
      checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inl coin) front before
  | inr command => cases command with
    | build handle application =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureBounds.build setup codec route wire sign seed scalar candidate provider nonces
        mldsa view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application front before
    | finish owner packet => exact finish setup codec route wire sign seed scalar candidate provider nonces mldsa selectedSlot knownKeys owner packet front before
    | create _ _ _ | bundle _ | accept _ | hmac _ _ | hash _ | serverSend _ _ | serverRaw _ | beaconSend _ _ | beaconRaw _ _ =>
      exact RegistrationNativePlatformPublicAdapterInitialPayloadClosurePublicOnly.other_bound setup codec route wire sign seed scalar candidate provider nonces
        checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ front before

/-- The complete adaptive actual typed frontend and saved closure retain their Build-plus-Finish private initial-key allowance without a source-run equality premise. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (budget : Nat)
    (bounded : work.IsQueryBoundP RegistrationNativePublicCaps.IsMaterial budget)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work).run front)).run before).IsQueryBoundP IsPrivate budget := by
  let inner := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
  let close := RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate provider nonces
  let flat := (close.mapStateTBase inner).flattenStateT
  have steps : ∀ query state, ((flat query).run state).IsQueryBoundP IsPrivate
      (if RegistrationNativePublicCaps.IsMaterial query then 1 else 0) := by
    intro query state
    simpa only [flat, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
      handler setup codec route wire sign seed scalar candidate provider nonces checks mldsa selectedOwner selectedAccept publicPrekey view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query state.1 state.2
  have bill := bounded.simulateQ_run_StateT_of_step steps (front, before)
  have natural := OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT close inner work front before
  rw [natural]
  exact (isQueryBoundP_map_iff _ _ _).mpr bill

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.prefix_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.prefix_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.finish_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.finish_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.finish_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.finish_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPrivateBounds.program
