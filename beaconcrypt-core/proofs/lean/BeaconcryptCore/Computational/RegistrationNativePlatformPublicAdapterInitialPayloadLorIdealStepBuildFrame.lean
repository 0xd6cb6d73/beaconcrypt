-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler
/-! Build congruence of the ideal step frame of the initial-payload left-or-right proof.

The flattened ideal handler family `LorIdealStepFrame.family bit` is shown to be exactly congruent for the ideal projection `LorIdealStepFrame.project` on every Build query: an ordinary Build and the challenge (with the bit fixed). From any two full states with the same projection, the projected one-query law is the same.

The proof composes one layer fact per layer through `LorIdealStepFrameStack.stack_congruent`, exactly as `LorIdealStepFrame.family_congruent` does for the non-material queries. The monitor handles an ordinary Build or the challenge from its public fields only (the challenge's private markers and native Build operands do not read the forgotten application history). The marked native parser forgets its legacy ledger exactly. The current typed frontend's Build callback reads and writes only the Server, receipt, platform and stop coordinates and never the Beacon owners, so it commutes with forgetting the completed applications stored in established Beacon phases. Below the frontend, the Build callback issues only masked-backend calls (including the material demand), World calls and one-key CTX requests that are coins, public hashes or selected seals (`IdealRecordCompiler.Allowed`). This is proved from the literal Server compiler leaves: the pin, owned transcript hash and reservation leaves are lowered restricted effects, the occupancy leaf is a World effect, and the accepted service is the material demand followed by the known, other-hidden or selected source stage. The slot tracker and closure keep their state, the known-key reduction and random-replay receive interpreter are the layer facts of `LorIdealStepFrame`.

Every statement is an exact equality or a query-kind certificate. No cryptographic assumption, loss term or execution premise is involved. The bit-dependent comparison of the challenge is the subject of the later Build step modules. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Allowed)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

/-! ### Admissibility predicates of the Build layers -/

/-- Public initial-payload queries that are a Build: an ordinary Build or the challenge. -/
def BuildQuery : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain → Prop
  | .inl (.inr (.build _ _)) => True
  | .inr _ => True
  | _ => False

/-- Native-interface calls that are a native core Build command. -/
def NativeBuild : RegistrationNativeInterface.Query → Prop
  | .inl (.inr (.build _ _)) => True
  | _ => False

/-- Monitor-interface calls that are a native Build command or a private marker. -/
def MarkedBuild : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.Domain → Prop
  | .inl query => NativeBuild query
  | .inr _ => True

/-- Typed commands that are a typed Build. -/
def TypedBuildCall : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.build _ _) => True
  | _ => False

/-- Parser-interface calls that are a typed Build or a private marker. -/
def TypedBuild : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain → Prop
  | .inl query => TypedBuildCall query
  | .inr _ => True

/-- Closure calls of a Build callback: any masked-backend call, any World call, or an accepted one-key CTX request. -/
def CloseBuild : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr query) => Allowed query

/-- Tracker-interface calls of a Build callback: an accepted closure call or a private marker. -/
def TrackBuild : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain → Prop
  | .inl query => CloseBuild query
  | .inr _ => True

/-- Calls of the masked Server compiler: any material demand, or an accepted stage effect. -/
def ServerBuild : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain → Prop
  | .inl _ => True
  | .inr query => RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed query

/-! ### Query-kind certificates of the Build callback -/

private theorem lift_stage_safe {S X : Type}
    (work : StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n)) X) (before : S)
    (safe : AllQueriesSatisfy (work.run before) RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage work).run before) ServerBuild :=
  simulate_safe _ RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed ServerBuild
    (fun query allowed => (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n)
      (.inr query) ServerBuild).mpr allowed) _ safe

section Server
variable [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (reserve : StateT P ProbComp Bool)
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- Every source stage branch selected by a material choice issues only accepted stage effects. -/
theorem branch_safe (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (choice : RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice.Choice n)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch source view failure allocation erased
      helper sign writer selectedSlot knownKeys control initial placeholder choice).run before)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.Allowed := by
  cases choice with
  | known output =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, StateT.run_map]
    exact map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe _ before)
  | hidden reference =>
    by_cases chosen : reference.slot.val = selectedSlot
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_left chosen]
      exact RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.selected_safe source allocation helper sign writer
        control initial reference placeholder before
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.branch, ite_eq_right chosen, StateT.run_map]
      exact map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe _ before)

/-- Every leaf of the literal masked Server compiler issues only material demands and accepted stage effects, from every state. -/
theorem target_safe (query : RegistrationNativePlatformServerFrontendProgram.Request)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P × Bool) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) source view failure allocation
      erased helper sign writer reserve selectedSlot knownKeys placeholder query).run before) ServerBuild := by
  cases query with
  | adHash pending =>
    exact lift_stage_safe _ before
      (map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe _ before.1))
  | pin current =>
    exact lift_stage_safe _ before
      (map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe _ before.1))
  | reserve =>
    exact lift_stage_safe _ before
      (map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler.lower_safe _ before.1))
  | present keyId =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_lift]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => trivial
  | service control initial message =>
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target, StateT.run_bind, StateT.run_lift, bind_assoc,
      pure_bind]
    refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun choice => ?_
    cases choice with
    | none => trivial
    | some choice =>
      exact lift_stage_safe _ before (map_safe _ _ _ (branch_safe source view failure allocation erased helper sign writer selectedSlot
        knownKeys placeholder control initial choice before.1))

/-- The literal masked Server Build program issues only material demands and accepted stage effects. -/
theorem native_safe {mldsa : RegistrationNativeMldsa.Source} (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicFrontend.State mldsa P × Bool) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native (n := n) source view failure allocation
      erased helper sign writer reserve selectedSlot knownKeys placeholder handle application).run before) ServerBuild :=
  map_safe _ _ _ (simulate_run_safe _ (fun _ => True) ServerBuild
    (fun query _ state => target_safe source view failure allocation erased helper sign writer reserve selectedSlot knownKeys placeholder
      query state) _ (true_safe _) _)

end Server

/-- The frontend's Server embedding sends material demands to the masked backend, stage World effects to the World and accepted stage CTX requests to the one-key interface. -/
theorem server_safe (query : (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n).Domain) (accepted : ServerBuild query) :
    AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.server (KemSK := KemSK) query) CloseBuild := by
  rcases query with message | (effect | ctxQuery)
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) _ CloseBuild).mpr
      trivial
  · exact simulate_safe _ (fun _ => True) CloseBuild (fun worldQuery _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
        (.inr (.inl worldQuery)) CloseBuild).mpr trivial) _ (true_safe _)
  · exact (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
      (.inr (.inr ctxQuery)) CloseBuild).mpr accepted

section Frontend
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)

/-- The literal frontend Build callback reaches its closure only through masked-backend calls, World calls and accepted one-key CTX requests. -/
theorem build_safe (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) setup source sign view failure allocation
      reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run before) (CloseBuild (KemSK := KemSK)) :=
  simulate_safe _ ServerBuild CloseBuild server_safe _
    (native_safe setup.source view failure allocation erased helper sign writer reservePeer selectedSlot knownKeys placeholder handle
      application before)

omit primitive in
private theorem owner_idem (before : RegistrationNativePublicOwners.Owner source) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.owner
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.owner before) =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.owner before := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.owner,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.selected,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.phase_idem]

/-- The literal frontend Build callback never reads the completed applications stored in Beacon phases and keeps the Beacon owners: forgetting them before or after the callback gives the same projected law. -/
theorem build_frame (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) (KemSK := KemSK) setup source sign view failure
          allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run before =
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) (KemSK := KemSK) setup source sign view failure
          allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject before) := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native, StateT.run, simulateQ_map, Functor.map_map]
  congr 1
  funext result
  simp only [Prod.map, id_eq, RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.project,
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.frontend, List.map_map, Function.comp_def, owner_idem]

end Frontend

/-! ### Build layer facts -/

private theorem identity_layer {I J S : Type} {upper : OracleSpec.{0,0} I} {lower : OracleSpec.{0,0} J}
    (h : QueryImpl upper (StateT S (OracleComp lower))) (ok : I → Prop) (low : J → Prop)
    (safe : ∀ query, ok query → ∀ state, AllQueriesSatisfy ((h query).run state) low) : LayerCongruent h id ok low := by
  intro query admissible state state' same
  have equal : state = state' := same
  subst equal
  exact ⟨rfl, safe query admissible state⟩

/-- The slot tracker over the actual closure keeps its state and issues only coins, public hashes and selected seals on every Build closure call and marker. -/
theorem closure_build_layer (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate
        provider nonces)) id TrackBuild Allowed := by
  apply identity_layer
  rintro (query | active) admissible state
  · apply map_safe
    rcases query with backendQuery | (worldQuery | ctxQuery)
    · exact map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.client_safe setup codec route _
        state.1.2)
    · exact map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.client_safe setup codec route _
        state.1.2)
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr admissible) fun _ => trivial
  · trivial

/-- The adapter turns a native Build into exactly one typed Build. -/
private theorem adapter_build_safe (wire : RegistrationNativeWire.Wire) (session : Nat) (payload : Option Pqxdh.Bytes) :
    AllQueriesSatisfy (RegistrationNativeRawAdapter.adapter wire (.inr (.build session payload))) TypedBuildCall :=
  map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr trivial)

/-- The marked native parser forgets its write-only legacy ledger exactly on a native Build and a marker, and turns a native Build into a typed Build. -/
theorem ledger_build_layer (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds)
      (fun _ => ()) MarkedBuild TypedBuild := by
  rintro ((core | secrecy) | active) admissible state state' same
  · rcases core with coin | command
    · exact admissible.elim
    · cases command with
      | build session payload =>
        have excluded : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.IsSecrecy
            (.inl (.inl (.inr (.build session payload)))) := by
          simp [RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.IsSecrecy]
        have frame := fun before => RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.query_source crypto wire
          serverKeyId bounds (.inl (.inl (.inr (.build session payload)))) before excluded
        refine ⟨?_, ?_⟩
        · have expand : ∀ before, Prod.map id (fun _ => ()) <$>
              (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds
                (.inl (.inl (.inr (.build session payload))))).run before =
              (fun value => (value, ())) <$> (Prod.fst <$>
                (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds
                  (.inl (.inl (.inr (.build session payload))))).run before) := by
            intro before
            rw [Functor.map_map]
            rfl
          rw [expand, expand, frame state, frame state']
        · show AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
            ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original crypto wire serverKeyId bounds
              (.inl (.inr (.build session payload)))).run state)) TypedBuild
          apply simulate_safe _ TypedBuildCall TypedBuild (fun typed call =>
            (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed) (.inl typed)
              TypedBuild).mpr call)
          rw [← map_safe_iff Prod.fst, RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core crypto wire
            serverKeyId bounds (.inr (.build session payload)) state, map_safe_iff]
          exact adapter_build_safe wire session payload
      | _ => exact admissible.elim
  · exact admissible.elim
  · refine ⟨?_, ?_⟩
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler, StateT.run, map_bind, map_pure, Prod.map, id_eq]
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => trivial

section FrontendLayer
variable [primitive : AdapterSealPrimitive.Operations]

/-- The marked current typed frontend is congruent for forgetting stored completed applications on a typed Build and a marker, and reaches the tracker only through Build closure calls and markers. -/
theorem frontend_build_layer (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler (n := n) (KemSK := KemSK)
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept
        publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys
        placeholder))
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject TypedBuild TrackBuild := by
  rintro (query | active) admissible state state' same
  · rcases query with coin | command
    · exact admissible.elim
    · cases command with
      | build handle application =>
        refine ⟨?_, ?_⟩
        · show Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
              simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
                ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) (KemSK := KemSK) setup source sign view
                  failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run state) =
            Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
              simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
                ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build (n := n) (KemSK := KemSK) setup source sign view
                  failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application).run state')
          rw [← simulateQ_map, ← simulateQ_map,
            build_frame setup source sign view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder
              handle application state,
            build_frame setup source sign view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder
              handle application state', same]
        · exact simulate_safe _ CloseBuild TrackBuild (fun closeQuery call =>
            (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK)
              (.inl closeQuery) TrackBuild).mpr call) _
            (build_safe setup source sign view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder
              handle application state)
      | _ => exact admissible.elim
  · refine ⟨?_, ?_⟩
    · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler, StateT.run, map_bind, map_pure, Prod.map,
        id_eq, same]
    · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => trivial

end FrontendLayer

/-- The accepted or refused challenge reads only the public monitor fields. -/
theorem challenge_frame (bit : Bool) (session : Nat) (left right : Slice U8) (before : Monitor) :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run before =
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project before) := by
  by_cases accepted : (!before.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
  · have accepted' : (!(RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project before).selected.isSome ∧
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) := accepted
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_left accepted,
      ite_eq_left accepted', map_bind, map_pure]
    rfl
  · have refused' : ¬ (!(RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project before).selected.isSome ∧
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) := accepted
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_right accepted,
      ite_eq_right refused', map_pure]
    rfl

/-- The marked monitor is congruent for forgetting its private application history on an ordinary Build and on the challenge, and issues only native Build commands and private markers. -/
theorem monitor_build_layer (bit : Bool) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project BuildQuery MarkedBuild := by
  rintro (query | ⟨session, left, right⟩) admissible state state' same
  · rcases query with coin | command
    · exact admissible.elim
    · cases command with
      | build session payload =>
        refine ⟨?_, ?_⟩
        · show Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
              simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
                ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary (.inr (.build session payload))).run state) =
            Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
              simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
                ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary (.inr (.build session payload))).run state')
          rw [← simulateQ_map, ← simulateQ_map,
            RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.ordinary_source _ state,
            RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.ordinary_source _ state', same]
        · show AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
            ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary (.inr (.build session payload))).run state))
            MarkedBuild
          apply simulate_safe _ NativeBuild MarkedBuild (fun native call =>
            (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec) (.inl native)
              MarkedBuild).mpr call)
          exact map_safe _ _ _ (map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr trivial))
      | _ => exact admissible.elim
  · refine ⟨?_, ?_⟩
    · show Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run state =
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run state'
      rw [challenge_frame, challenge_frame bit session left right state', same]
    · show AllQueriesSatisfy ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge bit session left right).run state)
        MarkedBuild
      unfold RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge
      simp only [StateT.run]
      split
      · refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => ?_
        refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => ?_
        exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => trivial
      · trivial

/-! ### Build congruence of the flattened family -/

section Steps
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (codec : Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState)
    (nonces : Slot n → CtxRomAuth.CtxNonce) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)

/-- Exact congruence of the whole flattened family for the ideal projection on every Build query, for each fixed bit. -/
theorem build_congruent (bit : Bool) :
    Congruent (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family setup checks codec route wire source sign seed
      scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode bit)
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project BuildQuery :=
  stack_congruent (monitor_build_layer bit)
    (stack_congruent (ledger_build_layer setup.source.crypto wire serverKeyId bounds)
      (stack_congruent (frontend_build_layer setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view
        failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
        (stack_congruent (closure_build_layer setup codec route wire sign seed scalar candidate provider nonces)
          (stack_congruent (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction_layer setup.source.crypto)
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.receive_congruent decode)))))

end Steps

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.BuildQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.BuildQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.NativeBuild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.NativeBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.MarkedBuild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.MarkedBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.TypedBuildCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.TypedBuildCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.TypedBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.TypedBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.CloseBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.CloseBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.TrackBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.TrackBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.ServerBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.ServerBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.branch_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.branch_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.target_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.target_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.native_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.native_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.server_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.server_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.closure_build_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.closure_build_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.ledger_build_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.ledger_build_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.frontend_build_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.frontend_build_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.challenge_frame' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.challenge_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.monitor_build_layer' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.monitor_build_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.build_congruent
