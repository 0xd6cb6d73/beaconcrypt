-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic
/-! Ideal step frame of the initial-payload left-or-right proof: the flattened handler family, its state projection, the bad predicate, absorption and the per-query step for every non-material callback.

`family bit` is the actual attacker-phase stack of the per-slot initial-payload CTX client in the random-replay CTX semantics, flattened into one stateful `ProbComp` handler family over the public initial-payload interface: the marked network monitor with challenge bit `bit`, the native raw parser with its legacy ledger, the current typed frontend, the slot tracker over the masked backend and counter-free World closure, the one-key known-key reduction and the random-replay receive interpreter. Each layer is the literal definition used by `InitialPayloadCtxClient.compile` and `LorIdealRun.R`; `family_run` states that simulating an adaptive program with the flattened family is exactly the nested simulation.

`project` forgets the monitor's private application history (`IdealMonitorFrame.project`), the write-only legacy ledger, the completed applications stored in established Beacon phases (`IdealApplication.initialProject`) and every application byte recorded by the random receive history beyond its length and assigned-identifier prefix (`IdealHistory.project`). It keeps the public monitor, the whole frontend platform state otherwise, the masked backend, the World, the slot tracker and the known-key reduction state. The Server's pending application copies exist only inside one Build callback (actual writer completion removes them), so no persistent state component carries them. `bad s v` holds once the challenge was accepted, the tracker is idle and the tracker did not record slot `s`.

`absorb` shows that a bad projected state stays bad after every query of either family, including Build, Finish and the challenge: the accepted public target never disappears, no later challenge is accepted, so no private marker reaches the tracker, and an idle tracker records nothing (`SlotTracker` persistence). `congr_other` shows that every non-material query (coins and every command other than Build, Finish and the challenge) has exactly the same projected one-query law under both bits from any two states with the same projection, and `step_other` is its masked form, the per-query premise of `LorMaskedProjection.masked_projection_cross`. The proof composes the existing exact Codex frames (`IdealMonitorFrame.ordinary_source`, `IdealLedgerMarkedSource.query_source`, `IdealFrontendHandler.query_source`, `IdealPublic.query_source`) through the flattening (`LorIdealStepFrameStack.stack_congruent`), using the query-kind certificates of `LorIdealStepFrameSafe` to show that these callbacks reach the random receive interpreter only through coins and public hashes. Every statement is an exact equality, an equality in distribution or a support fact; no cryptographic assumption, loss term or execution premise is involved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe (NativeOther TypedOther CloseOther)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Allowed)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}

/-! ### Admissibility predicates of the layers -/

/-- Public initial-payload queries other than Build, Finish and the challenge. -/
def Other : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain → Prop
  | .inl (.inr (.build _ _)) => False
  | .inl (.inr (.finish _ _)) => False
  | .inr _ => False
  | _ => True

/-- Native-interface calls that are core commands other than Build and Finish. -/
def NativeCall : RegistrationNativeInterface.Query → Prop
  | .inl core => NativeOther core
  | .inr _ => False

/-- Monitor-interface calls that are native core commands other than Build and Finish. -/
def MarkedOther : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.Domain → Prop
  | .inl query => NativeCall query
  | .inr _ => False

/-- Parser-interface calls that are typed commands other than Build and Finish. -/
def TypedCall : RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed.Domain → Prop
  | .inl typed => TypedOther typed
  | .inr _ => False

/-- Tracker-interface calls that are non-material masked-backend calls or World calls. -/
def CloseCall : (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK).Domain → Prop
  | .inl query => CloseOther query
  | .inr _ => False

/-- Receive-interface requests other than a raw opening. -/
def ReceiveOther : ReceiveSpec.Domain → Prop
  | .inl _ => True
  | .inr _ => False

/-- Calls of any interface that are not a private marker. -/
def Unmarked {I J : Type} : I ⊕ J → Prop
  | .inl _ => True
  | .inr _ => False

/-! ### The flattened family -/

section Family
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
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder) (bit : Bool)

/-- The known-key reduction over the random-replay receive interpreter. -/
noncomputable def reduction : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec
    (StateT (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState) ProbComp) :=
  stack (AdaptiveCtxDynamicKnownKeys.reductionImpl setup.source.crypto) (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)

/-- The slot tracker over the actual masked backend and counter-free World closure, flattened over the reduction. -/
noncomputable def closure : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK)
    (StateT ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
      (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate
        provider nonces))
    (reduction setup decode)

/-- The marked current typed frontend, flattened over the closure. -/
noncomputable def frontend : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire source sign selectedOwner selectedAccept
        (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
        knownKeys placeholder))
    (closure setup codec route wire sign seed scalar candidate provider nonces decode)

/-- The marked native parser with its legacy ledger, flattened over the frontend. -/
noncomputable def ledger : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec
    (StateT (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire serverKeyId bounds)
    (frontend setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder decode)

/-- The flattened ideal handler family: the marked monitor with challenge bit `bit` over the parser, frontend, tracker, closure, known-key reduction and random-replay receive interpreter. -/
noncomputable def family : QueryImpl RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec
    (StateT (Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState))))) ProbComp) :=
  stack (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)
    (ledger setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds
      decode)

end Family

/-! ### Projection and bad predicate -/

/-- The projected state: forgotten monitor applications, legacy ledger, stored completed applications and receive plaintexts beyond `payloadView`. -/
abbrev View (n : Nat) (KemSK ProviderState : Type) (source : RegistrationNativeMldsa.Source) (P : Type) :=
  Monitor × (Unit × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
    ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
      (AdaptiveCtxDynamicKnownKeys.ReductionState × RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.State))))

/-- The state projection of the ideal step frame. -/
def project {source : RegistrationNativeMldsa.Source} :
    Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))) → View n KemSK ProviderState source P :=
  Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project
    (Prod.map (fun _ => ())
      (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject
        (Prod.map id (Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project))))

/-- Bad for slot `s`: the challenge was accepted, the tracker is idle and it did not record slot `s`. -/
def bad {source : RegistrationNativeMldsa.Source} (s : Slot n) (state : View n KemSK ProviderState source P) : Prop :=
  state.1.selected.isSome = true ∧ state.2.2.2.1.2.active = false ∧ state.2.2.2.1.2.selected ≠ some s

instance badDecidable {source : RegistrationNativeMldsa.Source} (s : Slot n) :
    DecidablePred (bad (n := n) (KemSK := KemSK) (ProviderState := ProviderState) (source := source) (P := P) s) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ### Layer facts -/

private theorem identity_layer {I J S : Type} {upper : OracleSpec.{0,0} I} {lower : OracleSpec.{0,0} J}
    (h : QueryImpl upper (StateT S (OracleComp lower))) (ok : I → Prop) (low : J → Prop)
    (safe : ∀ query, ok query → ∀ state, AllQueriesSatisfy ((h query).run state) low) : LayerCongruent h id ok low := by
  intro query admissible state state' same
  have equal : state = state' := same
  subst equal
  exact ⟨rfl, safe query admissible state⟩

/-- The random-replay receive interpreter is congruent for the application-erasing receive projection on every request other than a raw opening. -/
theorem receive_congruent (decode : RawDecoder) :
    Congruent (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project
      ReceiveOther := by
  intro query admissible before before' same
  have frame : ∀ state : ReceiveState,
      Prod.map (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.reply query)
          RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project <$>
        (PqxdhRecordLiftCtxRandom.randomReplayImpl decode query).run state =
      (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.handler decode
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.command query)).run
        (RegistrationNativePlatformPublicAdapterInitialPayloadIdealHistory.project state) := fun state =>
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.query_source decode query state
  rcases query with (coin | (hashQuery | input)) | bytes
  · exact (frame before).trans ((congrArg _ same).trans (frame before').symm)
  · exact (frame before).trans ((congrArg _ same).trans (frame before').symm)
  · exact (frame before).trans ((congrArg _ same).trans (frame before').symm)
  · exact admissible.elim

/-- The known-key reduction keeps its state and forwards coins, public hashes and selected seals as receive requests other than a raw opening. -/
theorem reduction_layer (crypto : Pqxdh.Crypto) :
    LayerCongruent (AdaptiveCtxDynamicKnownKeys.reductionImpl crypto) id Allowed ReceiveOther := by
  apply identity_layer
  rintro ((selected | raw) | known) admissible state
  · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) fun _ => trivial
  · exact admissible.elim
  · exact admissible.elim

/-- The slot tracker over the actual closure keeps its state and issues only coins and public hashes on every non-material masked-backend call and World call. -/
theorem closure_layer (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler
      (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec route wire sign seed scalar candidate
        provider nonces)) id CloseCall Allowed := by
  apply identity_layer
  rintro (query | active) admissible state
  · exact map_safe _ _ _ (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.closure_safe setup codec route wire
      sign seed scalar candidate provider nonces query admissible state.1)
  · exact admissible.elim

/-- The marked native parser forgets its write-only legacy ledger exactly and turns every native core command other than Build and Finish into typed commands other than Build and Finish. -/
theorem ledger_layer (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds)
      (fun _ => ()) MarkedOther TypedCall := by
  rintro ((core | secrecy) | active) admissible state state' same
  · have excluded : ¬ RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.IsSecrecy (.inl (.inl core)) := by
      simp [RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedQueries.IsSecrecy]
    have frame := fun before => RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarkedSource.query_source crypto wire
      serverKeyId bounds (.inl (.inl core)) before excluded
    refine ⟨?_, ?_⟩
    · have expand : ∀ before, Prod.map id (fun _ => ()) <$>
          (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds (.inl (.inl core))).run
            before =
          (fun value => (value, ())) <$> (Prod.fst <$>
            (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds (.inl (.inl core))).run
              before) := by
        intro before
        rw [Functor.map_map]
        rfl
      rw [expand, expand, frame state, frame state']
    · show AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
        ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original crypto wire serverKeyId bounds (.inl core)).run state))
        TypedCall
      apply simulate_safe _ TypedOther TypedCall (fun typed other =>
        (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed) (.inl typed)
          TypedCall).mpr other)
      rw [← map_safe_iff Prod.fst, RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core crypto wire
        serverKeyId bounds core state, map_safe_iff]
      exact RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.adapter_safe wire core admissible
  · exact admissible.elim
  · exact admissible.elim

section Frontend
variable [primitive : AdapterSealPrimitive.Operations]

/-- The marked current typed frontend is congruent for forgetting stored completed applications on every non-Build, non-Finish typed callback, and reaches the closure only through non-material masked-backend calls and World calls. -/
theorem frontend_layer (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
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
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject TypedCall CloseCall := by
  rintro (query | active) admissible state state' same
  · refine ⟨?_, ?_⟩
    · show Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
          simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
            ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) (KemSK := KemSK) setup checks wire source
              sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased
              helper writer selectedSlot knownKeys placeholder query).run state) =
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject <$>
          simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.forward
            ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler (n := n) (KemSK := KemSK) setup checks wire source
              sign selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased
              helper writer selectedSlot knownKeys placeholder query).run state')
      rw [← simulateQ_map, ← simulateQ_map,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.query_source setup checks wire source sign
          selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper
          writer selectedSlot knownKeys placeholder query state,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealFrontendHandler.query_source setup checks wire source sign
          selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper
          writer selectedSlot knownKeys placeholder query state', same]
    · exact simulate_safe _ CloseOther CloseCall (fun closeQuery other =>
        (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK)
          (.inl closeQuery) CloseCall).mpr other) _
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameSafe.other_safe setup checks wire source sign
          selectedOwner selectedAccept publicPrekey view failure allocation reserveRegistration reservePeer reserveFrame erased helper
          writer selectedSlot knownKeys placeholder query admissible state)
  · exact admissible.elim

end Frontend

/-- Every non-finishing ordinary monitor callback is one native network call followed by the public monitor record. -/
private theorem ordinary_other (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Monitor) (notFinish : ∀ owner bytes, query ≠ .inr (.finish owner bytes)) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before =
      (fun reply => (reply, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary query reply before)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network query := by
  rcases query with coin | command
  · rfl
  · cases command <;> first | rfl | exact absurd rfl (notFinish _ _)

/-- Every ordinary monitor callback keeps the accepted public target. -/
private theorem ordinary_selected (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Monitor) :
    ∀ result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before),
      result.2.selected = before.selected := by
  intro result member
  by_cases finished : ∃ owner bytes, query = .inr (.finish owner bytes)
  · obtain ⟨owner, bytes, rfl⟩ := finished
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.finish] at member
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at member
    obtain ⟨application, -, rfl⟩ := member
    rfl
  · rw [ordinary_other query before (fun owner bytes equal => finished ⟨owner, bytes, equal⟩), support_map] at member
    obtain ⟨reply, -, rfl⟩ := member
    rfl

private theorem native_other (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (other : Other (.inl query)) :
    NativeCall (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.nativeQuery query) := by
  rcases query with coin | command
  · trivial
  · cases command <;> trivial

/-- The marked monitor is congruent for forgetting its private application history on every non-material public query, and issues only native core commands other than Build and Finish. -/
theorem monitor_layer (bit : Bool) :
    LayerCongruent (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project Other MarkedOther := by
  rintro (query | challenge) admissible state state' same
  · refine ⟨?_, ?_⟩
    · show Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
          simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
            ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run state) =
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project <$>
          simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
            ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run state')
      rw [← simulateQ_map, ← simulateQ_map,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.ordinary_source query state,
        RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.ordinary_source query state', same]
    · show AllQueriesSatisfy (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
        ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run state)) MarkedOther
      apply simulate_safe _ NativeCall MarkedOther (fun native other =>
        (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec) (.inl native)
          MarkedOther).mpr other)
      rw [ordinary_other query state (fun owner bytes equal => by subst equal; exact admissible)]
      exact map_safe _ _ _ (map_safe _ _ _ ((allQueriesSatisfy_query_iff _ _).mpr (native_other query admissible)))
  · exact admissible.elim

/-! ### Absorption layers -/

private theorem trivial_preserves {J T : Type} {lower : OracleSpec.{0,0} J} (g : QueryImpl lower (StateT T ProbComp))
    (ok : J → Prop) : Preserves g (fun _ => True) ok := fun _ _ _ _ _ _ => trivial

private theorem trivial_layer {I J S : Type} {upper : OracleSpec.{0,0} I} {lower : OracleSpec.{0,0} J}
    (h : QueryImpl upper (StateT S (OracleComp lower))) (ok : I → Prop) (low : J → Prop)
    (safe : ∀ query, ok query → ∀ state, AllQueriesSatisfy ((h query).run state) low) :
    LayerPreserves h (fun _ => True) ok low := fun query admissible state _ => ⟨safe query admissible state, fun _ _ => trivial⟩

/-- An idle tracker records nothing, whatever the callback reply. -/
theorem annotate_idle {KemSK : Type} (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain)
    (answer : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query) (before : Tracker n)
    (idle : before.active = false) : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.annotate query answer before = before := by
  rcases query with (nonmaterial | demand) | rest
  · rfl
  · show RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture answer before = before
    unfold RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.capture
    cases before.selected with
    | some slot => rfl
    | none => simp only [idle, Bool.false_eq_true, ite_false]
  · rfl

/-- Unmarked callbacks leave an idle tracker unchanged, over every lower closure. -/
theorem tracker_preserves {S T : Type} {lower : OracleSpec.{0,0} T}
    (close : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK) (StateT S (OracleComp lower)))
    (s : Slot n) :
    LayerPreserves (RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler close)
      (fun state => state.2.active = false ∧ state.2.selected ≠ some s) Unmarked (fun _ => True) := by
  rintro (query | active) admissible state ⟨idle, missed⟩
  · refine ⟨true_safe _, ?_⟩
    intro result member
    simp only [RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.handler, StateT.run, support_map,
      Set.mem_image] at member
    obtain ⟨inner, -, rfl⟩ := member
    rw [annotate_idle query inner.1 state.2 idle]
    exact ⟨idle, missed⟩
  · exact admissible.elim

/-- The marked frontend forwards unmarked typed callbacks as unmarked closure calls. -/
theorem frontend_preserves {S : Type}
    (front : QueryImpl RegistrationNativeRawAdapter.TypedSpec
      (StateT S (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)))) :
    LayerPreserves (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.handler front) (fun _ => True) Unmarked
      Unmarked := by
  apply trivial_layer
  rintro (query | active) admissible state
  · exact simulate_safe _ (fun _ => True) Unmarked (fun closeQuery _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Spec n KemSK)
        (.inl closeQuery) Unmarked).mpr trivial) _ (true_safe _)
  · exact admissible.elim

/-- The marked parser forwards unmarked native calls as unmarked typed callbacks. -/
theorem ledger_preserves (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) :
    LayerPreserves (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler crypto wire serverKeyId bounds)
      (fun _ => True) Unmarked Unmarked := by
  apply trivial_layer
  rintro (query | active) admissible state
  · exact simulate_safe _ (fun _ => True) Unmarked (fun typed _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.Typed) (.inl typed)
        Unmarked).mpr trivial) _ (true_safe _)
  · exact admissible.elim

/-- After an accepted challenge, every monitor query keeps the accepted target and sends no private marker. -/
theorem monitor_preserves (bit : Bool) :
    LayerPreserves (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit)
      (fun monitor => monitor.selected.isSome = true) (fun _ => True) Unmarked := by
  rintro (query | ⟨session, left, right⟩) - before chosen
  · refine ⟨simulate_safe _ (fun _ => True) Unmarked (fun native _ =>
      (allQueriesSatisfy_query_iff (spec := RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec) (.inl native)
        Unmarked).mpr trivial) _ (true_safe _), ?_⟩
    intro result member
    have kept := ordinary_selected query before result (simulate_support _ _ member)
    simp only [kept]
    exact chosen
  · have refused : ¬ ((!before.selected.isSome) = true ∧
        RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right) := by
      rw [chosen]
      exact fun held => absurd held.1 (by decide)
    have run : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit (.inr (.build session left right))).run before =
        pure (none, { before with transcript := before.transcript ++
          [RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none] }) := by
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler,
        RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.challenge, StateT.run, ite_eq_right refused]
    rw [run]
    refine ⟨trivial, ?_⟩
    intro result member
    simp only [support_pure, Set.mem_singleton_iff] at member
    subst member
    exact chosen

/-! ### The ideal step frame -/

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

/-- Exact congruence of the whole flattened family for the ideal projection on every non-material public query. -/
theorem family_congruent (bit : Bool) :
    Congruent (family setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
      bounds decode bit) project Other :=
  stack_congruent (monitor_layer bit)
    (stack_congruent (ledger_layer setup.source.crypto wire serverKeyId bounds)
      (stack_congruent (frontend_layer setup checks wire source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder)
        (stack_congruent (closure_layer setup codec route wire sign seed scalar candidate provider nonces)
          (stack_congruent (reduction_layer setup.source.crypto) (receive_congruent decode)))))

/-- Every non-material public query has exactly the same projected one-query law under both challenge bits, from any two states with the same projection. -/
theorem congr_other (bit bit' : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (other : Other query)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))))
    (same : project state = project state') :
    Prod.map id project <$> (family setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys
      placeholder serverKeyId bounds decode bit query).run state =
    Prod.map id project <$> (family setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys
      placeholder serverKeyId bounds decode bit' query).run state' := by
  rcases query with ordinary | challenge
  · exact family_congruent setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder
      serverKeyId bounds decode bit (.inl ordinary) other state state' same
  · exact other.elim

/-- The masked per-query step of `LorMaskedProjection.masked_projection_cross` for every non-material public query, for any slot `s`, both bits and any two states with the same projection. -/
theorem step_other (s : Slot n) (bit bit' : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (other : Other query)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))))
    (same : project state = project state') :
    maskOut (bad s) <$> Prod.map id project <$> (family setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
      knownKeys placeholder serverKeyId bounds decode bit query).run state =ᵈ
    maskOut (bad s) <$> Prod.map id project <$> (family setup checks codec route wire source sign seed scalar candidate provider nonces
      selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
      knownKeys placeholder serverKeyId bounds decode bit' query).run state' := by
  rw [congr_other setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
    failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
    bounds decode bit bit' query other state state' same]

/-- Absorption: a bad projected state stays bad after every query of either family, including Build, Finish and the challenge. -/
theorem absorb (s : Slot n) (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (state : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState × Tracker n) ×
        (AdaptiveCtxDynamicKnownKeys.ReductionState × ReceiveState)))))
    (start : bad s (project state)) :
    ∀ result ∈ support ((family setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner
      selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys
      placeholder serverKeyId bounds decode bit query).run state), bad s (project result.2) := by
  have chain := stack_preserves (monitor_preserves bit)
    (stack_preserves (ledger_preserves setup.source.crypto wire serverKeyId bounds)
      (stack_preserves (frontend_preserves (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire
          source sign selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer
          reserveFrame erased helper writer selectedSlot knownKeys placeholder))
        (stack_preserves (tracker_preserves (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.handler setup codec
            route wire sign seed scalar candidate provider nonces) s)
          (stack_preserves (trivial_layer (AdaptiveCtxDynamicKnownKeys.reductionImpl setup.source.crypto) (fun _ => True) (fun _ => True)
              (fun _ _ _ => true_safe _))
            (trivial_preserves (PqxdhRecordLiftCtxRandom.randomReplayImpl decode) (fun _ => True))))))
  obtain ⟨chosen, idle, missed⟩ := start
  intro result member
  obtain ⟨chosen', -, -, ⟨idle', missed'⟩, -⟩ :=
    chain query trivial state ⟨chosen, trivial, trivial, ⟨idle, missed⟩, trivial, trivial⟩ result member
  exact ⟨chosen', idle', missed'⟩

/-- Simulating an adaptive program with the flattened family from the attacker-phase start state is exactly the random-replay run of the known-key reduction of the actual tracked initial-payload CTX client, reassociated. -/
theorem family_run {A : Type} (bit : Bool) (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : Monitor) (frontBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (closeBefore : RegistrationNativePlatformPublicAdapterInitialPayloadFrontendClosure.State n KemSK ProviderState)
    (tracker : Tracker n) (known : AdaptiveCtxDynamicKnownKeys.ReductionState) (history : ReceiveState) :
    (simulateQ (family setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId
      bounds decode bit) work).run (monitor, (RegistrationNativeLedger.empty, (frontBefore, ((closeBefore, tracker), (known, history))))) =
    (fun result => (result.1.1.1.1.1.1, (result.1.1.1.1.1.2, (result.1.1.1.1.2, (result.1.1.1.2, (result.1.1.2, (result.1.2, result.2))))))) <$>
      (simulateQ (PqxdhRecordLiftCtxRandom.randomReplayImpl decode)
        (AdaptiveCtxDynamicKnownKeys.wrapped setup.source.crypto
          (RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile setup checks codec route wire source sign seed scalar
            candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame erased
            helper writer selectedSlot knownKeys placeholder serverKeyId bounds bit work monitor frontBefore closeBefore tracker) known)).run
        history := by
  unfold family ledger frontend closure reduction
  rw [stack_run, stack_run, stack_run, stack_run, stack_run]
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadCtxClient.compile,
    RegistrationNativePlatformPublicAdapterInitialPayloadTrackedClient.compile,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedFrontend.compile,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.compile,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile, AdaptiveCtxDynamicKnownKeys.wrapped, Functor.map_map]

end Steps

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.Other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.Other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.NativeCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.NativeCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.MarkedOther' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.MarkedOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.TypedCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.TypedCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.CloseCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.CloseCall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ReceiveOther' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ReceiveOther

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.Unmarked' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.Unmarked

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.View' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.View

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.badDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.badDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.receive_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.receive_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.reduction_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.closure_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.monitor_layer' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.monitor_layer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.annotate_idle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.annotate_idle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.tracker_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.tracker_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.monitor_preserves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.monitor_preserves

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.congr_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.congr_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.step_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.step_other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.absorb

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family_run
