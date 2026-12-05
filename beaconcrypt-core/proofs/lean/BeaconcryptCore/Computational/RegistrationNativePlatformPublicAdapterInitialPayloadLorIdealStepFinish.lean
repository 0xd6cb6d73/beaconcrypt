-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow
/-! Ideal step for Finish of the initial-payload left-or-right proof.

This module proves the per-query premise of `LorMaskedProjection.masked_projection_cross` for every ordinary Finish query of the flattened ideal family `LorIdealStepFrame.family`, with the projection `LorIdealStepFrame.project` and the bad predicate `LorIdealStepFrame.bad s`, in the random-replay semantics. The query carries any owner index and any response bytes, so honest, modified, replayed and other-owner (or absent-owner) Finish are all instances.

A Finish never reads the challenge bit: the monitor forwards it as one native Finish, stores the returned application privately and publishes only its success bit. The marked parser forgets its legacy ledger and turns the native Finish into one typed Finish with the parsed response (`ledger_finish`). The typed Finish looks up the owner and runs the literal masked Finish controller: response authentication and reference preparation, the material demand, and then known material, hidden material of another slot or the selected slot. On the selected slot the Beacon opens the selected record by a raw request, and in the random-replay semantics a replayed challenge record returns the stored challenge plaintext; this is the only place where a Finish touches application bytes that the projection forgets. The installation, refusal and abort continuation depends on the opened result only through the public corrected Finish result, which depends on the reply only through its length and assigned-identifier prefix (`IdealBeaconClient.source_law`, built on `IdealFinish.finish_source`, `IdealStageOpening.client_source` and `IdealBeaconInstall.installed`). The stored completed application is erased by the frontend projection and the returned application by the monitor projection, so only the reply bit survives. `LorIdealStepFinishLow.frontend_finish_low` proves this for the typed Finish under the closure stack.

Hence `finish_congruent`: from any two states with the same projection and under any two bits, a Finish has exactly the same projected one-query law. `finish_step` is its masked form. Unlike the challenge Build, the step needs no challenge invariant and no `¬ bad` premise. `cover` shows that every query of the public interface is a non-material query (`LorIdealStepFrame.Other`), a Build (`LorIdealStepBuildFrame.BuildQuery`) or a Finish (`FinishQuery`), so these three steps together give the step premise for the whole family. No cryptographic assumption, loss term or execution premise is used; every statement is an exact equality or an equality in distribution of the actual source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open AdaptiveCtxReceive (RawDecoder ReceiveSpec ReceiveState)
open RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker (Tracker)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrameStack
open RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow (Context lowProject finishObserve)
variable {n : Nat} {P E ι KemSK ProviderState Reader Response : Type} {base : OracleSpec ι}

/-- Public initial-payload queries that are an ordinary Finish. -/
def FinishQuery : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain → Prop
  | .inl (.inr (.finish _ _)) => True
  | _ => False

/-- Every public query is a non-material query, a Build or a Finish. -/
theorem cover (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.Other query ∨
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepBuildFrame.BuildQuery query ∨ FinishQuery query := by
  rcases query with (coin | command) | challenge
  · exact Or.inl trivial
  · cases command with
    | build session payload => exact Or.inr (Or.inl trivial)
    | finish owner bytes => exact Or.inr (Or.inr trivial)
    | _ => exact Or.inl trivial
  · exact Or.inr (Or.inl trivial)

/-- The Rust-level success of a converted Finish reply is a function of its public reply bit. -/
def success : RustM Bool → Bool
  | .ok value => value
  | _ => false

/-- The converted native Finish reply is present exactly when the public reply bit says so. -/
theorem result_success (result : RustM (Option Pqxdh.Bytes)) :
    (RegistrationNativeRawAdapter.resultOption result).isSome =
      success (RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply result) := by
  cases result <;> rfl

/-- The public part of the monitor after an ordinary Finish with success bit `succeeded`. -/
def publicFinished (owner : Nat) (bytes : Slice U8) (before : Monitor) (succeeded : Bool) : Monitor :=
  { RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary (.inr (.finish owner bytes)) succeeded before with
    application := [] }

/-- The monitor after an ordinary Finish with private native reply `application`. -/
def finishedMonitor (owner : Nat) (bytes : Slice U8) (before : Monitor) (application : Option Pqxdh.Bytes) : Monitor :=
  { RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.recordOrdinary (.inr (.finish owner bytes)) application.isSome before with
    application := before.application ++ [(owner, application)] }

/-- Forgetting the private application history after a Finish keeps only its success bit and the public monitor. -/
theorem finished_project (owner : Nat) (bytes : Slice U8) (before : Monitor) (application : Option Pqxdh.Bytes) :
    RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project (finishedMonitor owner bytes before application) =
      publicFinished owner bytes (RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project before) application.isSome :=
  rfl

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
    (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (decode : RawDecoder)

local notation "FRONT" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.frontend setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder decode
local notation "LEDGER" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode
local notation "FAMILY" => RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family setup checks codec route wire source
  sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure allocation reserveRegistration reservePeer reserveFrame
  erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode

/-- A typed Finish of the frontend family is the typed frontend Finish run under the closure stack. -/
theorem front_finish (index : Nat) (packet : Option registration.ResponsePacket)
    (front : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) (state : Context n KemSK ProviderState) :
    (FRONT (.inl (.inr (.finish index packet)))).run (front, state) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low setup codec route wire sign seed scalar candidate provider
          nonces decode ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot knownKeys index
            packet).run front) state :=
  rfl

/-- The typed frontend Finish step: from two frontend states with the same application-erased image and two closure states with the same projection, the public reply under the Rust result and the projected frontend and closure states have the same law. -/
theorem front_step (index : Nat) (packet : Option registration.ResponsePacket)
    (front front' : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
    (sameFront : RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front =
      RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject front')
    (state state' : Context n KemSK ProviderState) (sameState : lowProject state = lowProject state') :
    Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply
        (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject lowProject) <$>
        (FRONT (.inl (.inr (.finish index packet)))).run (front, state) =
      Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply
        (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject lowProject) <$>
        (FRONT (.inl (.inr (.finish index packet)))).run (front', state') := by
  have shape : ∀ (start : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P)
      (closure : Context n KemSK ProviderState),
      Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply
          (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject lowProject) <$>
          (FRONT (.inl (.inr (.finish index packet)))).run (start, closure) =
        (fun seen => (seen.1.1, (seen.1.2, seen.2))) <$>
          (Prod.map finishObserve lowProject <$>
            RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.low setup codec route wire sign seed scalar candidate
              provider nonces decode ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish setup wire source selectedSlot
                knownKeys index packet).run start) closure) := by
    intro start closure
    rw [front_finish, Functor.map_map, Functor.map_map]
    rfl
  rw [shape, shape, RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinishLow.frontend_finish_low setup codec route wire sign
    seed scalar candidate provider nonces decode selectedSlot knownKeys index packet front front' sameFront state state' sameState]

/-- The marked parser turns a native Finish into one typed Finish with the parsed response, and its legacy ledger is forgotten. -/
theorem ledger_finish (owner : Nat) (bytes : Pqxdh.Bytes) (ledgerState : RegistrationNativeLedger.State)
    (rest : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState) :
    (fun result => (result.1, result.2.2)) <$> (LEDGER (.inl (.inl (.inr (.finish owner bytes))))).run (ledgerState, rest) =
      (fun result => (RegistrationNativeRawAdapter.resultOption result.1, result.2)) <$>
        (FRONT (.inl (.inr (.finish owner (RegistrationNativeWire.readResponse wire bytes))))).run rest := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.ledger
  rw [stack_apply, Functor.map_map]
  have parsed : Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire serverKeyId
      bounds (.inl (.inl (.inr (.finish owner bytes))))).run ledgerState =
      simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
        (RegistrationNativeInterface.project .P (.inl (.inr (.finish owner bytes))) <$>
          RegistrationNativeRawAdapter.adapter wire (.inr (.finish owner bytes))) := by
    show Prod.fst <$> simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.original setup.source.crypto wire serverKeyId bounds
        (.inl (.inr (.finish owner bytes)))).run ledgerState) = _
    rw [← simulateQ_map, RegistrationNativePlatformPublicAdapterInitialPayloadIdealLedgerMarked.original_core setup.source.crypto wire
      serverKeyId bounds (.inr (.finish owner bytes)) ledgerState]
  have expand : (fun result => ((result.1.1, (result.1.2, result.2)).1, (result.1.1, (result.1.2, result.2)).2.2)) <$>
      (simulateQ FRONT ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire serverKeyId bounds
        (.inl (.inl (.inr (.finish owner bytes))))).run ledgerState)).run rest =
      (simulateQ FRONT (Prod.fst <$> (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.handler setup.source.crypto wire
        serverKeyId bounds (.inl (.inl (.inr (.finish owner bytes))))).run ledgerState)).run rest := by
    rw [simulateQ_map, StateT.run_map]
  rw [expand, parsed]
  simp only [RegistrationNativeRawAdapter.adapter, simulateQ_map, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterInitialPayloadMarkedLower.typed, StateT.run_map, Functor.map_map]
  rfl

/-- An ordinary Finish of the flattened family is one native Finish below the monitor, whose reply the monitor keeps privately and publishes as a success bit; the challenge bit is not read. -/
theorem family_finish (bit : Bool) (owner : Nat) (bytes : Slice U8) (monitor : Monitor) (ledgerState : RegistrationNativeLedger.State)
    (rest : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState) :
    (FAMILY bit (.inl (.inr (.finish owner bytes)))).run (monitor, (ledgerState, rest)) =
      (fun result => (result.1.isSome, (finishedMonitor owner bytes monitor result.1, result.2))) <$>
        (LEDGER (.inl (.inl (.inr (.finish owner (TranscriptAuthParts.absSlice bytes)))))).run (ledgerState, rest) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.family
  rw [stack_apply]
  have native : (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.handler bit (.inl (.inr (.finish owner bytes)))).run monitor =
      ((RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec.query
        (.inl (.inl (.inr (.finish owner (TranscriptAuthParts.absSlice bytes))))) :
          OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.Spec (Option Pqxdh.Bytes)) >>= fun application =>
        pure (application.isSome, finishedMonitor owner bytes monitor application)) := by
    show simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward
      ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary (.inr (.finish owner bytes))).run monitor) = _
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.finish]
    simp only [simulateQ_bind, simulateQ_pure, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.forward]
    rfl
  rw [native, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
  simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp]

/-- Exact congruence of an ordinary Finish: under any two bits and from any two states with the same projection, a Finish has the same projected one-query law. -/
theorem finish_congruent (bit bit' : Bool) (owner : Nat) (bytes : Slice U8)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state') :
    Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
        (FAMILY bit (.inl (.inr (.finish owner bytes)))).run state =
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
        (FAMILY bit' (.inl (.inr (.finish owner bytes)))).run state' := by
  obtain ⟨monitor, ledgerState, front, closure⟩ := state
  obtain ⟨monitor', ledgerState', front', closure'⟩ := state'
  have sameMonitor := congrArg Prod.fst same
  have sameFront := congrArg (fun seen => seen.2.2.1) same
  have sameClosure : lowProject closure = lowProject closure' := congrArg (fun seen => seen.2.2.2) same
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project, Prod.map] at sameMonitor sameFront
  have expand : ∀ (b : Bool) (m : Monitor) (ℓ : RegistrationNativeLedger.State)
      (f : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P) (c : Context n KemSK ProviderState),
      Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY b (.inl (.inr (.finish owner bytes)))).run (m, (ℓ, (f, c))) =
        (fun seen => (success seen.1, (publicFinished owner bytes (RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project m)
            (success seen.1), ((), seen.2)))) <$>
          (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealBeaconInstall.reply
            (Prod.map RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject lowProject) <$>
            (FRONT (.inl (.inr (.finish owner (RegistrationNativeWire.readResponse wire (TranscriptAuthParts.absSlice bytes)))))).run (f, c)) := by
    intro b m ℓ f c
    have ledger := congrArg (Functor.map (fun result : Option Pqxdh.Bytes ×
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P × Context n KemSK ProviderState) =>
        (result.1.isSome, (publicFinished owner bytes (RegistrationNativePlatformPublicAdapterInitialPayloadIdealMonitorFrame.project m)
          result.1.isSome, ((), (RegistrationNativePlatformPublicAdapterInitialPayloadIdealApplication.initialProject result.2.1,
            lowProject result.2.2))))))
      (ledger_finish setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode
        owner (TranscriptAuthParts.absSlice bytes) ℓ (f, c))
    simp only [Functor.map_map] at ledger
    rw [family_finish, Functor.map_map, Functor.map_map]
    simp only [Prod.map, id_eq, result_success] at ledger ⊢
    exact ledger
  rw [expand bit monitor ledgerState front closure, expand bit' monitor' ledgerState' front' closure', sameMonitor,
    front_step setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
      allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder decode _ _ front front'
      sameFront closure closure' sameClosure]

/-- The masked step of `LorMaskedProjection.masked_projection_cross` for every ordinary Finish (any owner index, any response bytes), both bits and any two states with the same projection. No challenge invariant and no `¬ bad` premise is needed. -/
theorem finish_step (s : Slot n) (bit bit' : Bool) (owner : Nat) (bytes : Slice U8)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state') :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY bit (.inl (.inr (.finish owner bytes)))).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$>
          (FAMILY bit' (.inl (.inr (.finish owner bytes)))).run state' := by
  rw [finish_congruent setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
    allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds decode
    bit bit' owner bytes state state' same]

/-- The masked step for every query satisfying `FinishQuery`, in the form consumed by a case split over `cover`. -/
theorem finish_query_step (s : Slot n) (bit bit' : Bool) (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec.Domain)
    (finish : FinishQuery query)
    (state state' : Monitor × (RegistrationNativeLedger.State × (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P ×
      Context n KemSK ProviderState)))
    (same : RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state =
      RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project state') :
    maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$> (FAMILY bit query).run state =ᵈ
      maskOut (RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.bad s) <$>
        Prod.map id RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFrame.project <$> (FAMILY bit' query).run state' := by
  rcases query with (coin | command) | challenge
  · exact False.elim finish
  · cases command with
    | finish owner bytes =>
      exact finish_step setup checks codec route wire source sign seed scalar candidate provider nonces selectedOwner selectedAccept view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder serverKeyId bounds
        decode s bit bit' owner bytes state state' same
    | _ => exact False.elim finish
  · exact False.elim finish

end Family

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.FinishQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.FinishQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.cover' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.cover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.result_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.result_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.publicFinished' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.publicFinished

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finishedMonitor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finishedMonitor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finished_project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finished_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.front_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.front_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.front_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.front_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.ledger_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.ledger_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.family_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.family_finish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_congruent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_congruent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_query_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorIdealStepFinish.finish_query_step
