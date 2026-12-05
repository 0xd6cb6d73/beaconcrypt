-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution
/-! The current public frontend uses masked material commands for Build and Finish and the original nonmaterial controllers for other commands. All record/environment work shares one World and all explicit CTX work shares one selected component. The added nonce stop is private state, separate from native Rust results. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhRecordLiftInterface (WorldSpec EnvEffects)
variable {n : Nat} {P E ι KemSK A : Type} {base : OracleSpec ι}

abbrev Spec (n : Nat) (KemSK : Type) := RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK +
  (WorldSpec n + AdaptiveCtxDynamicKnownKeys.Spec)
abbrev State (source : RegistrationNativeMldsa.Source) (P : Type) := RegistrationNativePlatformPublicFrontend.State source P × Bool

def backend : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadMaskedBackend.Spec n KemSK) (OracleComp (Spec n KemSK)) :=
  fun query => (Spec n KemSK).query (.inl query)
def world : QueryImpl (WorldSpec n) (OracleComp (Spec n KemSK)) := fun query => (Spec n KemSK).query (.inr (.inl query))
def ctx : QueryImpl AdaptiveCtxDynamicKnownKeys.Spec (OracleComp (Spec n KemSK)) := fun query => (Spec n KemSK).query (.inr (.inr query))

def stage : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) (OracleComp (Spec n KemSK))
  | .inl effect => simulateQ world (PqxdhRecordLiftInterface.effectLift effect)
  | .inr query => ctx query

def server : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.Spec n) (OracleComp (Spec n KemSK))
  | .inl message => backend (.inr message)
  | .inr query => stage query

def original : QueryImpl (RegistrationNativePublicFrontend.Spec n KemSK) (OracleComp (Spec n KemSK))
  | .inl (.inl message) => backend (.inl ⟨.inl (.inl message), by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)
  | .inl (.inr (.inl (.inl _message))) => pure none
  | .inl (.inr (.inl (.inr common))) => backend (.inl ⟨.inl (.inr (.inl (.inr common))), by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)
  | .inl (.inr (.inr query)) => backend (.inl ⟨.inl (.inr (.inr query)), by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)
  | .inr query => backend (.inl ⟨.inr query, by simp only [RegistrationNativePublicCaps.IsDemand, not_false_eq_true]⟩)

def lower : QueryImpl (RegistrationNativePlatformPublicFrontend.Spec n KemSK) (OracleComp (Spec n KemSK))
  | .inl query => original query
  | .inr coin => simulateQ world (PqxdhRecordLiftInterface.coinLift coin)

def lowerPrefix (setup : Setup base KemSK) (scalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.PrefixSpec n KemSK) (OracleComp (Spec n KemSK))
  | ⟨.inl message, _⟩ => match scalar with
      | none => original (.inl (.inl message))
      | some scalar => match RegistrationNativeLocalMessage.materialize setup.joint setup.dh scalar message with
          | none => pure none
          | some message => original (.inl (.inl message))
  | ⟨.inr (.inl (.inl _message)), excluded⟩ => False.elim (excluded trivial)
  | ⟨.inr (.inl (.inr common)), _⟩ => original (.inl (.inr (.inl (.inr common))))
  | ⟨.inr (.inr kem), _⟩ => simulateQ (fun routed => original (.inl (.inr (.inr routed)))) (RegistrationNativeKemRouting.route false kem)

def finishEmbedding (setup : Setup base KemSK) (scalar : Option PqxdhJointGapDh.ScalarBytes) :
    QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.Spec n KemSK) (OracleComp (Spec n KemSK))
  | .inl query => lowerPrefix setup scalar query
  | .inr query => server query

variable [primitive : AdapterSealPrimitive.Operations]

noncomputable def build (setup : Setup base KemSK)
    (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial)
    (handle : Nat) (application : Option (Slice U8)) :
    StateT (State source P) (OracleComp (Spec n KemSK)) (RustM (Option (U64 × Pqxdh.Bytes))) := fun before =>
  simulateQ server ((RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native setup.source view failure allocation erased
    helper sign writer reservePeer selectedSlot knownKeys placeholder handle application).run before)

noncomputable def finish (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    StateT (State source P) (OracleComp (Spec n KemSK)) (RustM (Option Pqxdh.Bytes)) := fun before =>
  match before.1.1.beacons[index]? with
  | none => pure (.ok none, before)
  | some owner =>
      (fun result => (result.1.1,
        (({ before.1.1 with beacons := before.1.1.beacons.set index { owner with view := result.1.2 }, environment := result.2 }, before.1.2), before.2))) <$>
      simulateQ (finishEmbedding setup owner.scalar)
        (((RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish setup wire selectedSlot knownKeys source packet).run owner.view).run before.1.1.environment)

noncomputable def other (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    StateT (State source P) (OracleComp (Spec n KemSK)) (RegistrationNativeRawAdapter.TypedSpec.Range query) := fun before =>
  (fun result => (result.1, (result.2, before.2))) <$> simulateQ lower
    ((RegistrationNativePlatformPublicFrontend.handler setup checks wire source sign selectedOwner selectedAccept publicPrekey
      view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before.1)

noncomputable def handler (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (placeholder : ratchet.RatchetMaterial) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT (State source P) (OracleComp (Spec n KemSK)))
  | .inr (.build handle application) => build setup source sign view failure allocation reservePeer erased helper writer
      selectedSlot knownKeys placeholder handle application
  | .inr (.finish index packet) => finish setup wire source selectedSlot knownKeys index packet
  | query => other setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query

/-- The actual frontend Build compiler never reads the selected cell of its auxiliary known-key table. -/
theorem build_selected_cell (setup : Setup base KemSK)
    (source : RegistrationNativeMldsa.Source)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    (placeholder : ratchet.RatchetMaterial) (handle : Nat) (application : Option (Slice U8)) :
    build (n := n) setup source sign view failure allocation reservePeer erased helper writer selectedSlot
      (Function.update knownKeys selectedSlot replacement) placeholder handle application =
      build setup source sign view failure allocation reservePeer erased helper writer selectedSlot knownKeys placeholder handle application := by
  have targets :
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) setup.source view failure
        allocation erased helper sign writer reservePeer selectedSlot (Function.update knownKeys selectedSlot replacement) placeholder =
      RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target (n := n) setup.source view failure
        allocation erased helper sign writer reservePeer selectedSlot knownKeys placeholder := by
    funext query
    cases query with
    | adHash pending => rfl
    | pin current => rfl
    | reserve => rfl
    | present keyId => rfl
    | service control initial message =>
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.target]
      congr 1
      funext choice
      cases choice with
      | none => rfl
      | some choice =>
        funext current
        simp only [RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.liftStage, StateT.run,
          RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.dispatch,
          RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.selected_cell_erased]
  funext before
  simp only [build, StateT.run, RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.native,
    RegistrationNativePlatformPublicAdapterInitialPayloadStageServer.build, targets]

omit primitive in
/-- Exact owner lookup and ordinary-owner preparation preserve selected-key erasure through every Finish branch. -/
theorem finish_selected_cell (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey)
    (replacement : CtxRomAuth.CtxKey) (index : Nat) (packet : Option registration.ResponsePacket) :
    finish (n := n) (P := P) setup wire source selectedSlot (Function.update knownKeys selectedSlot replacement) index packet =
      finish setup wire source selectedSlot knownKeys index packet := by
  funext before
  simp only [finish, RegistrationNativePlatformPublicAdapterInitialPayloadStageFinish.finish_selected_cell]

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (source : RegistrationNativeMldsa.Source) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxRomAuth.CtxKey) (replacement : CtxRomAuth.CtxKey)
    (placeholder : ratchet.RatchetMaterial)

/-- Every current typed callback, including malformed Finish and all Build failures, ignores the auxiliary selected-key cell. -/
theorem handler_selected_cell :
    handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
      (Function.update knownKeys selectedSlot replacement) placeholder =
    handler setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder := by
  funext query
  cases query with
  | inl coin => rfl
  | inr command =>
    cases command with
    | build handle application =>
      exact build_selected_cell setup source sign view failure allocation reservePeer erased helper writer
        selectedSlot knownKeys replacement placeholder handle application
    | finish owner packet => exact finish_selected_cell setup wire source selectedSlot knownKeys replacement owner packet
    | create _ _ _ => rfl
    | bundle _ => rfl
    | accept _ => rfl
    | hmac _ _ => rfl
    | hash _ => rfl
    | serverSend _ _ => rfl
    | serverRaw _ => rfl
    | beaconSend _ _ => rfl
    | beaconRaw _ _ => rfl

/-- Adaptive callback continuations cannot recover the erased known-table cell. -/
theorem program_selected_cell (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) :
    simulateQ (handler (n := n) setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot
      (Function.update knownKeys selectedSlot replacement) placeholder) work =
    simulateQ (handler setup checks wire source sign selectedOwner selectedAccept publicPrekey view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder) work := by
  rw [handler_selected_cell]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build_selected_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.finish_selected_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler_selected_cell

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.program_selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.program_selected_cell
