-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped
import BeaconcryptCore.Computational.RegistrationServerEncapsulationTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource
/-! The archival Server accept encapsulates exactly to the accepted bundle's verified PQ key. This module proves three facts about the actual archival accept callback (`ArchivalRootServer.typedAccept`, the accept branch of `ArchivalRootTyped.handler`).

First, the whole accept callback issues at most one KEM encapsulation query (`Encapsulates`, the `.inl (.inr (.inr key))` coordinate that the KEM-first compiler may route to the challenge channel). Second, after authentication has returned `.Accepted authenticated`, no encapsulation query uses a key other than `(RegistrationRootInput.keys authenticated.registration).pqKey` (`Stray` is bounded by zero). The proof follows the generated Server agreement: the replay schedule either rejects or runs the Server executor, the executor normalizes to the eight-query collector followed by the Root step, and only the collector encapsulates, to the verified PQ key. Third, under the actual archival ambient service (`ArchivalKemInterface.ambientService`, which is `ArchivalRootKemSource.baseOther`), a successful authentication of a packet returns a credential whose PQ key is the PQ key of the public verified tuple `acceptedKeys` of that packet's candidate (`authenticate_keys`). Hence the encapsulation key is the transcript-level `acceptKey` of the accept bytes (`accepted_key`), which is the quantity `KemTargetRouting.encapsulationKey` reads. All statements hold on every reply path, including failures; no cryptographic or whole-run premise is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca (MlKem768PublicKey)

section Executor
open RegistrationAgreementExecutor (Request)

private theorem pq_root (key : MlKem768PublicKey) :
    RegistrationRootInput.pqKey (RegistrationAgreementRoot.pqArray key) = key := by
  apply Subtype.ext
  simp [RegistrationRootInput.pqKey, RegistrationAgreementRoot.pqArray, absBytes, List.map_map, Function.comp_def]

local notation "encapsulationOf" key:max =>
  RegistrationAgreementExecutor.Request.encapsulate (core.option.Option.Some (RegistrationAgreementRoot.pqArray key))

private theorem skip_query {ι α : Type} {spec : OracleSpec ι} (p : ι → Prop) [DecidablePred p] (t : ι)
    (next : spec t → OracleComp spec α) (cap : Nat) (quietT : ¬ p t) (rest : ∀ reply, (next reply).IsQueryBoundP p cap) :
    (liftM (spec.query t) >>= next).IsQueryBoundP p cap :=
  (isQueryBoundP_query_bind_iff p t next cap).2 ⟨Or.inl quietT, fun reply => by simpa only [quietT, ite_false] using rest reply⟩

private theorem collector_bound (p : Request → Prop) [DecidablePred p] (verified : PqxdhServerRootPreparation.Verified registration.InitPacket)
    (quiet : ∀ request, p request → ∃ key, request = .encapsulate key) :
    (RegistrationServerEncapsulationTrace.collector verified).IsQueryBoundP p (if p (encapsulationOf verified.keys.pqKey) then 1 else 0) := by
  unfold RegistrationServerEncapsulationTrace.collector
  refine skip_query p _ _ _ (fun hit => ?_) (fun ephemeral => ?_)
  · obtain ⟨_, same⟩ := quiet _ hit
    cases same
  split
  · simp
  · simp only [isQueryBoundP_query_bind_iff]
    refine ⟨by by_cases hit : p (encapsulationOf verified.keys.pqKey) <;> simp [hit], fun encapsulated => ?_⟩
    have spent : (if p (encapsulationOf verified.keys.pqKey) then (if p (encapsulationOf verified.keys.pqKey) then 1 else 0) - 1
        else if p (encapsulationOf verified.keys.pqKey) then 1 else 0) = 0 := by
      by_cases hit : p (encapsulationOf verified.keys.pqKey) <;> simp [hit]
    rw [spent]
    repeat' (first
      | (refine skip_query p _ _ _ (fun hit => ?_) (fun _ => ?_); · obtain ⟨_, same⟩ := quiet _ hit; cases same)
      | split
      | simp)

private theorem collector_verified (verified : PqxdhServerRootPreparation.Verified registration.InitPacket)
    (input : RegistrationServerEncapsulationTrace.Input)
    (supported : some input ∈ support (RegistrationServerEncapsulationTrace.collector verified)) : input.verified = verified := by
  rw [← RegistrationAgreementQueryTrace.erasure (RegistrationServerEncapsulationTrace.collector verified) [], support_map] at supported
  obtain ⟨⟨value, journal⟩, traced, same⟩ := supported
  simp only at same
  subst same
  exact (RegistrationServerEncapsulationTrace.collector_success verified input [] journal traced).1

private theorem finish_quiet (p : Request → Prop) [DecidablePred p] (rootFree : ∀ request, ¬ p (.root request))
    (control : pqxdh.ServerState) (authenticated : registration.AuthenticatedInit) (packet : registration.InitPacket)
    (input : RegistrationServerEncapsulationTrace.Input) (same : input.verified = RegistrationRootInput.verified packet authenticated) :
    (RegistrationAgreementRoot.finish control authenticated input).IsQueryBoundP p 0 := by
  have credential : PqxdhProtocolAcceptance.verified input.verified.identity input.verified.keys = authenticated.registration := by
    rw [same]
    exact RegistrationRootInput.verified_native packet authenticated
  rw [RegistrationAgreementFinish.finish_source control authenticated input credential]
  unfold RegistrationAgreementFinish.finishSource
  generalize PqxdhServerRelatedRootInput.accept control authenticated.binding.server_pin.binding input = accepted
  cases accepted with
  | fail error => simp [RegistrationAgreementExecutor.continueWith]
  | div => simp [RegistrationAgreementExecutor.continueWith]
  | ok result =>
    cases result with
    | Err error => simp [RegistrationAgreementExecutor.continueWith]
    | Ok value =>
      simp only [RegistrationAgreementExecutor.continueWith, RegistrationAgreementExecutor.drive, RegistrationAgreementExecutor.step]
      generalize agreement.RootKdfPending.request _ = requested
      cases requested with
      | fail error => simp
      | div => simp
      | ok request =>
        simp only [bind_assoc, isQueryBoundP_query_bind_iff]
        refine ⟨Or.inl (rootFree request), fun reply => ?_⟩
        simp only [rootFree request, ite_false]
        simp only [pure_bind]
        generalize agreement.RootKdfPending.resume _ reply = resumed
        cases resumed <;> simp

/-- The generated Server executor started from a fresh registration status issues at most the collector's single encapsulation request, whose key is the verified PQ key of the authenticated credential; the later Root step issues only a Root request. Stated for every query class `p` that ignores Root requests and every request other than that encapsulation. -/
private theorem server_bound (p : Request → Prop) [DecidablePred p]
    (control : pqxdh.ServerState) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit)
    (quiet : ∀ request, p request → ∃ key, request = .encapsulate key) :
    (RegistrationAgreementExecutor.server control .Fresh authenticated).IsQueryBoundP p
      (if p (encapsulationOf (RegistrationRootInput.verified packet authenticated).keys.pqKey) then 1 else 0) := by
  rw [RegistrationAgreementRoot.server_normalized control packet authenticated]
  unfold RegistrationAgreementRoot.normalized
  rw [RegistrationServerEncapsulationTrace.prefix_exact,
    ← Nat.add_zero (if p (encapsulationOf (RegistrationRootInput.verified packet authenticated).keys.pqKey) then 1 else 0)]
  refine isQueryBoundP_bind (collector_bound p _ quiet) (fun input supported => ?_)
  cases input with
  | none => simp
  | some input =>
    exact finish_quiet p (fun request hit => by obtain ⟨_, same⟩ := quiet _ hit; cases same) control authenticated packet input
      (collector_verified _ input supported)

end Executor

section Root
variable {n : Nat} {I KemSK E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "RootSpec" => RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- The KEM encapsulation coordinate of the archival Server interface. The KEM-first compiler (`ArchivalWordModeEarly.compile`) routes exactly these queries to the challenge channel inside the selected window. -/
def Encapsulates : (RootSpec).Domain → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

noncomputable instance encapsulatesDecidable : DecidablePred (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) :=
  Classical.decPred _

/-- An encapsulation query whose key differs from `key`. -/
def Stray (key : MlKem768PublicKey) : (RootSpec).Domain → Prop
  | .inl (.inr (.inr requested)) => requested ≠ key
  | _ => False

noncomputable instance strayDecidable (key : MlKem768PublicKey) :
    DecidablePred (Stray (n := n) (source := source) (E := E) (KemSK := KemSK) key) := Classical.decPred _

private def lifted (p : (RootSpec).Domain → Prop) : RegistrationAgreementExecutor.Request → Prop
  | .encapsulate (.Some key) => p (.inl (.inr (.inr (RegistrationRootInput.pqKey key))))
  | _ => False

private noncomputable instance (p : (RootSpec).Domain → Prop) : DecidablePred (lifted (n := n) (source := source) (E := E) (KemSK := KemSK) p) :=
  Classical.decPred _

private def Shape (p : (RootSpec).Domain → Prop) : Prop := ∀ query, p query → ∃ key, query = .inl (.inr (.inr key))

private theorem lifted_shape (p : (RootSpec).Domain → Prop) :
    ∀ request, lifted (n := n) (source := source) (E := E) (KemSK := KemSK) p request →
      ∃ key, request = .encapsulate key := by
  intro request hit
  cases request with
  | encapsulate key => exact ⟨key, rfl⟩
  | _ => cases hit

private theorem quiet_of_shape (p : (RootSpec).Domain → Prop) (shape : Shape (n := n) (source := source) (E := E) (KemSK := KemSK) p) (query : (RootSpec).Domain)
    (different : ∀ key, query ≠ .inl (.inr (.inr key))) : ¬ p query := fun hit => by
  obtain ⟨key, same⟩ := shape query hit
  exact different key same

private theorem agreement_step (p : (RootSpec).Domain → Prop) [DecidablePred p] (shape : Shape (n := n) (source := source) (E := E) (KemSK := KemSK) p) (checks : Checks)
    (request : RegistrationAgreementExecutor.Request) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks request).IsQueryBoundP p
      (if lifted p request then 1 else 0) := by
  have quiet := quiet_of_shape p shape
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, bind_assoc]
  refine skip_query p _ _ _ (quiet _ ?_) (fun before => ?_)
  · intro key
    simp
  refine skip_query p _ _ _ (quiet _ ?_) (fun _ => ?_)
  · intro key
    simp
  cases request with
  | root request =>
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, lifted]
    simpa [isQueryBoundP_query_iff] using quiet (.inr (.inl request)) (by simp)
  | encapsulate key =>
    cases key with
    | none =>
      simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, RegistrationNativeKemServerInterface.primitive,
        RegistrationNativeKemInterface.server]
    | some key =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, RegistrationNativeKemServerInterface.primitive,
        QueryImpl.apply_compose, RegistrationNativeKemInterface.server, lifted]
      split
      · simp [RegistrationNativeKemInterface.encapsulate, RegistrationNativeKemServerInterface.lift,
          RegistrationNativePlatformPublicAdapterArchivalKemInterface.old, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
        intro hit
        simp [hit]
      · simp
  | _ =>
    simp [RegistrationNativePlatformPublicAdapterArchivalRootServer.agreementCore, RegistrationNativeKemServerInterface.primitive,
      QueryImpl.apply_compose, RegistrationNativeKemInterface.server, RegistrationNativeKemInterface.other,
      RegistrationNativeKemServerInterface.lift, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
      RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, lifted]
    all_goals exact quiet _ (fun _ => by simp)

private theorem begin_bound (p : (RootSpec).Domain → Prop) [DecidablePred p] (shape : Shape (n := n) (source := source) (E := E) (KemSK := KemSK) p)
    (checks : Checks) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.begin (n := n) (source := source) (E := E) (KemSK := KemSK) checks authenticated).IsQueryBoundP p
      (if p (.inl (.inr (.inr (RegistrationRootInput.verified packet authenticated).keys.pqKey))) then 1 else 0) := by
  have quiet := quiet_of_shape p shape
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.begin
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
  refine skip_query p _ _ _ (quiet _ ?_) (fun before => ?_)
  · intro key
    simp
  rw [RegistrationReplaySchedule.begin_eq]
  split
  · simp
  · have executor := server_bound (lifted (n := n) (source := source) (E := E) (KemSK := KemSK) p) before.server.control packet authenticated
      (lifted_shape p)
    have compiled := RawCtxSourceOpen.simulate_bound
      (RegistrationNativePlatformPublicAdapterArchivalRootServer.agreement (n := n) (source := source) (E := E) (KemSK := KemSK) checks)
      (lifted p) p _ _ executor (agreement_step p shape checks)
    simpa only [lifted, pq_root] using compiled

private theorem afterAuthentication_bound (p : (RootSpec).Domain → Prop) [DecidablePred p]
    (shape : Shape (n := n) (source := source) (E := E) (KemSK := KemSK) p)
    (checks : Checks) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks authenticated).IsQueryBoundP p
      (if p (.inl (.inr (.inr (RegistrationRootInput.verified packet authenticated).keys.pqKey))) then 1 else 0) := by
  have quiet := quiet_of_shape p shape
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication
  simp only [RegistrationNativeKemServerInterface.get, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
  refine skip_query p _ _ _ (quiet _ ?_) (fun before => ?_)
  · intro key
    simp
  split
  · simp
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.current, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
    refine skip_query p _ _ _ (quiet _ ?_) (fun admitted => ?_)
    · intro key
      simp
    split
    · rw [← Nat.add_zero (if p (.inl (.inr (.inr (RegistrationRootInput.verified packet authenticated).keys.pqKey))) then 1 else 0)]
      refine isQueryBoundP_bind (begin_bound p shape checks packet authenticated) (fun completed _ => ?_)
      rcases completed with ((_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _) <;> simp
      all_goals exact quiet _ (fun _ => by simp)
    · simp

/-- At most one KEM encapsulation in the actual archival typed accept callback, on every reply path (counter update, pin, authentication, replay test, reservation, agreement and retention). -/
theorem typedAccept_encapsulations (checks : Checks) (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept (n := n) (source := source) (E := E) (KemSK := KemSK) checks packet).IsQueryBoundP
      (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 1 := by
  have shape : Shape (n := n) (source := source) (E := E) (KemSK := KemSK) Encapsulates := by
    intro query hit
    rcases query with ((_ | _) | (_ | key)) | _ <;> first | exact ⟨key, rfl⟩ | cases hit
  have quiet := quiet_of_shape Encapsulates shape
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept RegistrationNativePlatformPublicAdapterArchivalRootServer.accept
  simp only [RegistrationNativeKemServerInterface.modify, RegistrationNativeKemServerInterface.get, RegistrationNativeKemServerInterface.put,
    simulateQ_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalKemInterface.old,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.embed, RegistrationNativePlatformPublicAdapterArchivalRootServer.current,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.current, bind_assoc]
  refine skip_query _ _ _ _ (quiet _ ?_) (fun before => ?_)
  · intro key
    simp
  refine skip_query _ _ _ _ (quiet _ ?_) (fun _ => ?_)
  · intro key
    simp
  refine skip_query _ _ _ _ (quiet _ ?_) (fun pin => ?_)
  · intro key
    simp
  unfold RegistrationNativePlatformPublicAdapterArchivalRootServer.afterPin
  rcases pin with ((_ | pin) | _ | _)
  · simp
  · simp only [RegistrationNativePlatformPublicAdapterArchivalRootServer.current, RegistrationNativePlatformPublicAdapterArchivalKemInterface.current,
      simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootServer.embed]
    refine skip_query _ _ _ _ (quiet _ ?_) (fun checked => ?_)
    · intro key
      simp
    rcases checked with (⟨events, outcome⟩ | _ | _)
    · cases outcome with
      | Accepted authenticated =>
        exact (afterAuthentication_bound Encapsulates shape checks packet authenticated).mono (by split <;> simp)
      | _ => simp
    · simp
    · simp
  · simp
  · simp

/-- After authentication returns `.Accepted authenticated`, every KEM encapsulation of the actual archival accept continuation uses the authenticated credential's PQ key. -/
theorem afterAuthentication_key (checks : Checks) (packet : registration.InitPacket) (authenticated : registration.AuthenticatedInit) :
    (RegistrationNativePlatformPublicAdapterArchivalRootServer.afterAuthentication (n := n) (source := source) (E := E) (KemSK := KemSK)
      checks authenticated).IsQueryBoundP
        (Stray (n := n) (source := source) (E := E) (KemSK := KemSK) (RegistrationRootInput.keys authenticated.registration).pqKey) 0 := by
  have shape : Shape (n := n) (source := source) (E := E) (KemSK := KemSK) (Stray (RegistrationRootInput.keys authenticated.registration).pqKey) := by
    intro query hit
    rcases query with ((_ | _) | (_ | key)) | _ <;> first | exact ⟨key, rfl⟩ | cases hit
  simpa [Stray, RegistrationRootInput.verified] using afterAuthentication_bound _ shape checks packet authenticated

/-- The accept branch of the actual archival typed handler (`ArchivalRootTyped.handler`, the Low accept callback after parsing) issues at most one KEM encapsulation. -/
theorem handler_accept_encapsulations (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (packet : registration.InitPacket) :
    (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler (n := n) (source := source) (E := E) setup checks wire
      (.inr (.accept packet))).IsQueryBoundP (Encapsulates (n := n) (source := source) (E := E) (KemSK := KemSK)) 1 :=
  typedAccept_encapsulations checks packet

end Root

private theorem map_apply {T X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (function : X → Y) (work : StateT T m X) (before : T) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before

section Authentication
open BeaconcryptCore.Refinement
attribute [local irreducible] RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [primitive : AdapterSealPrimitive.Operations]

/-- The transcript-level verified PQ key of accept bytes `raw`: the PQ key of the public verified tuple of the decoded candidate. `KemTargetRouting.encapsulationKey` is this value at the session's first accept. -/
def acceptKey {Reader Response : Type} (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (raw : Pqxdh.Bytes) : Option MlKem768PublicKey := do
  let accepted ← PqxdhDeploymentTranscript.candidateOf codec raw
  let keys ← PqxdhDeploymentTranscript.acceptedKeys crypto accepted
  pure keys.2.pqKey

/-- The actual archival authentication service (`ArchivalKemInterface.ambientService`, the ordinary ambient of the KEM-first archival experiment) accepts a packet only with a credential whose verified tuple is the public verified tuple of that packet's candidate. -/
theorem authenticate_keys (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (before after : RegistrationNativeKemServerState.State n source × P)
    (events : List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation created credential
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.authenticate pin packet))).run before)) :
    PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate packet) =
      some (RegistrationRootInput.identity authenticated.registration, RegistrationRootInput.keys authenticated.registration) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService,
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.server,
    RegistrationNativePlatformPackedState.pack, StateT.run, map_apply, Functor.map_map, support_map] at supported
  obtain ⟨result, reached, projected⟩ := supported
  have actualReply : result.1.1 = .ok (events, .Accepted authenticated) := congrArg Prod.fst projected
  change ((result.1.1, result.1.2), result.2) ∈ _ at reached
  rw [actualReply] at reached
  exact RegistrationNativePlatformPublicAdapterInitialPayloadSourceProtectionAuthenticationSource.accepted setup
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
    route source.verify pin packet before.1.server result.1.2 before.2 result.2 events authenticated reached

/-- Combined with `afterAuthentication_key`: the only key the archival accept of bytes `raw` (decoding to `packet`) can encapsulate to after a successful authentication is the transcript-level `acceptKey` of `raw`. -/
theorem accepted_key (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pin : session.ServerAuthenticationPin) (decoder : RegistrationNativeWire.Wire) (raw : Pqxdh.Bytes) (packet : registration.InitPacket)
    (decoded : RegistrationNativeWire.readInit decoder raw = some packet)
    (before after : RegistrationNativeKemServerState.State n source × P)
    (events : List BeaconcryptCore.Refinement.RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (supported : (.ok (events, .Accepted authenticated), after) ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation created credential
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.authenticate pin packet))).run before)) :
    acceptKey setup.source.crypto (RegistrationNativeWire.ledgerCodec decoder) raw =
      some (RegistrationRootInput.keys authenticated.registration).pqKey := by
  simp [acceptKey, RegistrationNativeKemPublicTarget.candidate_read decoder raw packet decoded,
    authenticate_keys setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper writer pin packet before after events authenticated supported]

end Authentication

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.Encapsulates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.Encapsulates

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.encapsulatesDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.encapsulatesDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.Stray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.Stray

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.strayDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.strayDecidable

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.typedAccept_encapsulations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.typedAccept_encapsulations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.afterAuthentication_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.afterAuthentication_key

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.handler_accept_encapsulations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.handler_accept_encapsulations

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.acceptKey

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.authenticate_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.authenticate_keys

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.accepted_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRoutingEncapsulation.accepted_key
