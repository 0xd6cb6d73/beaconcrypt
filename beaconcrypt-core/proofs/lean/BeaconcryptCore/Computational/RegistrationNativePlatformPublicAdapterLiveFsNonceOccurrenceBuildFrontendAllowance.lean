-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceServerBirthCredit

/-! The original Build admission callbacks preserve the actual root table and physical kernels before entering the SAME first-record service. Hashing, pin checks, occupancy and reservation retain their real lower effects. The fixed reference chosen by the one-use frontend pays its selected seal and reached sender allowance from one entering root-direction credit; no caller callback/frame certificate is added. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E A B Encoded : Type}
variable (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
variable (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

private abbrev Front := RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
private abbrev FrontM (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK A : Type) :=
  StateT Front (StateT Bool (ServiceM n source P KemSK)) A

private noncomputable def frontRun (work : FrontM n source P KemSK A) (front : Front) (seen : Bool)
    (before : State n source P KemSK) (counter : Nat) :=
  (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    (((work.run front).run seen).run before))).run counter

private def FrontFrame (work : FrontM n source P KemSK A) : Prop :=
  ∀ front seen before counter,
    (frontRun kdf world stop direction ordinal work front seen before counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true) 0 ∧
    ∀ result, result ∈ support (frontRun kdf world stop direction ordinal work front seen before counter) →
      physicalTables result.1.2 = physicalTables before ∧ result.1.2.1.1.roots = before.1.1.roots

private def FrontPays (reference : RegistrationNativeSecretWord.Key) (work : FrontM n source P KemSK A) : Prop :=
  ∀ front seen before counter,
    (frontRun kdf world stop direction ordinal work front seen before counter).IsQueryBoundP
      (fun query => selectedSealQuery query = true)
      (serverBirthSealCharge direction ordinal (before.1.1.roots reference)) ∧
    ∀ result, result ∈ support (frontRun kdf world stop direction ordinal work front seen before counter) →
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
        recordAllowance direction ordinal before.1.1.server.world.world +
          (birthRoleCredit direction false (before.1.1.roots reference) -
            serverBirthSealCharge direction ordinal (before.1.1.roots reference))

private theorem front_bind_run (work : FrontM n source P KemSK A) (next : A → FrontM n source P KemSK B)
    (front : Front) (seen : Bool) (before : State n source P KemSK) (counter : Nat) :
    frontRun kdf world stop direction ordinal (work >>= next) front seen before counter = (do
      let actual ← frontRun kdf world stop direction ordinal work front seen before counter
      frontRun kdf world stop direction ordinal (next actual.1.1.1.1) actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2) := by
  simp only [frontRun, StateT.run_bind, simulateQ_bind]

private theorem front_frame_pure (value : A) : FrontFrame kdf world stop direction ordinal
    (pure value : FrontM n source P KemSK A) := by
  intro front seen before counter
  simp only [frontRun, StateT.run_pure, simulateQ_pure]
  exact ⟨isQueryBoundP_pure _ _ _, fun result held => by
    simp only [support_pure, Set.mem_singleton_iff] at held
    subst result
    exact ⟨rfl, rfl⟩⟩

private theorem front_pays_pure (reference : RegistrationNativeSecretWord.Key) (value : A) :
    FrontPays kdf world stop direction ordinal reference (pure value : FrontM n source P KemSK A) := by
  intro front seen before counter
  simp only [frontRun, StateT.run_pure, simulateQ_pure]
  exact ⟨isQueryBoundP_pure _ _ _, fun result held => by
    simp only [support_pure, Set.mem_singleton_iff] at held
    subst result
    exact Nat.le_add_right _ _⟩

private theorem front_frame_bind (work : FrontM n source P KemSK A) (next : A → FrontM n source P KemSK B)
    (head : FrontFrame kdf world stop direction ordinal work)
    (tail : ∀ value, FrontFrame kdf world stop direction ordinal (next value)) :
    FrontFrame kdf world stop direction ordinal (work >>= next) := by
  intro front seen before counter
  rw [front_bind_run]
  constructor
  · simpa only [Nat.zero_add] using isQueryBoundP_bind (head front seen before counter).1
      (fun actual _ => (tail actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2).1)
  · intro result supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    have first := (head front seen before counter).2 actual queried
    have last := (tail actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2).2 result continued
    exact ⟨last.1.trans first.1, last.2.trans first.2⟩

private theorem front_frame_then_pays (reference : RegistrationNativeSecretWord.Key)
    (work : FrontM n source P KemSK A) (next : A → FrontM n source P KemSK B)
    (head : FrontFrame kdf world stop direction ordinal work)
    (tail : ∀ value, FrontPays kdf world stop direction ordinal reference (next value)) :
    FrontPays kdf world stop direction ordinal reference (work >>= next) := by
  intro front seen before counter
  rw [front_bind_run]
  constructor
  · rw [← Nat.zero_add (serverBirthSealCharge direction ordinal (before.1.1.roots reference))]
    refine isQueryBoundP_bind (head front seen before counter).1 ?_
    intro actual queried
    have bounded := (tail actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2).1
    rw [(head front seen before counter).2 actual queried |>.2] at bounded
    exact bounded
  · intro result supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    have frame := (head front seen before counter).2 actual queried
    have paid := (tail actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2).2 result continued
    have allowance := record_allowance_frame direction ordinal before.1.1.server.world.world actual.1.2.1.1.server.world.world
      (congrArg Prod.fst frame.1) (congrArg Prod.snd frame.1)
    rw [frame.2, allowance] at paid
    exact paid

private theorem front_pays_then_frame (reference : RegistrationNativeSecretWord.Key)
    (work : FrontM n source P KemSK A) (next : A → FrontM n source P KemSK B)
    (head : FrontPays kdf world stop direction ordinal reference work)
    (tail : ∀ value, FrontFrame kdf world stop direction ordinal (next value)) :
    FrontPays kdf world stop direction ordinal reference (work >>= next) := by
  intro front seen before counter
  rw [front_bind_run]
  constructor
  · simpa only [Nat.add_zero] using isQueryBoundP_bind (head front seen before counter).1
      (fun actual _ => (tail actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2).1)
  · intro result supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨actual, queried, continued⟩ := supported
    have paid := (head front seen before counter).2 actual queried
    have frame := (tail actual.1.1.1.1 actual.1.1.1.2 actual.1.1.2 actual.1.2 actual.2).2 result continued
    have allowance := record_allowance_frame direction ordinal actual.1.2.1.1.server.world.world result.1.2.1.1.server.world.world
      (congrArg Prod.fst frame.1) (congrArg Prod.snd frame.1)
    rw [allowance]
    exact paid

private theorem front_frame_local (work : Front → A × Front) : FrontFrame kdf world stop direction ordinal
    (fun front => pure (work front) : FrontM n source P KemSK A) := by
  intro front seen before counter
  change (pure (((work front, seen), before), counter) : OracleComp AdaptiveCtxDynamicKnownKeys.Spec _).IsQueryBoundP _ 0 ∧ _
  exact ⟨isQueryBoundP_pure _ _ _, fun result held => by
    change result = (((work front, seen), before), counter) at held
    subst result
    exact ⟨rfl, rfl⟩⟩

private theorem front_double_lift_run (work : ServiceM n source P KemSK A)
    (front : Front) (seen : Bool) (before : State n source P KemSK) (counter : Nat) :
    frontRun kdf world stop direction ordinal (StateT.lift (StateT.lift work)) front seen before counter =
      (fun actual => ((((actual.1.1, front), seen), actual.1.2), actual.2)) <$>
        ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal) (work.run before))).run counter) := by
  simp only [frontRun, StateT.run_lift, bind_pure_comp,
    simulateQ_map, StateT.run_map, Functor.map_map]

private theorem front_frame_service (work : ServiceM n source P KemSK A)
    (bounded : ∀ before, (work.run before).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.servicePredicate .seal) 0)
    (frame : ∀ before result, result ∈ support (work.run before) →
      physicalTables result.2 = physicalTables before ∧ result.2.1.1.roots = before.1.1.roots) :
    FrontFrame kdf world stop direction ordinal (StateT.lift (StateT.lift work)) := by
  intro front seen before counter
  rw [front_double_lift_run]
  constructor
  · rw [isQueryBoundP_map_iff]
    exact compiled_service_selected_class_bound kdf world stop direction ordinal _ 0 (bounded before) counter
  · intro result supported
    rw [support_map] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    exact frame before actual.1 (compiled_service_forward_support kdf world stop direction ordinal _ counter actual queried)

private theorem front_frame_hash (request : registration.HashRequest) :
    FrontFrame (n := n) (source := source) (P := P) (KemSK := KemSK) kdf world stop direction ordinal (StateT.lift (StateT.lift (do
      let digest ← responseHash (RegistrationInputs.hashBytes request)
      pure (.Some (RegistrationAuthenticationShared.digestArray digest) : RegistrationServerAdHash.DigestReply)))) := by
  apply front_frame_service
  · intro before
    simp only [StateT.run_bind]
    rw [← Nat.add_zero 0]
    exact isQueryBoundP_bind (RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.response_hash_class .seal _ before)
      (fun _ _ => isQueryBoundP_pure _ _ _)
  · intro before result supported
    simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    have frames : physicalTables actual.2 = physicalTables before := by
      apply physical_world_frame (effects (.inr (.hash (RegistrationInputs.hashBytes request)))) before _ actual queried
      intro reached held
      simp only [effects, capability, publicHash, StateT.run, mem_support_bind_iff] at held
      obtain ⟨reply, _, returned⟩ := held
      simp only [support_pure, Set.mem_singleton_iff] at returned
      subst reached
      rfl
    constructor
    · exact frames
    · rw [responseHash, world_work_run, support_map] at queried
      obtain ⟨_, _, rfl⟩ := queried
      rfl

private theorem front_frame_platform (work : StateT P ProbComp A) :
    FrontFrame (n := n) (source := source) (P := P) (KemSK := KemSK) kdf world stop direction ordinal (StateT.lift (StateT.lift (platformWork work))) := by
  apply front_frame_service
  · exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.platform_class_bound .seal work
  · intro before result supported
    simp only [platformWork, nativeWork, StateT.run, support_map] at supported
    obtain ⟨actual, ⟨native, _, rfl⟩, rfl⟩ := supported
    exact ⟨rfl, rfl⟩

private theorem front_frame_present (keyId : U64) : FrontFrame (n := n) (source := source) (P := P) (KemSK := KemSK) kdf world stop direction ordinal
    (StateT.lift (StateT.lift (worldWork (effects (.inr (.peerPresent keyId)))))) := by
  apply front_frame_service
  · intro before
    rw [world_work_run, isQueryBoundP_map_iff]
    simpa only [RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.worldHash, ite_false] using
      RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.effects_class_bound .seal (.inr (.peerPresent keyId)) before.1.1.server.world.world
  · intro before result supported
    rw [world_work_run, support_map] at supported
    obtain ⟨actual, queried, rfl⟩ := supported
    simp only [effects, capability, StateT.run, support_pure, Set.mem_singleton_iff] at queried
    subst actual
    exact ⟨rfl, rfl⟩

private theorem front_frame_derive
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM n source P KemSK))
    (frames : ∀ request, FrontFrame kdf world stop direction ordinal (hash request))
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    FrontFrame kdf world stop direction ordinal
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
  dsimp only
  split
  · exact front_frame_pure _ _ _ _ _ _
  · exact front_frame_pure _ _ _ _ _ _
  · apply front_frame_bind _ _ _ _ _ _ _ (frames _)
    intro reply
    exact front_frame_pure _ _ _ _ _ _

private theorem front_pays_occupancy
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM n source P KemSK))
    (reserve : FrontM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontM n source P KemSK) Encoded)
    (hashFrame : ∀ request, FrontFrame kdf world stop direction ordinal (hash request))
    (reserveFrame : FrontFrame kdf world stop direction ordinal reserve)
    (finishPays : ∀ control reference initial, FrontPays kdf world stop direction ordinal reference (finish control reference initial))
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup) (occupied : Bool) :
    FrontPays kdf world stop direction ordinal lookup.ready.reference
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control lookup occupied) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
  split
  · exact front_pays_pure _ _ _ _ _ _ _
  · exact front_pays_pure _ _ _ _ _ _ _
  · exact front_pays_pure _ _ _ _ _ _ _
  · apply front_frame_then_pays _ _ _ _ _ _ _ _ (front_frame_derive _ _ _ _ _ hash hashFrame _)
    intro hashed
    split
    · exact front_pays_pure _ _ _ _ _ _ _
    · exact front_pays_pure _ _ _ _ _ _ _
    · exact front_pays_pure _ _ _ _ _ _ _
    · apply front_frame_then_pays _ _ _ _ _ _ _ _ reserveFrame
      intro admitted
      cases admitted with
      | false => exact front_pays_pure _ _ _ _ _ _ _
      | true => exact finishPays _ _ _

private theorem front_pays_pin
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (FrontM n source P KemSK))
    (reserve : FrontM n source P KemSK Bool) (present : U64 → FrontM n source P KemSK Bool)
    (finish : RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.Finish (FrontM n source P KemSK) Encoded)
    (hashFrame : ∀ request, FrontFrame kdf world stop direction ordinal (hash request))
    (reserveFrame : FrontFrame kdf world stop direction ordinal reserve)
    (presentFrame : ∀ keyId, FrontFrame kdf world stop direction ordinal (present keyId))
    (finishPays : ∀ control reference initial, FrontPays kdf world stop direction ordinal reference (finish control reference initial))
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (result : RustM (core.option.Option session.ServerAuthenticationPin)) :
    FrontPays kdf world stop direction ordinal ready.reference
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin hash reserve present finish control ready application result) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases result with
  | fail error => exact front_pays_pure _ _ _ _ _ _ _
  | div => exact front_pays_pure _ _ _ _ _ _ _
  | ok pin => cases pin with
    | none => exact front_pays_pure _ _ _ _ _ _ _
    | some pin =>
      dsimp only
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin
      cases next : pqxdh.server_next_key_id control with
      | fail error => simp only [bind_tc_fail]; exact front_pays_pure _ _ _ _ _ _ _
      | div => simp only [bind_tc_div]; exact front_pays_pure _ _ _ _ _ _ _
      | ok allocated => cases allocated with
        | Err previous => simp only [bind_tc_ok]; exact front_pays_pure _ _ _ _ _ _ _
        | Ok keyId =>
          simp only [bind_tc_ok]
          change FrontPays kdf world stop direction ordinal ready.reference
            (if RegistrationServerSdkSource.preflight application keyId then do
              let occupied ← present keyId
              RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy hash reserve finish control
                ⟨control, pin, ready, application, keyId⟩ occupied
            else pure (.ok none))
          split
          · apply front_frame_then_pays _ _ _ _ _ _ _ _ (presentFrame _)
            intro occupied
            exact front_pays_occupancy _ _ _ _ _ hash reserve finish hashFrame reserveFrame finishPays control _ occupied
          · exact front_pays_pure _ _ _ _ _ _ _

private abbrev BuildResult := RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

private theorem front_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun actual => (f actual.1, actual.2)) <$> work before := by
  change (f <$> work).run before = _
  rw [StateT.run_map]
  rfl

private theorem front_lift_apply {X S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (before : S) :
    (StateT.lift work) before = (fun reply => (reply, before)) <$> work := by
  change (StateT.lift work).run before = _
  rw [StateT.run_lift, bind_pure_comp]

private theorem front_pays_finished (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    FrontPays (n := n) (KemSK := KemSK) kdf world stop direction ordinal reference
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
        (fun control reference initial seen =>
          (fun outcome : Option BuildResult => match outcome with | none => (.div, true) | some reply => (reply, seen)) <$>
            Build.service kdf decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial)
        control reference initial) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
  apply front_pays_then_frame
  · intro front seen before counter
    have run : frontRun kdf world stop direction ordinal (StateT.lift (fun seen =>
        (fun outcome : Option BuildResult => match outcome with | none => (.div, true) | some reply => (reply, seen)) <$>
          Build.service kdf decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial)) front seen before counter =
        (fun actual => let finished : BuildResult × Bool := match actual.1.1 with | none => (.div, true) | some reply => (reply, seen)
          ((((finished.1, front), finished.2), actual.1.2), actual.2)) <$>
          ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
            ((Build.service kdf decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial).run before))).run counter) := by
      simp only [frontRun, StateT.run, front_lift_apply, front_map_apply, simulateQ_map, Functor.map_map]
      rfl
    rw [run]
    constructor
    · rw [isQueryBoundP_map_iff]
      exact compiled_build_service_birth_bound kdf world stop direction ordinal decode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial before counter
    · intro result supported
      rw [support_map] at supported
      obtain ⟨actual, queried, rfl⟩ := supported
      exact compiled_build_service_sender_allowance kdf world stop direction ordinal decode allocation
        (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial before counter actual queried
  · intro outcome
    exact front_frame_local _ _ _ _ _ _

private noncomputable def frontActual (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (fun request => StateT.lift (do
      let digest ← responseHash (RegistrationInputs.hashBytes request)
      pure (.Some (RegistrationAuthenticationShared.digestArray digest) : RegistrationServerAdHash.DigestReply)))
    (fun pin => StateT.lift (pure (.ok (.Some pin))))
    (StateT.lift (platformWork reservePeer))
    (fun keyId => StateT.lift (worldWork (effects (.inr (.peerPresent keyId)))))
    (fun control reference initial seen =>
      (fun outcome : Option BuildResult => match outcome with | none => (.div, true) | some reply => (reply, seen)) <$>
        Build.service (n := n) (KemSK := KemSK) kdf decode allocation
          (RegistrationNativePlatformSourceCompletion.writeWith helper) credential writer control reference initial)

private theorem front_complete_pays
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash (StateT Bool (ServiceM n source P KemSK)))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool)
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (hashFrame : ∀ request, FrontFrame kdf world stop direction ordinal (StateT.lift (hash request)))
    (pinFrame : ∀ value, FrontFrame kdf world stop direction ordinal (StateT.lift (pin value)))
    (reserveFrame : FrontFrame kdf world stop direction ordinal (StateT.lift reserve))
    (presentFrame : ∀ keyId, FrontFrame kdf world stop direction ordinal (StateT.lift (present keyId)))
    (finishPays : ∀ control reference initial, FrontPays kdf world stop direction ordinal reference
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service control reference initial))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    FrontPays kdf world stop direction ordinal ready.reference
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application) := by
  intro front seen before counter
  let work := RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
    (fun request => StateT.lift (hash request)) (StateT.lift (pin front.pin)) (StateT.lift reserve)
    (fun keyId => StateT.lift (present keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service) front.control ready application
  change (frontRun kdf world stop direction ordinal work front seen before counter).IsQueryBoundP _ _ ∧ _
  have paid : FrontPays kdf world stop direction ordinal ready.reference work := by
    dsimp only [work, RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete]
    apply front_frame_then_pays _ _ _ _ _ _ _ _ (pinFrame front.pin)
    intro current
    exact front_pays_pin kdf world stop direction ordinal _ _ _ _ hashFrame reserveFrame presentFrame finishPays
      front.control ready application current
  exact paid front seen before counter

private theorem front_actual_complete_pays (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8) :
    FrontPays (n := n) (KemSK := KemSK) kdf world stop direction ordinal ready.reference
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        (fun request => StateT.lift (do
          let digest ← responseHash (RegistrationInputs.hashBytes request)
          pure (.Some (RegistrationAuthenticationShared.digestArray digest) : RegistrationServerAdHash.DigestReply)))
        (fun pin => StateT.lift (pure (.ok (.Some pin))))
        (StateT.lift (platformWork reservePeer))
        (fun keyId => StateT.lift (worldWork (effects (.inr (.peerPresent keyId)))))
        (fun control reference initial seen =>
          (fun outcome : Option BuildResult => match outcome with | none => (.div, true) | some reply => (reply, seen)) <$>
            Build.service kdf decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
              credential writer control reference initial) ready application) := by
  apply front_complete_pays
  · exact front_frame_hash kdf world stop direction ordinal
  · intro value
    apply front_frame_service
    · intro before
      exact isQueryBoundP_pure _ _ _
    · intro before result supported
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst result
      exact ⟨rfl, rfl⟩
  · exact front_frame_platform kdf world stop direction ordinal reservePeer
  · exact front_frame_present kdf world stop direction ordinal
  · exact front_pays_finished kdf world stop direction ordinal decode allocation credential helper writer

private theorem front_actual_bounds (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (front : Front) (seen : Bool)
    (before : State n source P KemSK) (counter : Nat) :
    (frontRun kdf world stop direction ordinal (frontActual kdf decode allocation credential reservePeer helper writer handle application)
      front seen before counter).IsQueryBoundP (fun query => selectedSealQuery query = true)
      (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
        | none => 0 | some ready => serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference)) ∧
    ∀ result, result ∈ support (frontRun kdf world stop direction ordinal
      (frontActual kdf decode allocation credential reservePeer helper writer handle application) front seen before counter) →
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
        recordAllowance direction ordinal before.1.1.server.world.world +
          (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
            | none => 0 | some ready => birthRoleCredit direction false (before.1.1.roots ready.reference) -
              serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference)) := by
  unfold frontRun frontActual
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front with
  | mk selected current =>
    cases selected with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure]
      exact ⟨isQueryBoundP_pure _ _ _, fun result held => by
        simp only [support_pure, Set.mem_singleton_iff] at held
        subst result
        exact Nat.le_refl _⟩
    | some ready =>
      cases application with
      | none =>
        simp only [StateT.run_pure, simulateQ_pure]
        exact ⟨isQueryBoundP_pure _ _ _, fun result held => by
          simp only [support_pure, Set.mem_singleton_iff] at held
          subst result
          exact Nat.le_add_right _ _⟩
      | some application =>
        simpa only [frontRun] using front_actual_complete_pays kdf world stop direction ordinal decode allocation
          credential reservePeer helper writer ready application current seen before counter

private theorem build_frontend_compiled_run (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (front : Front)
    (before : State n source P KemSK) (counter : Nat) :
    (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Build.frontend kdf decode allocation credential reservePeer helper writer handle application).run front).run before))).run counter =
      (fun actual => ((((if actual.1.1.2 then none else some actual.1.1.1.1), actual.1.1.1.2), actual.1.2), actual.2)) <$>
        frontRun kdf world stop direction ordinal (frontActual kdf decode allocation credential reservePeer helper writer handle application)
          front false before counter := by
  change (simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
    ((Build.frontend kdf decode allocation credential reservePeer helper writer handle application front).run before))).run counter = _
  unfold Build.frontend
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map, frontRun, frontActual]
  rfl

/-- The actual one-use Build frontend has only the initial selected charge of its SAME chosen reference. -/
theorem compiled_build_frontend_birth_bound (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Build.frontend kdf decode allocation credential reservePeer helper writer handle application).run front).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true)
        (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
          | none => 0 | some ready => serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference)) := by
  rw [build_frontend_compiled_run, isQueryBoundP_map_iff]
  exact (front_actual_bounds kdf world stop direction ordinal decode allocation credential reservePeer helper writer handle application front false before counter).1

/-- The SAME reached frontend result retains at most the unspent sender part of that one entering reference credit. -/
theorem compiled_build_frontend_sender_allowance (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (counter : Nat)
    (result : ((Option (RustM (Option (U64 × alloc.vec.Vec U8))) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Build.frontend kdf decode allocation credential reservePeer helper writer handle application).run front).run before))).run counter)) :
    recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤ recordAllowance direction ordinal before.1.1.server.world.world +
      (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
        | none => 0 | some ready => birthRoleCredit direction false (before.1.1.roots ready.reference) -
          serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference)) := by
  rw [build_frontend_compiled_run, support_map] at supported
  obtain ⟨actual, queried, rfl⟩ := supported
  exact (front_actual_bounds kdf world stop direction ordinal decode allocation credential reservePeer helper writer handle application front false before counter).2 actual queried

/-- Selected initial charge and SAME reached physical allowance share the chosen reference's one Server-direction credit. -/
theorem compiled_build_frontend_birth_payment (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK) (counter : Nat)
    (result : ((Option (RustM (Option (U64 × alloc.vec.Vec U8))) ×
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      (((Build.frontend kdf decode allocation credential reservePeer helper writer handle application).run front).run before))).run counter)) :
    (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
      | none => 0 | some ready => serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference)) +
      recordAllowance direction ordinal result.1.2.1.1.server.world.world ≤
        recordAllowance direction ordinal before.1.1.server.world.world +
          (match (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
            | none => 0 | some ready => birthRoleCredit direction false (before.1.1.roots ready.reference)) := by
  have paid := compiled_build_frontend_sender_allowance kdf world stop direction ordinal decode allocation credential reservePeer helper writer
    handle application front before counter result supported
  cases chosen : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front).1 with
  | none => simpa only [chosen, Nat.add_zero, Nat.zero_add] using paid
  | some ready =>
    have split := server_birth_charge_le_role direction ordinal (before.1.1.roots ready.reference)
    simp only [chosen] at paid ⊢
    calc
      _ ≤ serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference) +
          (recordAllowance direction ordinal before.1.1.server.world.world +
            (birthRoleCredit direction false (before.1.1.roots ready.reference) -
              serverBirthSealCharge direction ordinal (before.1.1.roots ready.reference))) := Nat.add_le_add_left paid _
      _ = _ := by rw [Nat.add_left_comm, Nat.add_sub_of_le split]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_bound

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_bound includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_birth_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_sender_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_sender_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_sender_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_service_sender_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_allowance_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_birth_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_build_frontend_sender_allowance]
