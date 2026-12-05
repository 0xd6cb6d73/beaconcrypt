-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlRecordHash
import BeaconcryptCore.Computational.RegistrationNativeAdHashCache
/-! Literal shared-ROM hash replies remain in the actual reached opaque H cache under any fixed cell World. The stronger existing coin-only certificates and original forward full-state effect equality supply the native receipt internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleFrames (nativeWorld)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- The literal Server AD callback returns the same cached digest array at its own requested bytes, with every reached H effect retained. -/
theorem ad_hash_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (request : registration.HashRequest) (before after : StateH n source P KemSK)
    (reply : RegistrationServerAdHash.DigestReply)
    (supported : (reply, after) ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((adHashH request).run before))) :
    ∃ digest : CtxRomAuth.CtxDigest,
      reply = .Some (RegistrationAuthenticationShared.digestArray digest) ∧
      sharedCacheH before ≤ sharedCacheH after ∧
      sharedCacheH after ((), RegistrationInputs.hashBytes request) = some digest := by
  simp only [adHashH, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, returned⟩ := supported
  simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at returned
  cases returned
  exact ⟨middle.1, rfl, native_hash_shared_receipt crypto root world stop
    (RegistrationInputs.hashBytes request) before middle called⟩

/-- The actual successful public derive retains the original typed Server resume, the very same descriptor and its consumed AD digest in the reached H cache. -/
theorem derive_ad_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : RegistrationBoundKeySchedule.PublicAd) (before after : StateH n source P KemSK)
    (descriptor : RegistrationBoundKeySchedule.PublicInitial)
    (supported : (.ok (.Ok descriptor), after) ∈ support
      (simulateQ (CellService.impl crypto world stop + CellService.coins)
        ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive adHashH pending).run before))) :
    ∃ (digest : CtxRomAuth.CtxDigest) (initial : registration.ServerInitialKdf),
      (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).resume
        (.Some (RegistrationAuthenticationShared.digestArray digest)) = .ok (.Ok initial) ∧
      RegistrationBoundKeySchedule.publicInitial initial = descriptor ∧
      sharedCacheH before ≤ sharedCacheH after ∧
      sharedCacheH after ((), PqxdhRefinement.absBytes pending.input) = some digest := by
  have requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request =
      .ok (.Single pending.input.to_slice) := rfl
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive, requested,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, called, returned⟩ := supported
  obtain ⟨digest, reply, extended, cached⟩ := ad_hash_shared_receipt crypto root world stop
    (.Single pending.input.to_slice) before middle.2 middle.1 called
  obtain ⟨initial, resumed, _candidate, _application, _digest, _consistent⟩ :=
    RegistrationAd.server_digest_completes_binding
      (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero)
      (RegistrationAuthenticationShared.digestArray digest)
  have publicResumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending
      (.Some (RegistrationAuthenticationShared.digestArray digest)) =
      .ok (.Ok (RegistrationBoundKeySchedule.publicInitial initial)) := by
    rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume, resumed]
    rfl
  rw [reply, publicResumed] at returned
  simp only [StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at returned
  cases returned
  exact ⟨digest, initial, resumed, rfl, extended, cached⟩

/-- The actual frontend hash forwards one literal World request and preserves its exact local owners/environment and complete observation/H poststate. -/
theorem frontend_hash_shared_run (request : registration.HashRequest)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((((frontendObservedH (RegistrationNativeBeaconFrontend.hash request)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet
        (.inr (.hash (RegistrationInputs.hashBytes request))))).run owners).run environment).run before) =
      (fun actual : CtxRomAuth.CtxDigest × (List (Option CellService.Handle) × StateH n source P KemSK) =>
        (((actual.1, owners), environment), actual.2)) <$>
        ((liftObservedH (finishNativeH (worldWorkH
          (effectsH (.inr (.hash (RegistrationInputs.hashBytes request))))))).run before) := by
  unfold frontendObservedH
  simp only [StateT.run]
  change ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    ((fun digest : CtxRomAuth.CtxDigest => ((digest, owners), environment)) <$>
      liftM ((PqxdhRecordLiftInterface.EnvEffects n).query
        (.inr (.hash (RegistrationInputs.hashBytes request)))))).run before) = _
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
  rfl

/-- Every actual frontend hash keeps its own digest at that requested address in the same reached shared cache, with its complete local/base states retained. -/
theorem frontend_hash_shared_receipt
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (request : registration.HashRequest) (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n source P KemSK)
    (result : ((CtxRomAuth.CtxDigest × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option CellService.Handle) × StateH n source P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((((frontendObservedH (RegistrationNativeBeaconFrontend.hash request)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet
          (.inr (.hash (RegistrationInputs.hashBytes request))))).run owners).run environment).run before))) :
    sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧
      sharedCacheH result.2.2 ((), RegistrationInputs.hashBytes request) = some result.1.1.1 := by
  rw [frontend_hash_shared_run, simulateQ_map] at supported
  obtain ⟨actual, called, rfl⟩ := OracleComp.mem_support_map_peel _ _ supported
  exact observed_hash_shared_receipt crypto root world stop (RegistrationInputs.hashBytes request) before actual called

section ControlResponse
open RegistrationResponse
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "M" => RegistrationNativeBeaconFrontend.M n KemSK control RegistrationServerRoleBackend.State

/-- The literal configured response controller performs both original hashes, with the second request exactly its actual AD transcript for every first digest. -/
theorem control_response_hash_program {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pending : registration.BeaconPending) (packet : registration.ResponsePacket) :
    ∃ (request : registration.HashRequest) (adRequest : CtxRomAuth.CtxDigest → registration.HashRequest),
      (simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n)
          (Auxiliary := RegistrationServerRoleBackend.State) setup control)
        (RegistrationResponseExecutor.begin pending (.Some packet)) =
        (do let digest ← (RegistrationNativeBeaconFrontend.hash request : M CtxRomAuth.CtxDigest)
            let adDigest ← (RegistrationNativeBeaconFrontend.hash (adRequest digest) : M CtxRomAuth.CtxDigest)
            pure (.ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet adDigest))))) ∧
      (∀ digest, RegistrationInputs.hashBytes (adRequest digest) = RegistrationResponseExecutor.adPayload pending packet) := by
  classical
  have controlVerified (request : registration.MldsaVerificationRequest) :
      RegistrationAuthenticationShared.verifyMldsa (control).verify request = true := rfl
  obtain ⟨hashState, started, samePending, samePacket, parts, requested, _bytes⟩ := begin_response_some_exact pending packet
  let verifyState (digest : CtxRomAuth.CtxDigest) := (response_hash_some_exact hashState (RegistrationAuthenticationShared.digestArray digest)).choose
  let adState (digest : CtxRomAuth.CtxDigest) := (response_mldsa_gate_exact (verifyState digest) true).choose
  let adRequest (digest : CtxRomAuth.CtxDigest) := (response_ad_hash_request_exact (adState digest)).choose
  refine ⟨.Triple parts, adRequest, ?_, ?_⟩
  · simp only [RegistrationResponseExecutor.begin, started, RegistrationResponseExecutor.continueRejected,
      RegistrationAuthenticationExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
      RegistrationNativeBeaconFrontend.authentication, bind_assoc, pure_bind]
    apply bind_congr
    intro digest
    have verified := (response_hash_some_exact hashState (RegistrationAuthenticationShared.digestArray digest)).choose_spec
    obtain ⟨resumed, pendingSame, packetSame, request, requestRun, _key, _signature, _context, _contextBytes, _inputBytes⟩ := verified
    have gated := (response_mldsa_gate_exact (verifyState digest) true).choose_spec
    obtain ⟨gate, adPending, adPacket, _input⟩ := gated
    have adRequested := (response_ad_hash_request_exact (adState digest)).choose_spec.1
    rw [resumed]
    simp only [requestRun, simulateQ_bind, simulateQ_spec_query, RegistrationNativeBeaconFrontend.authentication,
      controlVerified, pure_bind]
    simp only [ite_true] at gate
    rw [gate]
    change simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup control)
      (RegistrationAuthenticationExecutor.continueWith (adState digest).request fun request => do
        let value ← RegistrationAuthenticationExecutor.Spec.query (.hash request)
        pure (RegistrationResponseExecutor.adResult <$> (adState digest).resume value)) = _
    rw [adRequested]
    simp only [RegistrationAuthenticationExecutor.continueWith, simulateQ_bind, simulateQ_spec_query,
      RegistrationNativeBeaconFrontend.authentication, bind_assoc, pure_bind, simulateQ_pure]
    apply bind_congr
    intro adDigest
    simp only [RegistrationResponseExecutor.ad_accept_exact]
    change (pure (.ok (.Ok (RegistrationResponseExecutor.acceptedResponse (adState digest).pending (adState digest).packet adDigest))) : M (RustM RegistrationResponseExecutor.ResponseResult)) = _
    rw [adPending, pendingSame, samePending, adPacket, packetSame, samePacket]
  · intro digest
    obtain ⟨_resumed, pendingSame, packetSame, _request, _requestRun, _key, _signature, _context,
      _contextBytes, _inputBytes⟩ :=
      (response_hash_some_exact hashState (RegistrationAuthenticationShared.digestArray digest)).choose_spec
    obtain ⟨_gate, adPending, adPacket, input⟩ := (response_mldsa_gate_exact (verifyState digest) true).choose_spec
    have requestedBytes := (response_ad_hash_request_exact (adState digest)).choose_spec.2
    have retainedPending : (verifyState digest).pending = pending := pendingSame.trans samePending
    have retainedPacket : (verifyState digest).packet = packet := packetSame.trans samePacket
    exact (requestedBytes.trans input).trans (by
      rw [retainedPending, retainedPacket]
      rfl)

private theorem restrict_transport {Value : Type}
    (first second : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : first.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld)
    (same : first = second) :
    ∃ safe, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict first allowed =
      RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict second safe := by
  cases same
  exact ⟨allowed, rfl⟩

/-- The actual moved-owner response prefix retains its original two World hashes in order, their actual observation/H poststates and exact AD request bytes. -/
theorem control_prefix_two_hash_run {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK) :
    ∃ (request : registration.HashRequest) (adRequest : CtxRomAuth.CtxDigest → registration.HashRequest),
      (∀ digest, RegistrationInputs.hashBytes (adRequest digest) = RegistrationResponseExecutor.adPayload pending packet) ∧
      let moved := match owners[index]? with
        | none => owners
        | some current => owners.set index {current with phase := .aborted aborted}
      ((((frontendObservedH
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) setup index pending aborted (some packet))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))).run
          owners).run environment).run before) =
        (do let first ← ((liftObservedH (finishNativeH (worldWorkH
              (effectsH (.inr (.hash (RegistrationInputs.hashBytes request))))))).run before)
            let second ← ((liftObservedH (finishNativeH (worldWorkH
              (effectsH (.inr (.hash (RegistrationInputs.hashBytes (adRequest first.1)))))))).run first.2)
            pure (((.ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet second.1)), moved), environment), second.2)) := by
  obtain ⟨request, adRequest, equation, bytes⟩ := control_response_hash_program (n := n) setup pending packet
  refine ⟨request, adRequest, bytes, ?_⟩
  let moved := match owners[index]? with
    | none => owners
    | some current => owners.set index {current with phase := .aborted aborted}
  have sourceRun :
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) setup index pending aborted (some packet)).run
        owners).run environment) =
      (do let first ← liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query
              (.inl (.inr (.hash (RegistrationInputs.hashBytes request)))))
          let second ← liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query
              (.inl (.inr (.hash (RegistrationInputs.hashBytes (adRequest first))))))
          pure (((.ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet second)) : RustM RegistrationResponseExecutor.ResponseResult), moved), environment)) := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare,
      RegistrationNativeBeaconFrontend.updatePhase, StateT.run_bind, StateT.run_modify, pure_bind]
    rw [equation]
    simp only [RegistrationNativeBeaconFrontend.hash, RegistrationNativeBeaconFrontend.effect,
      StateT.run_bind, StateT.run_lift, bind_pure_comp, StateT.run_map,
      Functor.map_map, bind_map_left]
    apply bind_congr
    intro first
    simp only [map_eq_bind_pure_comp]
    apply bind_congr
    intro second
    dsimp only [moved, Function.comp_apply]
    cases selected : owners[index]? <;> rfl
  obtain ⟨safe, compiled⟩ := restrict_transport _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted
      (some packet) owners environment) sourceRun
  refine (congrArg (fun work => ((simulateQ
    (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query)))) work).run before)) compiled).trans ?_
  change ((simulateQ (fun query => liftObservedH (finishNativeH (worldWorkH (effectsH query))))
    (do let first ← liftM ((PqxdhRecordLiftInterface.EnvEffects n).query
          (.inr (.hash (RegistrationInputs.hashBytes request))))
        let second ← liftM ((PqxdhRecordLiftInterface.EnvEffects n).query
          (.inr (.hash (RegistrationInputs.hashBytes (adRequest first)))))
        pure (((.ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet second)) : RustM RegistrationResponseExecutor.ResponseResult), moved), environment))).run before) = _
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  apply bind_congr
  intro first
  apply bind_congr
  intro second
  rfl

/-- The same actual successful response prefix keeps its own AD digest at the exact transcript address in the reached shared cache, after both original hashes. -/
theorem control_prefix_ad_shared_receipt {I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : PqxdhSecretInputKdf.RootOutput)
    (world : CellService.World) (stop : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction → Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State control) (environment : EnvH)
    (before : List (Option CellService.Handle) × StateH n control P KemSK)
    (result : ((RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State control) × EnvH) ×
      (List (Option CellService.Handle) × StateH n control P KemSK))
    (supported : result ∈ support (simulateQ (CellService.impl crypto world stop + CellService.coins)
      ((((frontendObservedH
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) setup index pending aborted (some packet))
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))).run
          owners).run environment).run before))) :
    ∃ digest : CtxRomAuth.CtxDigest,
      result.1.1.1 = .ok (.Ok (RegistrationResponseExecutor.acceptedResponse pending packet digest)) ∧
      sharedCacheH before.2 ≤ sharedCacheH result.2.2 ∧
      sharedCacheH result.2.2 ((), RegistrationResponseExecutor.adPayload pending packet) = some digest := by
  obtain ⟨request, adRequest, bytes, run⟩ := control_prefix_two_hash_run setup index pending aborted packet owners environment before
  rw [run] at supported
  simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff] at supported
  obtain ⟨first, calledFirst, second, calledSecond, returned⟩ := supported
  simp only [mem_support_pure_iff] at returned
  cases returned
  have firstReceipt := observed_hash_shared_receipt crypto root world stop
    (RegistrationInputs.hashBytes request) before first calledFirst
  have secondReceipt := observed_hash_shared_receipt crypto root world stop
    (RegistrationInputs.hashBytes (adRequest first.1)) first.2 second calledSecond
  refine ⟨second.1, rfl, le_trans firstReceipt.1 secondReceipt.1, ?_⟩
  have address := bytes first.1
  rw [← address]
  exact secondReceipt.2

end ControlResponse

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.ad_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.derive_ad_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.derive_ad_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_hash_shared_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_hash_shared_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_hash_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.frontend_hash_shared_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_hash_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_response_hash_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_two_hash_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_two_hash_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_ad_shared_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.control_prefix_ad_shared_receipt
