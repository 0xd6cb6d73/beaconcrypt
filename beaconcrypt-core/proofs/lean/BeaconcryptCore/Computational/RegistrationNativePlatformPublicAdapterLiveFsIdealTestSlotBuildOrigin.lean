-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild

/-! Original frontend gates keep the consumed ready reference through lookup and hashing to the actual service. Only a successful service publication can create a successful public Build reply. The local callback properties are supplied by the actual component, while all original failure, cancellation and admission branches remain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects (SameKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (RootKernel)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial (Hash)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply Finish)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK F Encoded A : Type}

private def Prefix (work : StateT F (StateT Bool (ServiceM n source P KemSK)) A) : Prop :=
  ∀ front seen before result,
    result ∈ support (((work.run front).run seen).run before) → SameKernels result.2.1.1 before.1.1

private def Replied (handle : CellService.Handle) (reply : Reply Encoded) (native : Native n source P) : Prop :=
  ∀ keyId encoded, reply = ok (some (keyId, encoded)) → ∃ current,
    kernel (.serverPeer keyId) native = some current ∧ RootKernel handle .serverToBeacon current

private theorem failed (handle : CellService.Handle) (native : Native n source P) (error : Error) :
    Replied (Encoded := Encoded) handle (.fail error) native := by
  intro keyId encoded successful
  cases successful

private theorem diverged (handle : CellService.Handle) (native : Native n source P) :
    Replied (Encoded := Encoded) handle .div native := by
  intro keyId encoded successful
  cases successful

private theorem absent (handle : CellService.Handle) (native : Native n source P) :
    Replied (Encoded := Encoded) handle (.ok none) native := by
  intro keyId encoded successful
  cases successful

private theorem occupancy_origin
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Prefix (hash request))
    (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Prefix reserve)
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) Encoded)
    (finished : ∀ control reference initial front seen before result,
      result ∈ support (((finish control reference initial).run front).run seen |>.run before) →
        Replied (before.1.1.roots reference) result.1.1.1 result.2.1.1)
    (control : pqxdh.ServerState) (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (occupied : Bool) (front : F) (seen : Bool) (before : State n source P KemSK)
    (result : ((Reply Encoded × F) × Bool) × State n source P KemSK)
    (reached : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
      hash reserve finish control lookup occupied).run front).run seen |>.run before)) :
    Replied (before.1.1.roots lookup.ready.reference) result.1.1.1 result.2.1.1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy at reached
  cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
  | fail error =>
      simp only [resumed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact failed _ _ _
  | div =>
      simp only [resumed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact diverged _ _
  | ok outcome =>
      cases outcome with
      | Err previous =>
          simp only [resumed, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact absent _ _
      | Ok pending =>
          simp only [resumed, StateT.run_bind, mem_support_bind_iff] at reached
          obtain ⟨middle, called, continued⟩ := reached
          have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.derive_fields
            hash hashed pending front seen before middle called
          cases reply : middle.1.1.1 with
          | fail error =>
              simp only [reply, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
              subst result
              exact failed _ _ _
          | div =>
              simp only [reply, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
              subst result
              exact diverged _ _
          | ok outcome =>
              cases outcome with
              | Err previous =>
                  simp only [reply, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
                  subst result
                  exact absent _ _
              | Ok initial =>
                  simp only [reply, StateT.run_bind, mem_support_bind_iff] at continued
                  obtain ⟨allocated, allowed, last⟩ := continued
                  have second := reserved middle.1.1.2 middle.1.2 middle.2 allocated allowed
                  cases admitted : allocated.1.1.1 with
                  | false =>
                      simp only [admitted, Bool.false_eq_true, ite_false, StateT.run_pure,
                        support_pure, Set.mem_singleton_iff] at last
                      subst result
                      exact absent _ _
                  | true =>
                      simp only [admitted, ite_true] at last
                      have roots := second.1.trans fields.1
                      rw [← roots]
                      exact finished control lookup.ready.reference initial allocated.1.1.2 allocated.1.2 allocated.2 result last

private theorem lookup_ready (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (lookup : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup)
    (returned : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application = ok (.Ok lookup)) :
    lookup.ready = ready := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin at returned
  cases next : pqxdh.server_next_key_id control with
  | fail error => simp only [next, bind_tc_fail] at returned; cases returned
  | div => simp only [next, bind_tc_div] at returned; cases returned
  | ok outcome =>
      cases outcome with
      | Err previous => simp only [next, bind_tc_ok] at returned; cases returned
      | Ok keyId =>
          simp only [next, bind_tc_ok] at returned
          cases core.result.Result.Ok.inj (RustM.ok.inj returned)
          rfl

private theorem pin_origin
    (hash : Hash (StateT F (StateT Bool (ServiceM n source P KemSK)))) (hashed : ∀ request, Prefix (hash request))
    (reserve : StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (reserved : Prefix reserve)
    (present : U64 → StateT F (StateT Bool (ServiceM n source P KemSK)) Bool) (read : ∀ keyId, Prefix (present keyId))
    (finish : Finish (StateT F (StateT Bool (ServiceM n source P KemSK))) Encoded)
    (finished : ∀ control reference initial front seen before result,
      result ∈ support (((finish control reference initial).run front).run seen |>.run before) →
        Replied (before.1.1.roots reference) result.1.1.1 result.2.1.1)
    (control : pqxdh.ServerState) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (pinReply : RustM (core.option.Option session.ServerAuthenticationPin))
    (front : F) (seen : Bool) (before : State n source P KemSK)
    (result : ((Reply Encoded × F) × Bool) × State n source P KemSK)
    (reached : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      hash reserve present finish control ready application pinReply).run front).run seen |>.run before)) :
    Replied (before.1.1.roots ready.reference) result.1.1.1 result.2.1.1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin at reached
  cases pinReply with
  | fail error =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact failed _ _ _
  | div =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact diverged _ _
  | ok optional =>
      cases optional with
      | none =>
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          exact absent _ _
      | some pin =>
          cases begun : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin control pin ready application with
          | fail error =>
              simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact failed _ _ _
          | div =>
              simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              exact diverged _ _
          | ok outcome =>
              cases outcome with
              | Err previous =>
                  simp only [begun, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
                  subst result
                  exact absent _ _
              | Ok lookup =>
                  have sameReady := lookup_ready control pin ready application lookup begun
                  by_cases fits : RegistrationServerSdkSource.preflight application lookup.keyId = true
                  · simp only [begun, fits, ite_true, StateT.run_bind, mem_support_bind_iff] at reached
                    obtain ⟨middle, called, continued⟩ := reached
                    have fields := read lookup.keyId front seen before middle called
                    have linked := occupancy_origin hash hashed reserve reserved finish finished control lookup middle.1.1.1
                      middle.1.1.2 middle.1.2 middle.2 result continued
                    rw [sameReady] at linked
                    rw [fields.1] at linked
                    exact linked
                  · simp only [begun, fits, Bool.false_eq_true, ite_false, StateT.run_pure,
                      support_pure, Set.mem_singleton_iff] at reached
                    subst result
                    exact absent _ _

private def LowerPrefix (work : StateT Bool (ServiceM n source P KemSK) A) : Prop :=
  ∀ seen before result, result ∈ support ((work.run seen).run before) → SameKernels result.2.1.1 before.1.1

private theorem lift_prefix (work : StateT Bool (ServiceM n source P KemSK) A) (body : LowerPrefix work) :
    Prefix (StateT.lift work : StateT F (StateT Bool (ServiceM n source P KemSK)) A) := by
  intro front seen before result reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, called, same⟩ := reached
  subst result
  exact body seen before middle called

private theorem finished_origin
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (completed : ∀ control reference initial seen before result,
      result ∈ support (((service control reference initial).run seen).run before) →
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.ReplyAt (before.1.1.roots reference) result.1.1 result.2.1.1)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool)
    (before : State n source P KemSK)
    (result : ((Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × Bool) × State n source P KemSK)
    (reached : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service
      control reference initial).run front).run seen |>.run before)) :
    Replied (before.1.1.roots reference) result.1.1.1 result.2.1.1 := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished at reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨lifted, called, returned⟩ := reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at called
  obtain ⟨actual, ran, same⟩ := called
  subst lifted
  change result ∈ support (pure ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit actual.1.1 front,
    actual.1.2), actual.2)) at returned
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  intro keyId encoded successful
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.commit_fields _ _ _ _
    (completed control reference initial seen before actual ran) keyId encoded successful

private theorem complete_origin
    (hash : Hash (StateT Bool (ServiceM n source P KemSK))) (hashed : ∀ request, LowerPrefix (hash request))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : ∀ value, LowerPrefix (pin value))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (reserved : LowerPrefix reserve)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool) (read : ∀ keyId, LowerPrefix (present keyId))
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (completed : ∀ control reference initial seen before result,
      result ∈ support (((service control reference initial).run seen).run before) →
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.ReplyAt (before.1.1.roots reference) result.1.1 result.2.1.1)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool)
    (before : State n source P KemSK)
    (result : ((Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × Bool) × State n source P KemSK)
    (reached : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
      hash pin reserve present service ready application).run front).run seen |>.run before)) :
    Replied (before.1.1.roots ready.reference) result.1.1.1 result.2.1.1 := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run] at reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  have fields := pinned front.pin seen before middle called
  have linked := pin_origin (fun request => StateT.lift (hash request)) (fun request => lift_prefix _ (hashed request))
    (StateT.lift reserve) (lift_prefix _ reserved) (fun keyId => StateT.lift (present keyId))
    (fun keyId => lift_prefix _ (read keyId))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished service)
    (finished_origin service completed) front.control ready application middle.1.1 front middle.1.2 middle.2 result continued
  rw [fields.1] at linked
  exact linked

private theorem take_present (handle : Nat) (front current : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front = (some ready, current)) :
    front.sessions[handle]? = some (some ready) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at taken
  cases found : front.sessions[handle]? with
  | none => simp only [found] at taken; cases taken
  | some entry =>
      cases entry with
      | none => simp only [found] at taken; cases taken
      | some value =>
          simp only [found] at taken
          have same := Option.some.inj (congrArg Prod.fst taken)
          cases same
          rfl

private theorem build_origin
    (hash : Hash (StateT Bool (ServiceM n source P KemSK))) (hashed : ∀ request, LowerPrefix (hash request))
    (pin : session.ServerAuthenticationPin → StateT Bool (ServiceM n source P KemSK) (RustM (core.option.Option session.ServerAuthenticationPin)))
    (pinned : ∀ value, LowerPrefix (pin value))
    (reserve : StateT Bool (ServiceM n source P KemSK) Bool) (reserved : LowerPrefix reserve)
    (present : U64 → StateT Bool (ServiceM n source P KemSK) Bool) (read : ∀ keyId, LowerPrefix (present keyId))
    (service : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.Service
      (StateT Bool (ServiceM n source P KemSK)) Encoded)
    (completed : ∀ control reference initial seen before result,
      result ∈ support (((service control reference initial).run seen).run before) →
        RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.ReplyAt (before.1.1.roots reference) result.1.1 result.2.1.1)
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) (seen : Bool)
    (before : State n source P KemSK)
    (result : ((Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × Bool) × State n source P KemSK)
    (reached : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      hash pin reserve present service handle application).run front).run seen |>.run before)) :
    ∀ keyId encoded, result.1.1.1 = ok (some (keyId, encoded)) → ∃ ready current,
      front.sessions[handle]? = some (some ready) ∧ kernel (.serverPeer keyId) result.2.1.1 = some current ∧
        RootKernel (before.1.1.roots ready.reference) .serverToBeacon current := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run] at reached
  cases taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle front with
  | mk optional current =>
      cases optional with
      | none =>
          simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
          subst result
          intro keyId encoded successful
          cases successful
      | some ready =>
          cases application with
          | none =>
              simp only [taken, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
              subst result
              intro keyId encoded successful
              cases successful
          | some application =>
              simp only [taken] at reached
              have linked := complete_origin hash hashed pin pinned reserve reserved present read service completed
                ready application current seen before result reached
              intro keyId encoded successful
              obtain ⟨kernel, located, aligned⟩ := linked keyId encoded successful
              exact ⟨ready, kernel, take_present handle front current ready taken, located, aligned⟩

private theorem native_prefix (work : ServiceM n source P KemSK A)
    (body : ∀ before result, result ∈ support (work.run before) → SameKernels result.2.1.1 before.1.1) :
    LowerPrefix (StateT.lift work : StateT Bool (ServiceM n source P KemSK) A) := by
  intro seen before result reached
  simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at reached
  obtain ⟨middle, called, same⟩ := reached
  subst result
  exact body before middle called

variable {E : Type}

/-- A successful actual frontend reply comes from the consumed ready token and the same reference-root service installation, with no success premise on any callback. -/
theorem frontend_root (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : State n source P KemSK)
    (result : (Option (RustM (Option (U64 × alloc.vec.Vec U8))) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × State n source P KemSK)
    (reached : result ∈ support (((Build.frontend crypto decode allocation credential reservePeer helper writer handle application).run front).run before))
    (keyId : U64) (encoded : alloc.vec.Vec U8) (successful : result.1.1 = some (ok (some (keyId, encoded)))) :
    ∃ ready current, front.sessions[handle]? = some (some ready) ∧
      kernel (.serverPeer keyId) result.2.1.1 = some current ∧ RootKernel (before.1.1.roots ready.reference) .serverToBeacon current := by
  change result ∈ support (((do
    let finished ← ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
      (m := StateT Bool (ServiceM n source P KemSK)) (Encoded := alloc.vec.Vec U8)
      _ _ _ _ _ handle application).run front).run false
    pure ((if finished.2 then none else some finished.1.1), finished.1.2)) :
      ServiceM n source P KemSK _).run before) at reached
  rw [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨finished, called, returned⟩ := reached
  have origin : ∀ keyId encoded, finished.1.1.1 = ok (some (keyId, encoded)) → ∃ ready current,
      front.sessions[handle]? = some (some ready) ∧ kernel (.serverPeer keyId) finished.2.1.1 = some current ∧
        RootKernel (before.1.1.roots ready.reference) .serverToBeacon current := by
    apply build_origin _ ?_ _ ?_ _ ?_ _ ?_ _ ?_ handle application front false before finished called
    · intro request
      apply native_prefix _ ?_
      intro state actual ran
      change actual ∈ support ((do
        let digest ← responseHash (RegistrationInputs.hashBytes request)
        pure (.Some (RegistrationAuthenticationShared.digestArray digest)) :
          ServiceM n source P KemSK RegistrationServerAdHash.DigestReply).run state) at ran
      simp only [StateT.run_bind, mem_support_bind_iff] at ran
      obtain ⟨digest, got, returned⟩ := ran
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
      subst actual
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInitial.response_hash _ state
        ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ digest got
    · intro pin
      apply native_prefix _ ?_
      intro state actual ran
      change actual ∈ support (pure (.ok (.Some pin), state) : OracleComp ServiceSpec _) at ran
      simp only [support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩
    · apply native_prefix _ ?_
      intro state actual ran
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotEffects.platform reservePeer state
        ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩ actual ran
    · intro keyId
      apply native_prefix _ ?_
      intro state actual ran
      change actual ∈ support ((worldWork (effects (.inr (.peerPresent keyId)))).run state) at ran
      rw [world_work_run] at ran
      simp only [effects, capability, StateT.run, map_pure, support_pure, Set.mem_singleton_iff] at ran
      subst actual
      exact ⟨rfl, (fun _ => rfl), rfl, rfl, rfl⟩
    · intro control reference initial seen state actual ran
      change actual ∈ support (((_ : _ → _) <$>
        Build.service crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
          credential writer control reference initial).run state) at ran
      rw [StateT.run_map, support_map] at ran
      obtain ⟨called, serviceCalled, rfl⟩ := ran
      have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields
        crypto decode allocation (RegistrationNativePlatformSourceCompletion.writeWith helper)
        credential writer control reference initial state called serviceCalled
      cases outcome : called.1 with
      | none =>
          simp only [outcome]
          intro published impossible
          cases impossible
      | some value =>
          simp only [outcome]
          intro published reply
          exact fields.2.2 published (outcome.trans (congrArg some reply))
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  apply origin keyId encoded
  cases flag : finished.1.2 with
  | false =>
      simp only [flag, Bool.false_eq_true, ite_false] at successful
      exact Option.some.inj successful
  | true =>
      simp only [flag, ite_true] at successful
      cases successful

/-- Complete actual Build links its successful public key to the pre-call consumed token root after the original fresh-state frontend merge. -/
theorem build_root (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) (before : State n source P KemSK)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (reached : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before))
    (keyId : U64) (encoded : alloc.vec.Vec U8) (successful : result.1 = some (ok (some (keyId, encoded)))) :
    ∃ ready current, before.1.1.server.sessions[handle]? = some (some ready) ∧
      kernel (.serverPeer keyId) result.2.1.1 = some current ∧ RootKernel (before.1.1.roots ready.reference) .serverToBeacon current := by
  rw [Build.build_run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact frontend_root crypto decode allocation credential reservePeer helper writer handle application
    (frontendPart (maskNative before.1.1).server) ((maskNative before.1.1, before.1.2), before.2)
    actual called keyId encoded successful

open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords (Coherent)

/-- The actual public Build outcome and pre-call token view preserve the client/native selected-root association, with every original refusal and cancellation retained. -/
theorem build_client (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential source) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (client : StateG CellService.Handle source KemSK) (before : State n source P KemSK)
    (held : Coherent client before.1.1)
    (result : Option (RustM (Option (U64 × alloc.vec.Vec U8))) × State n source P KemSK)
    (reached : result ∈ support ((Build.build crypto decode allocation credential reservePeer helper writer handle application).run before)) :
    Coherent {client with roots := match result.1 with
      | some (.ok (some published)) => Function.update client.roots (.serverPeer published.1)
          (((view before.1.1).tokens handle).map fun rootHandle => ⟨.server, rootHandle, some handle⟩)
      | _ => client.roots} result.2.1.1 := by
  have fields := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuild.build_fields
    crypto decode allocation credential reservePeer helper writer handle application before result reached
  have prior := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.1.1 result.2.1.1 held fields.2
  cases outcomeEq : result.1 with
  | none => exact prior
  | some value =>
      cases value with
      | fail error => exact prior
      | div => exact prior
      | ok optional =>
          cases optional with
          | none => exact prior
          | some published =>
              rcases published with ⟨keyId, encoded⟩
              apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_update
                client result.2.1.1 prior (.serverPeer keyId)
                (((view before.1.1).tokens handle).map fun rootHandle => ⟨.server, rootHandle, some handle⟩)
              intro value present selected
              obtain ⟨ready, current, taken, located, aligned⟩ := build_root crypto decode allocation credential reservePeer
                helper writer handle application before result reached keyId encoded outcomeEq
              change (((before.1.1.server.sessions[handle]?).join.map fun token => before.1.1.roots token.reference).map
                fun rootHandle => ⟨.server, rootHandle, some handle⟩) = some value at present
              rw [taken] at present
              change some ⟨.server, before.1.1.roots ready.reference, some handle⟩ = some value at present
              cases Option.some.inj present
              exact ⟨current, located, aligned selected⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin




/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.frontend_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.frontend_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.frontend_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotService.service_fields]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_root includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.frontend_root]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBuildOrigin.build_root]
