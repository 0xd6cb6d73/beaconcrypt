-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBuild

/-! The original Bundle controller uses only its actual coin, hash, owner-advance and configured writer callbacks. A private restriction is established from that unchanged program internally, then its actual owner merge preserves the Server floor over the same reached Native. All original failures, owner phases and arbitrary writer outcomes remain present. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I A B : Type} {base : OracleSpec I}

private abbrev Spec := RegistrationNativePlatformGenericBundle.Spec E n KemSK
private abbrev OwnerM (A : Type) := StateT (RegistrationNativeBeaconFrontend.State source)
  (OracleComp (Spec (n := n) (E := E) (KemSK := KemSK))) A

private def Allowed : (Spec (n := n) (E := E) (KemSK := KemSK)).Domain → Prop
  | .inl (.inl (.inl _)) => True
  | .inl (.inl (.inr (.hash _))) => True
  | .inl (.inl (.inr (.advanceOwner _ _))) => True
  | .inr _ => True
  | _ => False

private def Safe (work : OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK) A) : Prop :=
  ∀ owners, AllQueriesSatisfy (work.run owners) (Allowed (n := n) (E := E) (KemSK := KemSK))

private theorem safe_pure (value : A) : Safe (pure value : OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK) A) := by
  intro owners
  exact allQueriesSatisfy_pure _ _

private theorem safe_state (update : RegistrationNativeBeaconFrontend.State source → A × RegistrationNativeBeaconFrontend.State source) :
    Safe (fun owners => pure (update owners) : OwnerM (n := n) (E := E) (KemSK := KemSK) A) := by
  intro owners
  exact allQueriesSatisfy_pure _ _

private theorem safe_bind (work : OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK) A)
    (next : A → OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK) B)
    (body : Safe work) (tail : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro owners
  exact allQueriesSatisfy_bind (body owners) (fun result => tail result.1 result.2)

private theorem safe_lift (work : OracleComp (Spec (n := n) (E := E) (KemSK := KemSK)) A)
    (body : AllQueriesSatisfy work (Allowed (n := n) (E := E) (KemSK := KemSK))) :
    Safe (StateT.lift work : OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK) A) := by
  intro owners
  exact allQueriesSatisfy_bind body (fun _ => allQueriesSatisfy_pure _ _)

private theorem scoped_simulate {J : Type} {spec : OracleSpec J} (work : OracleComp spec A)
    (impl : QueryImpl spec (OracleComp (Spec (n := n) (E := E) (KemSK := KemSK))))
    (body : ∀ query, AllQueriesSatisfy (impl query) (Allowed (n := n) (E := E) (KemSK := KemSK))) : AllQueriesSatisfy (simulateQ impl work) (Allowed (n := n) (E := E) (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      simpa only [simulateQ_bind, simulateQ_spec_query] using allQueriesSatisfy_bind (body query) ih

private theorem sample_safe (work : ProbComp A) :
    Safe (simulateQ (fun query => StateT.lift
      (liftM ((Spec (n := n) (E := E) (KemSK := KemSK)).query (.inl (.inl (.inl query)))) :
        OracleComp (Spec (n := n) (E := E) (KemSK := KemSK)) (unifSpec.Range query))) work :
          OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK) A) := by
  intro owners
  induction work using OracleComp.inductionOn generalizing owners with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, StateT.run_lift]
      apply allQueriesSatisfy_bind
      · exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) (fun _ => allQueriesSatisfy_pure _ _)
      · intro result
        exact ih result.1 result.2

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)

private theorem outgoing_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (query : RegistrationBeaconInitExecutor.Spec.Domain) :
    Safe (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner query) := by
  rcases query with query | request
  · cases query with
    | hash request =>
        apply safe_lift
        exact (allQueriesSatisfy_query_iff _ _).mpr trivial
    | sign key message signature => exact safe_pure _
  · simp only [Component.BeaconBundle.outgoing]
    split
    · apply safe_bind _ _ (safe_state _)
      intro _
      exact safe_pure _
    · exact safe_pure _

private theorem encoder_safe (view : registration.InitView) :
    Safe (Component.BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK) view) := by
  apply safe_lift
  apply scoped_simulate
  intro query
  exact (allQueriesSatisfy_query_iff _ _).mpr trivial

private theorem continue_safe {Input Encoded : Type} (action : RustM Input)
    (next : Input → OwnerM (n := n) (source := source) (E := E) (KemSK := KemSK)
      (RustM (RegistrationBeaconInitExecutor.Result Encoded))) (tail : ∀ value, Safe (next value)) :
    Safe (RegistrationNativePlatformBeaconPublication.continueWith action next) := by
  cases action with
  | fail error => exact safe_pure _
  | div => exact safe_pure _
  | ok value => exact tail value

private theorem ready_safe (pending : registration.BeaconInitReady) :
    Safe (RegistrationNativePlatformBeaconPublication.ready
      (Component.BeaconBundle.encoder (n := n) (source := source) (E := E) (KemSK := KemSK)) pending) := by
  apply continue_safe
  intro view
  apply safe_bind _ _ (encoder_safe view)
  intro encoded
  exact safe_pure _

private theorem hash_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (pending : registration.BeaconInitHash) :
    Safe (RegistrationNativePlatformBeaconPublication.fromHash (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
      (Component.BeaconBundle.encoder (n := n)) pending) := by
  apply continue_safe
  intro request
  apply safe_bind _ _ (outgoing_safe setup index owner (.inl (.hash request)))
  intro digest
  apply continue_safe
  intro effect
  cases effect <;> first | exact safe_pure _ | exact ready_safe _

private theorem ed_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (pending : registration.BeaconEd25519Signing) :
    Safe (RegistrationNativePlatformBeaconPublication.fromEd (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
      (Component.BeaconBundle.encoder (n := n)) pending) := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd]
  apply continue_safe
  intro request
  apply safe_bind _ _ (outgoing_safe setup index owner (.inr request))
  intro reply
  cases actual : pending.resume reply with
  | fail error => exact safe_pure _
  | div => exact safe_pure _
  | ok effect =>
      cases effect with
      | Rejected previous => exact safe_pure _
      | Ed25519SigningRequested next => exact ed_safe index owner next
      | HashRequested selected => exact hash_safe setup index owner selected
      | _ => exact safe_pure _
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank pending reply next actual

private theorem begin_safe (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source)
    (control : pqxdh.BeaconFresh) (inputs : pqxdh.BeaconStartInputs) (coins : pqxdh.BeaconCoins)
    (pin : session.ServerAuthenticationPin) :
    Safe (RegistrationNativePlatformBeaconPublication.begin (Component.BeaconBundle.outgoing (n := n) (E := E) setup index owner)
      (Component.BeaconBundle.encoder (n := n)) control inputs coins pin) := by
  apply continue_safe
  intro effect
  cases effect <;> first | exact safe_pure _ | exact ed_safe setup index owner _

private theorem program_safe (index : Nat) :
    Safe (Component.BeaconBundle.program (n := n) (source := source) (E := E) setup index) := by
  apply safe_bind _ _ (safe_state _)
  intro owners
  cases selected : owners[index]? with
  | none => exact safe_pure _
  | some owner =>
      cases phase : owner.phase <;> simp only [phase]
      all_goals first
      | exact safe_pure _
      | apply safe_bind _ _ (sample_safe _)
        intro oneTime
        apply safe_bind _ _ (begin_safe setup index owner _ _ _ _)
        intro published
        cases published with
        | fail error => exact safe_pure _
        | div => exact safe_pure _
        | ok outcome =>
            cases outcome with
            | Err previous => exact safe_pure _
            | Ok finished =>
                apply safe_bind _ _ (safe_state _)
                intro _
                refine safe_bind _ _ ?_ ?_
                · apply safe_lift
                  exact (allQueriesSatisfy_query_iff _ _).mpr trivial
                · intro _
                  exact safe_pure _
      | apply safe_bind _ _ (safe_pure _)
        intro oneTime
        apply safe_bind _ _ (begin_safe setup index owner _ _ _ _)
        intro published
        cases published with
        | fail error => exact safe_pure _
        | div => exact safe_pure _
        | ok outcome =>
            cases outcome with
            | Err previous => exact safe_pure _
            | Ok finished =>
                apply safe_bind _ _ (safe_state _)
                intro _
                refine safe_bind _ _ ?_ ?_
                · apply safe_lift
                  exact (allQueriesSatisfy_query_iff _ _).mpr trivial
                · intro _
                  exact safe_pure _

variable (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private theorem query_floor (query : (Spec (n := n) (E := E) (KemSK := KemSK)).Domain)
    (allowed : Allowed (n := n) (E := E) (KemSK := KemSK) query)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (Spec (n := n) (E := E) (KemSK := KemSK)).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconBundle.handler setup checks representation created
      selected pairs publicKey challenge writer query).run before)) : ServerFloorH result.2.1.1 := by
  rcases query with (query | query) | query
  · rcases query with coin | request
    · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform coin before held result reached
    · cases request with
      | hash bytes => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash bytes before held result reached
      | advanceOwner owner phase => exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.advance_owner owner phase before held result reached
      | _ => exact False.elim allowed
  · exact False.elim allowed
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform (writer query) before held result reached

private theorem restricted_floor (work : OracleComp (Spec (n := n) (E := E) (KemSK := KemSK)) A)
    (scope : AllQueriesSatisfy work (Allowed (n := n) (E := E) (KemSK := KemSK)))
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (Component.BeaconBundle.handler setup checks representation created
      selected pairs publicKey challenge writer) work).run before)) : ServerFloorH result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      obtain ⟨allowed, tail⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp scope
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have entered := query_floor setup checks representation created selected pairs publicKey challenge writer
        query allowed before held middle called
      exact ih middle.1 (tail middle.1) middle.2 entered result continued

/-- The actual original Bundle program supplies its narrow concrete callback restriction internally. -/
theorem program_floor (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (Component.BeaconBundle.handler setup checks representation created
      selected pairs publicKey challenge writer) ((Component.BeaconBundle.program setup index).run owners)).run before)) :
    ServerFloorH result.2.1.1 := by
  exact restricted_floor setup checks representation created selected pairs publicKey challenge writer
    _ (program_safe setup index owners) before held result reached

/-- Complete actual Bundle commits only its returned owners over the same reached Native and preserves the Server floor. -/
theorem bundle_floor (index : Nat) (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconBundle.bundle setup checks representation created
      selected pairs publicKey challenge writer index).run before)) : ServerFloorH result.2.1.1 := by
  simp only [Component.BeaconBundle.bundle, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨entered, got, executed, ran, current, read, stored, put, returned⟩ := reached
  have enteredFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native before held entered got).2
  have executedFloor := program_floor setup checks representation created selected pairs publicKey challenge writer
    index entered.1.beacons entered.2 enteredFloor executed ran
  have currentFloor := (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.get_native executed.2 executedFloor current read).1
  have storedFloor := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native
    ({current.1 with beacons := executed.1.2} : Native n source P) currentFloor current.2 stored put
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact storedFloor

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.program_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.program_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.program_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.uniform,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.public_hash,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorWorld.advance_owner,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.platform]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.bundle_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.bundle_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.bundle_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBundle.program_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorEffects.put_native]
