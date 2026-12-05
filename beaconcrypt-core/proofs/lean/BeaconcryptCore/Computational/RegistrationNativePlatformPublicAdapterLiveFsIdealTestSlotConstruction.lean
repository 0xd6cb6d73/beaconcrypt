-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept

/-! Actual Create appends its returned owner while retaining every older public route. Bundle may change phase and signing history but retains the full original route metadata. Both controllers commit over their same reached native state, so existing client root associations survive every original outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers (Retains retains_refl)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation (ExistingKernels)
open RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon (OwnerIndices)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A B E : Type} {base : OracleSpec I}

/-- Appending public owners preserves every previously live public kernel, including aliased routes. -/
theorem append_existing (before : Native n source P) (suffix : RegistrationNativeBeaconFrontend.State source) :
    ExistingKernels {before with beacons := before.beacons ++ suffix} before := by
  intro recordOwner current present
  refine ⟨current, ?_, fun _ aligned => aligned⟩
  cases recordOwner with
  | serverPeer identifier => exact present
  | beacon index =>
      cases selected : before.beacons[index]? with
      | none => simp only [kernel, selected, Option.bind_none] at present; cases present
      | some owner =>
          have below := (List.getElem?_eq_some_iff.mp selected).1
          change ((before.beacons ++ suffix)[index]?).bind _ = some current
          rw [List.getElem?_append_left below]
          exact present

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

/-- Every free Create result is the original owner list with exactly its newly returned owner appended. -/
theorem create_append (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source)
    (reached : result ∈ support (BeaconCreate.program (n := n) setup edPin mlPin keyId owners)) :
    ∃ born, result.2 = owners ++ [born] := by
  simp only [BeaconCreate.program, mem_support_bind_iff] at reached
  obtain ⟨identity, _, prekey, _, born, _, worldOwner, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  exact ⟨_, rfl⟩

/-- The actual Create callbacks retain the same public routes and every old live kernel. -/
theorem create_program (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (BeaconCreate.program setup edPin mlPin keyId owners)).run before)) : Retains result.2.1.1 before.1.1 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.scoped_retains _
    (BeaconCreate.QueryAllowed edPin keyId) ?_ _ (BeaconCreate.program_queries setup edPin mlPin keyId owners)
    before result reached
  intro query permitted state actual ran
  rcases permitted with ⟨coin, rfl⟩ | rfl | rfl
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform coin state actual ran
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.server_kernel setup checks representation created.seed
      selected pairs publicKey challenge false (.inl (.inr (.inl .create))) state actual ran
  · exact ⟨RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.world_beacons
        (.inr (.appendOwner keyId edPin .fresh)) state actual ran,
      RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.stable_existing _ _
        (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.append_owner keyId edPin .fresh state actual ran)⟩

/-- Complete Create rejoins the appended owner list over its same reached native state without changing any old live kernel. -/
theorem create_existing (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (reached : result ∈ support ((BeaconCreate.create setup checks representation created selected pairs publicKey challenge
      edPin mlPin keyId).run before)) : ExistingKernels result.2.1.1 before.1.1 := by
  rw [BeaconCreate.create, beacon_work_run, mem_support_bind_iff] at reached
  obtain ⟨actual, called, returned⟩ := reached
  change actual ∈ support (((fun value => (value, envPart (maskNative before.1.1).server.world)) <$>
    simulateQ (BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (BeaconCreate.program setup edPin mlPin keyId (maskNative before.1.1).beacons)).run
        ((maskNative before.1.1, before.1.2), before.2)) at called
  rw [StateT.run_map, support_map] at called
  obtain ⟨middle, executed, rfl⟩ := called
  have transported := create_program setup checks representation created selected pairs publicKey challenge
    edPin mlPin keyId _ _ middle executed
  have raw := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.supported_program _ _ _ middle executed
  obtain ⟨born, appended⟩ := create_append setup edPin mlPin keyId _ middle.1 raw
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  change ExistingKernels {middle.2.1.1 with beacons := middle.1.2} before.1.1
  have final : middle.1.2 = middle.2.1.1.beacons ++ [born] := by
    rw [appended, transported.1]
  rw [final]
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans _ _ _
    (append_existing middle.2.1.1 [born]) transported.2

/-- Actual Create retains every existing client root association, with no premise on the newly allocated owner. -/
theorem create_client
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before.1.1)
    (result : RustM (Option Nat) × State n source P KemSK)
    (reached : result ∈ support ((BeaconCreate.create setup checks representation created selected pairs publicKey challenge
      edPin mlPin keyId).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client result.2.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.1.1 _ held (create_existing setup checks representation created selected pairs publicKey challenge
      edPin mlPin keyId before result reached)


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

/-- The actual free Bundle program retains every public owner route before any byte interpretation. -/
theorem bundle_indices (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (result : RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source)
    (reached : result ∈ support ((BeaconBundle.program (n := n) (E := E) setup index).run owners)) :
    OwnerIndices result.2 = OwnerIndices owners := by
  let environment : RegistrationWorldAgreementCompiler.EnvState Unit := ⟨(), [], [], []⟩
  have operational := BeaconBundle.program_run (E := E) (n := n) (KemSK := KemSK)
    (QueryImpl.id' (RegistrationNativePlatformGenericBundle.Spec E n KemSK)) setup index owners environment
  change simulateQ (QueryImpl.id' _) (((RegistrationNativePlatformGenericBundle.program E setup source index).run owners).run environment) =
    (fun result => (result, environment)) <$> simulateQ (QueryImpl.id' _) ((BeaconBundle.program setup index).run owners) at operational
  simp only [simulateQ_id'] at operational
  have actual : (result, environment) ∈ support
      (((RegistrationNativePlatformGenericBundle.program (n := n) E setup source index).run owners).run environment) := by
    rw [operational, support_map]
    exact ⟨result, reached, rfl⟩
  have metadata := RegistrationNativePlatformBundleMetadata.program setup source index owners environment (result, environment) actual
  have routes := congrArg (List.map (fun owner : RegistrationNativeBeaconFrontend.Owner source => owner.worldOwner)) metadata
  simpa only [OwnerIndices, List.map_map, RegistrationNativeOwnerFields.metadata, Function.comp_def] using routes

variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The actual Bundle program derives its precise coin/hash/owner-advance/writer scope internally. -/
theorem bundle_program (index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (before : State n source P KemSK)
    (result : (RustM (Option (alloc.vec.Vec U8)) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (reached : result ∈ support ((simulateQ (BeaconBundle.handler setup checks representation created selected pairs
      publicKey challenge writer) ((BeaconBundle.program setup index).run owners)).run before)) :
    Retains result.2.1.1 before.1.1 := by
  apply RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.scoped_retains _
    (Allowed (n := n) (E := E) (KemSK := KemSK)) ?_ _ (program_safe setup index owners) before result reached
  intro query permitted state actual ran
  rcases query with (query | query) | query
  · rcases query with coin | request
    · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.uniform coin state actual ran
    · cases request with
      | hash bytes => exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.public_hash bytes state actual ran
      | advanceOwner owner phase => exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.advance_owner owner phase state actual ran
      | _ => exact False.elim permitted
  · exact False.elim permitted
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotDrivers.platform (writer query) state actual ran

/-- The complete actual Bundle commits the same returned owner routes over its freshly reached native state. -/
theorem bundle_existing (index : Nat) (before : State n source P KemSK)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (reached : result ∈ support ((BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge
      writer index).run before)) : ExistingKernels result.2.1.1 before.1.1 := by
  simp only [BeaconBundle.bundle, StateT.run_bind, StateT.run_map, get_native_run, put_native_run, pure_bind,
    map_pure, bind_pure_comp, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  have transported := bundle_program setup checks representation created selected pairs publicKey challenge writer
    index _ _ actual called
  have raw := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.supported_program _ _ _ actual called
  have routes := bundle_indices setup index _ actual.1 raw
  have same : OwnerIndices actual.1.2 = OwnerIndices actual.2.1.1.beacons :=
    routes.trans (congrArg OwnerIndices transported.1).symm
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotWorld.existing_trans _ _ _
    (RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotBeacon.rejoin_existing actual.1.2
      (envPart actual.2.1.1.server.world) actual.2 same) transported.2

/-- Bundle preserves every existing client root association through all phases and arbitrary writer outcomes. -/
theorem bundle_client
    (client : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG CellService.Handle source KemSK)
    (index : Nat) (before : State n source P KemSK)
    (held : RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client before.1.1)
    (result : RustM (Option (alloc.vec.Vec U8)) × State n source P KemSK)
    (reached : result ∈ support ((BeaconBundle.bundle setup checks representation created selected pairs publicKey challenge
      writer index).run before)) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotRecords.Coherent client result.2.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotInstallation.coherent_existing
    client before.1.1 _ held (bundle_existing setup checks representation created selected pairs publicKey challenge
      writer index before result reached)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.append_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.append_existing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.append_existing includes [
  List.getElem?_append_left]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_append

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_append includes [
  mem_support_bind_iff]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component.BeaconCreate.program_queries]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_existing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_append]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.create_existing]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_indices

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_indices includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformBundleMetadata.program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_program

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_program includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotAccept.scoped_retains]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_existing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_existing includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_indices]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_client

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_client includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotConstruction.bundle_existing]
