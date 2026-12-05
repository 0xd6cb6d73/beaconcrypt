-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBuildMethodAllowance
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsBuildBody

/-! Known-key seals and the produced-frame journal through the body of a Server Build. A known-key seal is a CTX query on the known-key side whose request is a seal; it is exactly the query that raises the second seal counter of the counted random CTX source. At the cell-service level such a query is a forwarded known-key seal request.

The body of a Build (the root schedule, the first record, publication and installation) issues at most one known-key seal: the first record seals once with the material that the schedule derived from the token's root handle, and only known material makes that seal a known-key seal. Every other part of the body uses hashes, coins, cells and platform work only. Most of these zero bounds follow from the existing hash-class bounds, because a known-key seal is counted in the hash class; the response hash is the one leaf whose hash-class cost is not zero, and it is a selected hash, so it is proved directly.

After the actual cell evaluation, the material of a successful schedule is the evaluated birth material of the entering root handle. For the hidden root at the hidden coordinate this material is hidden, so the complete compiled body has known-seal charge `knownBirthCharge`, which is zero there.

That the body also keeps the produced-frame journal is proved in the companion frame module. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCtxBounds (servicePredicate sealingCost build_initial_exact_class
  build_schedule_class build_signing_class build_response_writer_class build_after_install_class)
open RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence (serverBirthSealCharge birthInitialCharge
  compiled_server_schedule_birth_origin evaluated_server_birth_charge)
open RegistrationNativePlatformPublicAdapterLiveFsCtxInitialSlotPending (Pending)
open CtxRomAuth AdaptiveCtxReceive

/-- A known-key seal at the final CTX interface: the query that raises the known-seal counter. -/
def knownSealQuery : AdaptiveCtxDynamicKnownKeys.Spec.Domain → Prop
  | .inl _ => False
  | .inr known => AdaptiveCtxQueryBounds.SourceSeal known.request

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSealQuery' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSealQuery

instance knownSealQueryDecidable : DecidablePred knownSealQuery := fun query => by
  cases query <;> dsimp only [knownSealQuery] <;> infer_instance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSealQueryDecidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSealQueryDecidable

/-- A known-key seal before the compiler assigns its private known-history index. -/
def knownSeal : Known.Spec.Domain → Prop
  | .inl _ => False
  | .inr known => AdaptiveCtxQueryBounds.SourceSeal known.request

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSeal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSeal

instance knownSealDecidable : DecidablePred knownSeal := fun query => by
  cases query <;> dsimp only [knownSeal] <;> infer_instance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSealDecidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownSealDecidable

/-- A forwarded known-key seal at the cell-service interface; cell queries are never known-key seals. -/
def serviceKnown : ServiceSpec.Domain → Prop
  | .inl _ => False
  | .inr query => knownSeal query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.serviceKnown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.serviceKnown

instance serviceKnownDecidable : DecidablePred serviceKnown := fun query => by
  cases query <;> dsimp only [serviceKnown] <;> infer_instance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.serviceKnownDecidable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.serviceKnownDecidable

/-- Every forwarded known-key seal is counted in the existing hash class. -/
theorem service_known_hash (query : ServiceSpec.Domain) (known : serviceKnown query) :
    servicePredicate .hash query := by
  rcases query with cell | (selected | entry)
  · exact known.elim
  · exact known.elim
  · show AdaptiveCtxQueryBounds.SourceWork entry.request
    intro uniform
    rcases entry with ⟨key, decode, request⟩
    rcases request with ((coin | (hash | input)) | raw)
    · exact known
    · exact known
    · exact uniform
    · exact known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.service_known_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.service_known_hash

private theorem compiler_known_step (query : Known.Spec.Domain) (next : Nat) :
    ((Known.compiler query).run next).IsQueryBoundP knownSealQuery (if knownSeal query then 1 else 0) := by
  cases query <;> simp only [Known.compiler, StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  all_goals apply (isQueryBoundP_query_iff _ _ _).mpr
  all_goals intro counted
  all_goals simp_all [knownSeal, knownSealQuery]

private theorem coin_known_zero {A : Type} (work : ProbComp A) :
    (simulateQ Known.coin work).IsQueryBoundP knownSeal 0 := by
  apply RawCtxSourceOpen.simulate_bound Known.coin (fun _ => False) knownSeal work 0 (isQueryBoundP_false _ 0)
  intro query
  simp [Known.coin, knownSeal]

/-- A service-level known-seal bound survives the actual cell evaluation and the Known compiler. -/
theorem compiled_known_bound (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (world : CellService.World)
    (stop : Direction → Nat) (direction : Direction) (ordinal : Nat) {A : Type}
    (work : OracleComp ServiceSpec A) (bound : Nat) (bounded : work.IsQueryBoundP serviceKnown bound)
    (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal) work)).run counter).IsQueryBoundP
      knownSealQuery bound := by
  have evaluated : (simulateQ (evaluateCells kdf world stop direction ordinal) work).IsQueryBoundP knownSeal bound := by
    apply RawCtxSourceOpen.simulate_bound _ serviceKnown knownSeal work bound bounded
    intro query
    cases query with
    | inl cell =>
      change (simulateQ Known.coin _).IsQueryBoundP knownSeal 0
      exact coin_known_zero _
    | inr query =>
      change OracleComp.IsQueryBoundP (Known.Spec.query query : OracleComp Known.Spec (Known.Spec.Range query))
        knownSeal _
      apply (isQueryBoundP_query_iff _ _ _).mpr
      intro counted
      simp [serviceKnown, counted]
  exact evaluated.simulateQ_run_StateT_of_step compiler_known_step counter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.compiled_known_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.compiled_known_bound

/-- Forwarding a literal CTX program keeps its known-seal count. -/
theorem ctx_known_bound {A : Type} (work : OracleComp Known.Spec A) (bound : Nat)
    (bounded : work.IsQueryBoundP knownSeal bound) :
    (simulateQ ctxQueries work).IsQueryBoundP serviceKnown bound := by
  apply RawCtxSourceOpen.simulate_bound ctxQueries knownSeal serviceKnown work bound bounded
  intro query
  simp only [ctxQueries, isQueryBoundP_query_iff, serviceKnown]
  intro counted
  simp only [counted, ite_true, Nat.zero_lt_succ]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.ctx_known_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.ctx_known_bound

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK K E A : Type}

/-- The response hash is a selected hash: it issues no known-key seal. -/
theorem response_hash_known (bytes : Pqxdh.Bytes) (before : State n source P KemSK) :
    ((responseHash bytes).run before).IsQueryBoundP serviceKnown 0 := by
  simp only [responseHash, world_work_run, isQueryBoundP_map_iff]
  simp only [effects, capability, publicHash, StateT.run, bind_pure_comp, isQueryBoundP_map_iff]
  apply ctx_known_bound
  rw [Known.hash, isQueryBoundP_query_iff]
  intro counted
  exact counted.elim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.response_hash_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.response_hash_known

/-- The actual publication signs, hashes and encodes without a known-key seal. -/
theorem publication_known (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response K)
    (before : State n source P KemSK) :
    ((Publication.publish credential writer pending).run before).IsQueryBoundP serviceKnown 0 := by
  rw [← Publication.publish_fold]
  apply RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.state_class_bound (fun _ => False) serviceKnown _ _ 0 0
    (isQueryBoundP_false _ 0)
  intro query current
  cases query with
  | inl query =>
    cases query with
    | hash request => exact response_hash_known _ current
    | sign request payload digest =>
      exact OracleComp.IsQueryBoundP.of_imp service_known_hash
        (build_signing_class .hash credential (.sign request payload digest) current)
  | inr view =>
    exact OracleComp.IsQueryBoundP.of_imp service_known_hash (build_response_writer_class .hash writer view current)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.publication_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.publication_known

/-- Publication followed by installation issues no known-key seal. -/
theorem publish_install_known (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState)
    (response : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Response Kernel)
    (before : State n source P KemSK) :
    ((Completion.publishInstall credential writer control response).run before).IsQueryBoundP serviceKnown 0 := by
  unfold Completion.publishInstall
  simp only [StateT.run_bind]
  refine isQueryBoundP_bind (n := 0) (m := 0) (publication_known credential writer response before) ?_
  intro actual _supported
  exact OracleComp.IsQueryBoundP.of_imp service_known_hash (build_after_install_class .hash control actual.1 actual.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.publish_install_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.publish_install_known

/-- The suffix after the first record issues no known-key seal on any outcome. -/
theorem after_record_known (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (outcome : Initial.Result Kernel) (before : State n source P KemSK) :
    ((Completion.afterRecord credential writer control outcome).run before).IsQueryBoundP serviceKnown 0 := by
  cases outcome with
  | none => exact isQueryBoundP_pure _ _ _
  | some result => cases result with
    | fail error => exact isQueryBoundP_pure _ _ _
    | div => exact isQueryBoundP_pure _ _ _
    | ok completed => cases completed with
      | Err previous => exact isQueryBoundP_pure _ _ _
      | Ok response =>
        simpa only [Completion.afterRecord, StateT.run_map, isQueryBoundP_map_iff] using
          publish_install_known credential writer control response before

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.after_record_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.after_record_known

/-- The first record and its suffix issue a known-key seal only for known material, and at most one. -/
theorem from_initial_known (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (value : Pending Kernel) (before : State n source P KemSK) :
    ((Completion.fromInitial decode allocation recordWriter credential writer control value).run before).IsQueryBoundP
      serviceKnown (sealingCost .hash value.material) := by
  unfold Completion.fromInitial
  simp only [StateT.run_bind]
  rw [← Nat.add_zero (sealingCost .hash value.material)]
  refine isQueryBoundP_bind (OracleComp.IsQueryBoundP.of_imp service_known_hash
    (build_initial_exact_class decode allocation recordWriter value .hash before)) ?_
  intro actual _supported
  exact after_record_known credential writer control actual.1 actual.2

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.from_initial_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.from_initial_known

/-- The known-seal charge of a Server birth: zero for the hidden root at the hidden coordinate, at most one otherwise. -/
def knownBirthCharge (direction : Direction) (ordinal : Nat) (handle : CellService.Handle) : Nat :=
  1 - serverBirthSealCharge direction ordinal handle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownBirthCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.knownBirthCharge

/-- The complete compiled Build body spends only the known-seal charge of its entering root handle. -/
theorem compiled_service_known_bound (kdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)
    (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) (before : State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells kdf world stop direction ordinal)
      ((Build.service kdf decode allocation recordWriter credential writer control reference initial).run before))).run
        counter).IsQueryBoundP knownSealQuery (knownBirthCharge direction ordinal (before.1.1.roots reference)) := by
  unfold Build.service
  simp only [StateT.run_bind, simulateQ_bind]
  rw [← Nat.zero_add (knownBirthCharge direction ordinal (before.1.1.roots reference))]
  refine isQueryBoundP_bind (compiled_known_bound kdf world stop direction ordinal _ 0
    (OracleComp.IsQueryBoundP.of_imp service_known_hash (build_schedule_class .hash kdf (reference, initial) before))
    counter) ?_
  intro actual supported
  rcases actual with ⟨⟨outcome, reached⟩, next⟩
  cases outcome with
  | fail error => exact isQueryBoundP_pure _ _ _
  | div => exact isQueryBoundP_pure _ _ _
  | ok outcome => cases outcome with
    | Err previous => exact isQueryBoundP_pure _ _ _
    | Ok pending =>
      have born := compiled_server_schedule_birth_origin kdf world stop direction ordinal (reference, initial)
        before counter ((.ok (.Ok pending), reached), next) supported pending rfl
      have charge := evaluated_server_birth_charge kdf world stop direction ordinal
        (before.1.1.roots reference) pending.kernel pending.material born
      refine OracleComp.IsQueryBoundP.mono (compiled_known_bound kdf world stop direction ordinal _ _
        (from_initial_known decode allocation recordWriter credential writer control pending reached) next) ?_
      unfold knownBirthCharge
      rw [← charge]
      cases pending.material <;> simp [sealingCost, birthInitialCharge]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.compiled_service_known_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves.compiled_service_known_bound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatBuildLeaves
