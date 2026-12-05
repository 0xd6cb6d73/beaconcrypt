-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo
/-! One physical cell backend serves explicit Beacon Finish and compiled Current.build/ongoing source requests. Root Book, generated KEM pool, native and external platform coordinates remain separate; production-cache consistency is an internally preserved source invariant. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhJointKdf PqxdhJointKdfGame
open RegistrationNativePlatformPublicAdapterArchivalKemInterface (Ambient)
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellClient (Other other)
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedCompletion (ViewedRO)
open RawCtxKdfRequestTable (Table Consistent)
variable {n : Nat} {I KemSK E P Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Native := RegistrationNativeKemServerState.State n source
abbrev State := ((Native (n := n) (source := source) × (P × Table)) × PqxdhLiveKemBirth.Pool KemSK) ×
  RegistrationNativePlatformPublicAdapterArchivalRootService.State
abbrev Original := ((Native (n := n) (source := source) × P) × PqxdhLiveKemBirth.Pool KemSK) ×
  RegistrationNativePlatformPublicAdapterArchivalRootService.State

def project (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Original (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (((before.1.1.1, before.1.1.2.1), before.1.2), before.2)

noncomputable def backend (external : QueryImpl (Other E) (StateT P ProbComp))
    (cells : QueryImpl ViewedRO (StateT Table ProbComp)) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.Spec E) (StateT (P × Table) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, before.2))) <$> (external query).run before.1
  | .inr request => fun before => (fun result => (result.1, (before.1, result.2))) <$> (cells request).run before.2

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error) (erased : commitment.CommitmentTranscript)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

noncomputable def cached (cells : QueryImpl ViewedRO (StateT Table ProbComp)) :
    QueryImpl (Ambient n source E) (StateT (Native (n := n) (source := source) × (P × Table)) ProbComp) := fun query before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (backend (other allocation reserveRegistration reservePeer reserveFrame helper writer) cells)
      ((RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.compile setup checks wire route representation
        created credential view failure erased query).run before.1)).run before.2

noncomputable def sourceCells : QueryImpl ViewedRO (StateT Table ProbComp) :=
  fun request => RawCtxKdfRequestTable.memoImpl setup.source request.address

omit primitive in
private theorem backend_source (external : QueryImpl (Other E) (StateT P ProbComp)) :
    backend external (sourceCells setup) =
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.handler external (RawCtxKdfRequestTable.memoImpl setup.source) := by
  funext query before
  cases query <;> rfl

/-- The physical viewed ambient service recovers the checked persistent original source memo service, without losing view provenance in its executable compiler. -/
theorem cached_source_memo (query : (Ambient n source E).Domain)
    (before : Native (n := n) (source := source) × (P × Table)) :
    (cached setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer (sourceCells setup) query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached setup checks wire route representation
        created credential view failure erased allocation reserveRegistration reservePeer reserveFrame helper writer query).run before := by
  unfold cached RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached
  simp only [StateT.run]
  rw [backend_source, RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.handler_forget]
  have same := RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedClient.query_forget setup checks wire route representation
    created credential view failure erased query before.1
  simp only [StateT.run] at same
  rw [same]

/-- Every compiled ambient callback preserves consistency on all native/platform outcomes under the production viewed cell service. -/
theorem cached_consistent (query : (Ambient n source E).Domain)
    (before : Native (n := n) (source := source) × (P × Table)) (ready : Consistent setup.source before.2.2)
    (result : (Ambient n source E).Range query × (Native (n := n) (source := source) × (P × Table)))
    (supported : result ∈ support ((cached setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer (sourceCells setup) query).run before)) : Consistent setup.source result.2.2.2 := by
  rw [cached_source_memo] at supported
  exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached_consistent setup checks wire route representation
    created credential view failure erased allocation reserveRegistration reservePeer reserveFrame helper writer query before ready result supported

/-- The complete actual native and external platform reply is retained while erasing only the consistent private memo cache. -/
theorem cached_projection (query : (Ambient n source E).Domain)
    (before : Native (n := n) (source := source) × (P × Table)) (ready : Consistent setup.source before.2.2) :
    (fun result => (result.1, (result.2.1, result.2.2.1))) <$>
      (cached setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer (sourceCells setup) query).run before =
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
        created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run (before.1, before.2.1) := by
  rw [cached_source_memo]
  exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCellMemo.cached_source setup checks wire route representation
    created credential view failure erased allocation reserveRegistration reservePeer reserveFrame helper writer query before ready

noncomputable def ordinary (cells : QueryImpl ViewedRO (StateT Table ProbComp)) :=
  RegistrationNativeKemInterface.source setup.baseImpl setup.kem (Ambient n source E)
    (cached setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer cells)

noncomputable def originalOrdinary :=
  RegistrationNativeKemInterface.source setup.baseImpl setup.kem (Ambient n source E)
    (RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService setup checks wire route representation
      created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)

def poolProject (before : (Native (n := n) (source := source) × (P × Table)) × PqxdhLiveKemBirth.Pool KemSK) :
    (Native (n := n) (source := source) × P) × PqxdhLiveKemBirth.Pool KemSK :=
  ((before.1.1, before.1.2.1), before.2)

/-- Genuine key generation, indexed decapsulation and ordinary encapsulation retain the SAME generated pool and original native/platform state under source-cell cache erasure. -/
theorem ordinary_projection (query : (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : (Native (n := n) (source := source) × (P × Table)) × PqxdhLiveKemBirth.Pool KemSK)
    (ready : Consistent setup.source before.1.2.2) :
    Prod.map id poolProject <$>
      (ordinary (n := n) setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer (sourceCells setup) query).run before =
      (originalOrdinary (n := n) setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer query).run (poolProject before) := by
  rcases query with ambient | (poolQuery | key)
  · have same := congrArg (Functor.map (fun result => (result.1, (result.2, before.2))))
      (cached_projection setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer ambient before.1 ready)
    simpa only [ordinary, originalOrdinary, RegistrationNativeKemInterface.source, StateT.run,
      Functor.map_map, poolProject, Prod.map, id_eq] using same
  · simp only [ordinary, originalOrdinary, RegistrationNativeKemInterface.source, StateT.run,
      Functor.map_map, poolProject, Prod.map, id_eq]
  · simp only [ordinary, originalOrdinary, RegistrationNativeKemInterface.source, StateT.run,
      StateT.lift, bind_pure_comp, Functor.map_map, poolProject, Prod.map, id_eq]

/-- Every ordinary KEM/native reply preserves the shared source-cell consistency invariant, including refused or aliased decapsulation and every encapsulation outcome. -/
theorem ordinary_consistent (query : (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : (Native (n := n) (source := source) × (P × Table)) × PqxdhLiveKemBirth.Pool KemSK)
    (ready : Consistent setup.source before.1.2.2)
    (result : (RegistrationNativePlatformPublicAdapterArchivalRootServer.Old (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      ((Native (n := n) (source := source) × (P × Table)) × PqxdhLiveKemBirth.Pool KemSK))
    (supported : result ∈ support ((ordinary setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer (sourceCells setup) query).run before)) : Consistent setup.source result.2.1.2.2 := by
  rcases query with ambient | (poolQuery | key)
  · simp only [ordinary, RegistrationNativeKemInterface.source, StateT.run, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact cached_consistent setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer ambient before.1 ready actual called
  · simp only [ordinary, RegistrationNativeKemInterface.source, StateT.run, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact ready
  · simp only [ordinary, RegistrationNativeKemInterface.source, StateT.run, StateT.lift, bind_pure_comp, support_map] at supported
    obtain ⟨actual, _called, same⟩ := supported
    cases same
    exact ready

variable (extractImpl : QueryImpl PqxdhSecretInputKdf.HmacOracle
  (StateT PqxdhSecretInputKdf.HmacOracle.QueryCache ProbComp))

noncomputable def root (cells : QueryImpl ViewedRO (StateT Table ProbComp)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation (n := n)
    (ordinary (n := n) setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer cells) setup extractImpl

noncomputable def originalRoot :=
  RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation (n := n)
    (originalOrdinary (n := n) setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer) setup extractImpl

noncomputable def implementation (cells : QueryImpl ViewedRO (StateT Table ProbComp)) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK))
      (StateT (State (n := n) (source := source) (P := P) (KemSK := KemSK)) ProbComp)
  | .inl query => root setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer extractImpl cells query
  | .inr request => fun before => (fun result => (result.1,
      (((before.1.1.1, (before.1.1.2.1, result.2)), before.1.2), before.2))) <$>
      (cells request).run before.1.1.2.2

def Ready (setup : Setup base KemSK) (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) : Prop :=
  Consistent setup.source before.1.1.2.2

/-- The SAME physical cache serves explicit Finish cells and cells reached inside actual initial/ongoing ambient callbacks, retaining the complete root Book, KEM pool, native state and platform effects after cache erasure. -/
theorem query_source (query : (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) (ready : Ready setup before) :
    Prod.map id project <$>
      (implementation setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer extractImpl (sourceCells setup) query).run before =
      (simulateQ (originalRoot (n := n) setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer extractImpl)
        (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.forget setup query)).run (project before) := by
  rcases query with oldQuery | request
  · rcases oldQuery with kemQuery | (rootRequest | publicQuery)
    · have same := congrArg (Functor.map (fun result => (result.1, (result.2, before.2))))
        (ordinary_projection setup checks wire route representation created credential view failure erased allocation
          reserveRegistration reservePeer reserveFrame helper writer kemQuery before.1 ready)
      simpa only [implementation, root, originalRoot, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.forget, simulateQ_spec_query,
        StateT.run, Functor.map_map, project, poolProject, Prod.map, id_eq] using same
    · simp only [implementation, root, originalRoot, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.forget, simulateQ_spec_query,
        StateT.run, Functor.map_map, project, Prod.map, id_eq]
    · simp only [implementation, root, originalRoot, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
        RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.forget, simulateQ_spec_query,
        StateT.run, Functor.map_map, project, Prod.map, id_eq]
  · have step : RawCtxKdfRequestTable.memoImpl setup.source request.address before.1.1.2.2 =
        pure (productionStream setup.source.crypto request.address,
          before.1.1.2.2.cacheQuery request.address (productionStream setup.source.crypto request.address)) :=
      RawCtxKdfRequestTable.memo_step setup.source before.1.1.2.2 ready request.address
    simp only [implementation, sourceCells, StateT.run, step, map_pure,
      RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.forget, simulateQ_pure]
    rfl

/-- The full physical root/KEM/native/cell backend preserves its source-cache invariant on EVERY supported result; root or failed KEM operations cannot reset or corrupt the shared table. -/
theorem query_consistent (query : (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) (ready : Ready setup before)
    (result : (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Range query ×
      State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((implementation setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer extractImpl (sourceCells setup) query).run before)) : Ready setup result.2 := by
  rcases query with oldQuery | request
  · rcases oldQuery with kemQuery | (rootRequest | publicQuery)
    · simp only [implementation, root, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run, support_map] at supported
      obtain ⟨actual, called, same⟩ := supported
      cases same
      exact ordinary_consistent setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer kemQuery before.1 ready actual called
    · simp only [implementation, root, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run, support_map] at supported
      obtain ⟨actual, _called, same⟩ := supported
      cases same
      exact ready
    · simp only [implementation, root, RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation, StateT.run, support_map] at supported
      obtain ⟨actual, _called, same⟩ := supported
      cases same
      exact ready
  · have step : RawCtxKdfRequestTable.memoImpl setup.source request.address before.1.1.2.2 =
        pure (productionStream setup.source.crypto request.address,
          before.1.1.2.2.cacheQuery request.address (productionStream setup.source.crypto request.address)) :=
      RawCtxKdfRequestTable.memo_step setup.source before.1.1.2.2 ready request.address
    simp only [implementation, sourceCells, StateT.run, step, map_pure, mem_support_pure_iff] at supported
    cases supported
    exact RawCtxKdfRequestTable.consistent_record setup.source before.1.1.2.2 ready request.address

/-- The complete higher source tree shares ONE cell cache across initial build, corrected Finish, ongoing records and all KEM/root/native operations, preserving its entire original root Book, pool and native/platform result. -/
theorem program_source
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) (ready : Ready setup before) :
    Prod.map id project <$>
      (simulateQ (implementation setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer extractImpl (sourceCells setup)) work).run before =
      (simulateQ (originalRoot (n := n) setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer extractImpl)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.forget setup) work)).run (project before) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _ (Ready setup) project
    (fun query current valid output supported => query_consistent setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer extractImpl query current valid output supported)
    (query_source setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer extractImpl) work before ready

/-- Every adaptive higher source prefix retains its consistent full76 table across all callbacks and poststates. -/
theorem program_consistent
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value)
    (before : State (n := n) (source := source) (P := P) (KemSK := KemSK)) (ready : Ready setup before)
    (result : Value × State (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ (implementation setup checks wire route representation created credential view failure erased allocation
      reserveRegistration reservePeer reserveFrame helper writer extractImpl (sourceCells setup)) work).run before)) : Ready setup result.2 := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query _ (Ready setup) _ work before ready result supported
  intro query current valid output called
  exact query_consistent setup checks wire route representation created credential view failure erased allocation
    reserveRegistration reservePeer reserveFrame helper writer extractImpl query current valid output called

def cold (before : Original (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    State (n := n) (source := source) (P := P) (KemSK := KemSK) :=
  (((before.1.1.1, (before.1.1.2, ∅)), before.1.2), before.2)

/-- The actual complete adaptive raw low source has one viewed full76 cache from empty initialization, preserving every original parser/admission/failure path and all native/platform/pool/root-Book state. No caller cache/source equation or hidden-distribution assumption is required. -/
theorem cold_low_source (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (before : Original (n := n) (source := source) (P := P) (KemSK := KemSK)) :
    Prod.map id project <$>
      (simulateQ (implementation setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer extractImpl (sourceCells setup))
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.free setup checks) work)).run (cold before) =
      (simulateQ (originalRoot (n := n) setup checks wire route representation created credential view failure erased allocation
        reserveRegistration reservePeer reserveFrame helper writer extractImpl)
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work)).run before := by
  have ready : Ready setup (cold before) := RawCtxKdfRequestTable.consistent_empty setup.source
  rw [program_source setup checks wire route representation created credential view failure erased allocation
    reserveRegistration reservePeer reserveFrame helper writer extractImpl _ _ ready,
    RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.low_program_source]
  rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cached_source_memo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cached_source_memo

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cached_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cached_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cached_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cached_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.ordinary_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.ordinary_projection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.ordinary_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.ordinary_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.query_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.query_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.program_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.program_consistent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cold_low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend.cold_low_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBackend
