-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointWorld

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The original gated native client uses the checked named-miss environment. Record queries, the secrecy ledger and the post-send gate remain the original programs; only entry misses reach the private point sampler. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec effectLift coinLift)
variable {n : Nat}

private theorem world_lift_uniform {S A : Type} (work : StateT S (OracleComp (WorldSpec n)) A) (before : S) :
    simulateQ entryWorldUniform ((entryWorldLift work).run before) = work.run before :=
  entry_world_original_source (work.run before)

private noncomputable def world_native_point {S : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n)))) :
    QueryImpl RegistrationNativeInterface.Spec (StateT S (OracleComp (EntryWorldPointSpec n)))
  | .inr (.create edPin mlPin keyId) => entryPointLiftWorld (point ⟨.create edPin mlPin keyId, trivial⟩)
  | .inr (.bundle owner) => entryPointLiftWorld (point ⟨.bundle owner, trivial⟩)
  | .inr (.accept raw) => entryPointLiftWorld (point ⟨.accept raw, trivial⟩)
  | .inr (.build session payload) => entryPointLiftWorld (point ⟨.build session payload, trivial⟩)
  | .inr (.finish owner raw) => entryPointLiftWorld (point ⟨.finish owner raw, trivial⟩)
  | .inr (.hmac key message) => entryPointLiftWorld (point ⟨.hmac key message, trivial⟩)
  | query => entryWorldLift (RegistrationNativeEntropyWorld.native env query)

private theorem point_native_environment_source {S : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n))))
    (same : ∀ query before, simulateQ entryPointUniform ((point query).run before) = (env.step query).run before)
    (query : RegistrationNativeEntropyInterface.EnvSpec.Domain) (before : S) :
    simulateQ entryWorldUniform ((entryPointLiftWorld (point query)).run before) =
      (RegistrationNativeEntropyWorld.environmentStep env query).run before := by
  change simulateQ entryWorldUniform (simulateQ entryPointWorld ((point query).run before)) =
    simulateQ effectLift ((env.step query).run before)
  rw [entry_point_world_source, same]

private theorem world_native_point_source {S : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n))))
    (same : ∀ query before, simulateQ entryPointUniform ((point query).run before) = (env.step query).run before)
    (query : RegistrationNativeInterface.Spec.Domain) (before : S) :
    simulateQ entryWorldUniform ((world_native_point env point query).run before) =
      (RegistrationNativeEntropyWorld.native env query).run before := by
  rcases query with coin | command
  · exact world_lift_uniform _ before
  · cases command
    case create edPin mlPin keyId => exact point_native_environment_source env point same _ before
    case bundle owner => exact point_native_environment_source env point same _ before
    case accept raw => exact point_native_environment_source env point same _ before
    case build session payload => exact point_native_environment_source env point same _ before
    case finish owner raw => exact point_native_environment_source env point same _ before
    case hmac key message => exact point_native_environment_source env point same _ before
    all_goals exact world_lift_uniform _ before

private noncomputable def gated_world_native_point {S Failure : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n))))
    (reserve : Nat → StateT S ProbComp (core.result.Result Unit Failure)) :
    QueryImpl RegistrationNativeInterface.Spec (StateT S (OracleComp (EntryWorldPointSpec n))) := fun query => do
  let reply ← world_native_point env point query
  entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post reserve query reply)

private theorem gated_world_native_point_source {S Failure : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n))))
    (reserve : Nat → StateT S ProbComp (core.result.Result Unit Failure))
    (same : ∀ query before, simulateQ entryPointUniform ((point query).run before) = (env.step query).run before)
    (query : RegistrationNativeInterface.Spec.Domain) (before : S) :
    simulateQ entryWorldUniform ((gated_world_native_point env point reserve query).run before) =
      (RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run before := by
  simp only [gated_world_native_point, RegistrationNativePlatformGatedNativeEntropy.native, StateT.run_bind, simulateQ_bind]
  rw [world_native_point_source env point same]
  exact bind_congr fun result => world_lift_uniform _ result.2

private noncomputable def world_point_run {S A : Type} (work : StateT S (OracleComp (EntryWorldPointSpec n)) A) :
    StateT (S × EntryPointAux n) (OracleComp (WorldSpec n)) A := fun before =>
  (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ entryWorldLazy (work.run before.1)).run before.2

private theorem world_point_run_bind {S A B : Type} (work : StateT S (OracleComp (EntryWorldPointSpec n)) A)
    (next : A → StateT S (OracleComp (EntryWorldPointSpec n)) B) (before : S) (aux : EntryPointAux n) :
    (world_point_run (work >>= next)).run (before, aux) =
      (world_point_run work >>= fun value => world_point_run (next value)).run (before, aux) := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryWorldLazy ((work >>= next).run before)).run aux =
    ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ entryWorldLazy (work.run before)).run aux) >>= fun r =>
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ entryWorldLazy ((next r.1).run r.2.1)).run r.2.2
  simp only [StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

private theorem world_point_bind_projection {S A B : Type}
    (work : StateT S (OracleComp (EntryWorldPointSpec n)) A)
    (original : StateT S (OracleComp (WorldSpec n)) A)
    (next : A → StateT S (OracleComp (EntryWorldPointSpec n)) B)
    (originalNext : A → StateT S (OracleComp (WorldSpec n)) B)
    (good : S × EntryPointAux n → Prop) (before : S) (aux : EntryPointAux n)
    (initialLaw : (Prod.map id Prod.fst <$> (world_point_run work).run (before, aux) = original.run before) ∧
      ∀ result ∈ support ((world_point_run work).run (before, aux)), good result.2)
    (suffix : ∀ value current cache, good (current, cache) →
      (Prod.map id Prod.fst <$> (world_point_run (next value)).run (current, cache) = (originalNext value).run current) ∧
      ∀ result ∈ support ((world_point_run (next value)).run (current, cache)), good result.2) :
    (Prod.map id Prod.fst <$> (world_point_run (work >>= next)).run (before, aux) =
      (original >>= originalNext).run before) ∧
    ∀ result ∈ support ((world_point_run (work >>= next)).run (before, aux)), good result.2 := by
  constructor
  · simp only [world_point_run_bind, StateT.run_bind, map_bind]
    calc
      _ = (world_point_run work).run (before, aux) >>= fun middle => (originalNext middle.1).run middle.2.1 := by
        apply OracleComp.bind_congr_of_forall_mem_support
        intro middle supported
        exact (suffix middle.1 middle.2.1 middle.2.2 (initialLaw.2 middle supported)).1
      _ = _ := by
        have mapped := congrArg (fun run => run >>= fun result => (originalNext result.1).run result.2) initialLaw.1
        simpa only [bind_map_left, Prod.map, id_eq] using mapped
  · intro result reached
    rw [world_point_run_bind, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, supported, tail⟩ := reached
    exact (suffix middle.1 middle.2.1 middle.2.2 (initialLaw.2 middle supported)).2 result tail

private theorem world_point_forward {S A : Type} (work : StateT S (OracleComp (WorldSpec n)) A)
    (good : S × EntryPointAux n → Prop) (before : S) (aux : EntryPointAux n)
    (preserves : ∀ result ∈ support (work.run before), good (result.2, aux)) :
    (Prod.map id Prod.fst <$> (world_point_run (entryWorldLift work)).run (before, aux) = work.run before) ∧
    ∀ result ∈ support ((world_point_run (entryWorldLift work)).run (before, aux)), good result.2 := by
  constructor
  · change Prod.map id Prod.fst <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryWorldLazy (simulateQ entryWorldOriginal (work.run before))).run aux) = _
    rw [entry_world_original_lazy]
    simp only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta]
    exact id_map _
  · intro result reached
    change result ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ entryWorldLazy (simulateQ entryWorldOriginal (work.run before))).run aux) at reached
    rw [entry_world_original_lazy] at reached
    simp only [Functor.map_map, support_map] at reached
    obtain ⟨original, supported, equal⟩ := reached
    cases equal
    exact preserves original supported

private theorem world_point_literal {S A : Type} (work : OracleComp (WorldSpec n) A)
    (good : S × EntryPointAux n → Prop) (before : S) (aux : EntryPointAux n) (prior : good (before, aux)) :
    (Prod.map id Prod.fst <$> (world_point_run (entryWorldLift (StateT.lift work))).run (before, aux) =
      (StateT.lift work : StateT S (OracleComp (WorldSpec n)) A).run before) ∧
    ∀ result ∈ support ((world_point_run (entryWorldLift (StateT.lift work))).run (before, aux)), good result.2 := by
  apply world_point_forward (StateT.lift work) good before aux
  intro result reached
  simp only [StateT.run_lift, bind_pure_comp, support_map] at reached
  obtain ⟨value, _, equal⟩ := reached
  cases equal
  exact prior

private theorem world_native_point_lazy {S : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n))))
    (good : S × EntryPointAux n → Prop)
    (environmentLaw : ∀ query before aux, good (before, aux) →
      (Prod.map id Prod.fst <$> (world_point_run (entryPointLiftWorld (point query))).run (before, aux) =
        (RegistrationNativeEntropyWorld.environmentStep env query).run before) ∧
      ∀ result ∈ support ((world_point_run (entryPointLiftWorld (point query))).run (before, aux)), good result.2)
    (query : RegistrationNativeInterface.Spec.Domain) (before : S) (aux : EntryPointAux n) (prior : good (before, aux)) :
    (Prod.map id Prod.fst <$> (world_point_run (world_native_point env point query)).run (before, aux) =
      (RegistrationNativeEntropyWorld.native env query).run before) ∧
    ∀ result ∈ support ((world_point_run (world_native_point env point query)).run (before, aux)), good result.2 := by
  rcases query with coin | command
  · exact world_point_literal _ good before aux prior
  · cases command
    case create edPin mlPin keyId => exact environmentLaw ⟨.create edPin mlPin keyId, trivial⟩ before aux prior
    case bundle owner => exact environmentLaw ⟨.bundle owner, trivial⟩ before aux prior
    case accept raw => exact environmentLaw ⟨.accept raw, trivial⟩ before aux prior
    case build session payload => exact environmentLaw ⟨.build session payload, trivial⟩ before aux prior
    case finish owner raw => exact environmentLaw ⟨.finish owner raw, trivial⟩ before aux prior
    case hmac key message => exact environmentLaw ⟨.hmac key message, trivial⟩ before aux prior
    all_goals exact world_point_literal _ good before aux prior

private theorem gated_world_native_point_lazy {S Failure : Type} (env : RegistrationNativeEntropyInterface.Environment n S)
    (point : QueryImpl RegistrationNativeEntropyInterface.EnvSpec (StateT S (OracleComp (EntryPointSpec n))))
    (reserve : Nat → StateT S ProbComp (core.result.Result Unit Failure)) (good : S × EntryPointAux n → Prop)
    (environmentLaw : ∀ query before aux, good (before, aux) →
      (Prod.map id Prod.fst <$> (world_point_run (entryPointLiftWorld (point query))).run (before, aux) =
        (RegistrationNativeEntropyWorld.environmentStep env query).run before) ∧
      ∀ result ∈ support ((world_point_run (entryPointLiftWorld (point query))).run (before, aux)), good result.2)
    (postLaw : ∀ query (reply : RegistrationNativeInterface.Spec.Range query) current cache, good (current, cache) →
      ∀ result ∈ support ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserve query reply).run current), good (result.2, cache))
    (query : RegistrationNativeInterface.Spec.Domain) (before : S) (aux : EntryPointAux n) (prior : good (before, aux)) :
    (Prod.map id Prod.fst <$> (world_point_run (gated_world_native_point env point reserve query)).run (before, aux) =
      (RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run before) ∧
    ∀ result ∈ support ((world_point_run (gated_world_native_point env point reserve query)).run (before, aux)), good result.2 :=
  world_point_bind_projection (world_native_point env point query) (RegistrationNativeEntropyWorld.native env query)
    (fun reply => entryWorldLift (RegistrationNativePlatformGatedNativeEntropy.post reserve query reply))
    (fun reply => RegistrationNativePlatformGatedNativeEntropy.post reserve query reply) good before aux
    (world_native_point_lazy env point good environmentLaw query before aux prior)
    (fun reply current cache here => world_point_forward
      (RegistrationNativePlatformGatedNativeEntropy.post reserve query reply) good current cache (postLaw query reply current cache here))

section Native
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
variable {mlSource : RegistrationNativeMldsa.Source} {KemSK P E Failure ι : Type} {base : OracleSpec ι}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
variable (hidden : Bool) (selectedAccept selected : Nat)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

local notation "actualEnv" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA
  (n := n) (mlSource := mlSource) (P := P) setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared (pure none)
local notation "pointEnv" => entryPointStep (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  hidden selectedAccept selected prepared
local notation "reserveEnv" => RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA (n := n) (mlSource := mlSource)
  (KemSK := KemSK) reserveFrame

/-- The actual native dispatch with the original gated post-send program and the checked named-miss environment. -/
noncomputable def entryPointNative : QueryImpl RegistrationNativeInterface.Spec
    (StateT (EA n mlSource KemSK P) (OracleComp (EntryWorldPointSpec n))) :=
  gated_world_native_point actualEnv pointEnv reserveEnv

local notation "pointN" => entryPointNative (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper reserveFrame
  hidden selectedAccept selected prepared
local notation "actualN" => RegistrationNativePlatformGatedNativeEntropy.native actualEnv reserveEnv

private theorem native_environment_lazy (query : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (world_point_run (entryPointLiftWorld (pointEnv query))).run (before, aux) =
      (RegistrationNativeEntropyWorld.environmentStep actualEnv query).run before) ∧
    ∀ result ∈ support ((world_point_run (entryPointLiftWorld (pointEnv query))).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
  have actual := entry_point_environment_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
    erased helper hidden selectedAccept selected prepared
    (OracleComp.lift (RegistrationNativeEntropyInterface.EnvSpec.query query)) before aux holds live
  simp only [simulateQ_spec_query] at actual
  have bridge : (world_point_run (entryPointLiftWorld (pointEnv query))).run (before, aux) =
      simulateQ effectLift ((entryPointRunHandler pointEnv query).run (before, aux)) :=
    entry_point_world_handler pointEnv query before aux
  constructor
  · rw [bridge, ← simulateQ_map]
    have projected := congrArg (simulateQ (effectLift (n := n))) actual.1
    simpa only [RegistrationNativeEntropyWorld.environmentStep, StateT.run,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA_step] using projected
  · intro result reached
    rw [bridge] at reached
    exact actual.2 result (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate effectLift _ reached)

omit primitive in
private theorem native_gate_invariant {A : Type} (size : A → Nat) (output : Option A)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry)
    (result : Option A × EA n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformOrdinaryGate.gate reserveEnv size output).run before)) :
    EntryPointInvariant result.2.entry aux ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.entry := by
  cases output with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact ⟨holds, live⟩
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨reserved, supported, tail⟩ := reached
    have kept := entry_point_reserve_invariant reserveFrame (size value) before aux holds live reserved supported
    rcases reserved with ⟨reservation, middle⟩
    cases reservation <;> simp only [StateT.run_pure, mem_support_pure_iff] at tail
    all_goals
      cases tail
      exact kept

omit primitive in
private theorem native_post_invariant (query : RegistrationNativeInterface.Spec.Domain)
    (reply : RegistrationNativeInterface.Spec.Range query) (before : EA n mlSource KemSK P) (aux : EntryPointAux n)
    (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry)
    (result : RegistrationNativeInterface.Spec.Range query × EA n mlSource KemSK P)
    (reached : result ∈ support ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserveEnv query reply).run before)) :
    EntryPointInvariant result.2.entry aux ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.entry := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact ⟨holds, live⟩
  · cases command
    case serverSend keyId plaintext =>
      exact native_gate_invariant reserveFrame _ reply before aux holds live result
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate coinLift _ reached)
    case beaconSend owner plaintext =>
      exact native_gate_invariant reserveFrame _ reply before aux holds live result
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.count_support_simulate coinLift _ reached)
    all_goals
      simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, mem_support_pure_iff] at reached
      cases reached
      exact ⟨holds, live⟩

/-- Removing private sampler bookkeeping gives the literal original gated native query. Its actual environment and reservation callbacks supply all invariant facts internally. -/
theorem entry_point_native_lazy (query : RegistrationNativeInterface.Spec.Domain)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (entryWorldRunHandler pointN query).run (before, aux) = (actualN query).run before) ∧
    ∀ result ∈ support ((entryWorldRunHandler pointN query).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry :=
  gated_world_native_point_lazy actualEnv pointEnv reserveEnv
    (fun state => EntryPointInvariant state.1.entry state.2 ∧
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry)
    (fun command current cache prior => native_environment_lazy setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared command current cache prior.1 prior.2)
    (fun command reply current cache prior => native_post_invariant reserveFrame command reply current cache prior.1 prior.2)
    query before aux ⟨holds, live⟩

/-- The actual gated native query has its literal original complete source semantics; all environment facts are supplied internally by the checked original environment. -/
theorem entry_point_native_source (query : RegistrationNativeInterface.Spec.Domain) (before : EA n mlSource KemSK P) :
    simulateQ entryWorldUniform ((pointN query).run before) = (actualN query).run before := by
  apply gated_world_native_point_source actualEnv pointEnv reserveEnv
  intro command current
  have same := entry_point_environment_source setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper hidden selectedAccept selected prepared
    (OracleComp.lift (RegistrationNativeEntropyInterface.EnvSpec.query command)) current
  simpa only [simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envA_step] using same

/-- Every arbitrary adaptive native program retains its literal original full output and environment state under uniform interpretation of named misses. -/
theorem entry_point_native_program_source {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (before : EA n mlSource KemSK P) :
    simulateQ entryWorldUniform ((simulateQ pointN work).run before) = (simulateQ actualN work).run before :=
  simulateQ_StateT_compose pointN entryWorldUniform actualN
    (entry_point_native_source setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper reserveFrame hidden selectedAccept selected prepared) work before

/-- The complete arbitrary adaptive gated native program retains its original full output and environment after private sampler projection. Every supported result retains the internal memo/allocator and live-reference invariants. -/
theorem entry_point_native_program_lazy {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (before : EA n mlSource KemSK P) (aux : EntryPointAux n) (holds : EntryPointInvariant before.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs before.entry) :
    (Prod.map id Prod.fst <$> (simulateQ (entryWorldRunHandler pointN) work).run (before, aux) =
      (simulateQ actualN work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryWorldRunHandler pointN) work).run (before, aux)),
      EntryPointInvariant result.2.1.entry result.2.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
  have preserves : ∀ query current,
      (EntryPointInvariant current.1.entry current.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs current.1.entry) →
      ∀ result ∈ support ((entryWorldRunHandler pointN query).run current),
        EntryPointInvariant result.2.1.entry result.2.2 ∧
          RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs result.2.1.entry := by
    intro query current prior result reached
    exact (entry_point_native_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper reserveFrame hidden selectedAccept selected prepared query current.1 current.2 prior.1 prior.2).2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (entryWorldRunHandler pointN) actualN
      (fun state => EntryPointInvariant state.1.entry state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry) Prod.fst preserves
      (fun query current prior => (entry_point_native_lazy setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared query current.1 current.2
        prior.1 prior.2).1) work (before, aux) ⟨holds, live⟩
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryWorldRunHandler pointN)
      (fun state => EntryPointInvariant state.1.entry state.2 ∧
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs state.1.entry) preserves work (before, aux) ⟨holds, live⟩

/-- The original Mode P ledger wrapper and adaptive post step around the named-miss native client. The post remains the original World program. -/
noncomputable def entryPointGatedProgram {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    OracleComp (EntryWorldPointSpec n) (RegistrationNativeEntropyRun.Outcome (EA n mlSource KemSK P) (Value × Out)) := do
  let outcome ← (fun result => some (PqxdhRegistrationJointServerBirth.encode created, result)) <$>
    (simulateQ pointN (RegistrationNativeLedger.wrap crypto codec serverKeyId bounds
      (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))).run initial
  simulateQ entryWorldOriginal (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation outcome)

/-- The entire original ledger and post continuation retain their exact source law around the actual native compiler. No source-execution or sampler certificate is required. -/
theorem entry_point_gated_program_source {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    simulateQ entryWorldUniform (entryPointGatedProgram setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
      crypto codec serverKeyId bounds work created initial hmac continuation) =
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program actualEnv reserveEnv crypto codec serverKeyId bounds
      work created initial hmac continuation := by
  simp only [entryPointGatedProgram, RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program,
    RegistrationNativePlatformGatedNativeEntropy.program, simulateQ_bind, simulateQ_map]
  rw [entry_point_native_program_source]
  exact bind_congr fun outcome => entry_world_original_source _

end Native

section Client
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
variable {ι KemSK P E R Error Value Out : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)

/-- The complete original client with actual startup and Prepared draws retained, naming only actual entry misses inside the gated first phase. -/
noncomputable def entryPointWorkWith (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (EntryWorldPointSpec n) (RegistrationNativeEntropyRun.Outcome (EA n source KemSK P) (Value × Out)) := do
  let started ← simulateQ entryWorldOriginal
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) (KemSK := KemSK)
      setup source ensureInit identityIndex serverKeyId)
  match started with
  | none => pure none
  | some initial =>
    let prepared ← simulateQ entryWorldOriginal
      (simulateQ coinLift (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2))
    entryPointGatedProgram setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
      hidden target.1.val target.2.val prepared setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Uniform interpretation gives the exact complete original known or hidden client, including startup failure, actual preparation, original ledger, adaptive replies and full post continuation. -/
theorem entry_point_work_source (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    simulateQ entryWorldUniform
      (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target) =
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId hidden target := by
  simp only [entryPointWorkWith, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith,
    simulateQ_bind, entry_world_original_source]
  apply bind_congr
  intro started
  cases started with
  | none => rfl
  | some initial =>
    simp only [simulateQ_bind, entry_world_original_source]
    apply bind_congr
    intro prepared
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf] using
      entry_point_gated_program_source setup checks configuration.agreement.representation
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
        configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
        hidden target.1.val target.2.val prepared setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        initial.public.serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
        initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original client is the full first-touch-interface client after explicit accounting normalization, retaining the actual startup/Prepared prefixes, complete result and semantic World. -/
theorem entry_point_work_metric_source {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before =
      simulateQ entryWorldPointUniform ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
        (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
          (RegistrationNativeG3MetricWorld.mask before)) := by
  rw [← entry_point_work_source configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target]
  exact entry_world_point_metric_source setup codec route _ before

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointNative

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointNative includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointStep, BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeEntropy.post]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointGatedProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointGatedProgram

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointGatedProgram includes [BeaconcryptCore.Computational.RegistrationNativeLedger.wrap, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorkWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorkWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPointWorkWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_metric_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_metric_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_metric_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_source, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_environment_lazy, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_reserve_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_lazy]
