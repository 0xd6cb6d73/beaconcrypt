-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostPointEnvironment

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Native dispatch, the original ledger and the post-send gate over the actual Ghost-log state. The generic transport keeps all replies and source state; only named-miss sampler bookkeeping is removed. -/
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
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {mlSource : RegistrationNativeMldsa.Source} {KemSK P E Failure I : Type} {base : OracleSpec I}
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

local notation "actualEnv" => ghostEnvWith (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) selectedAccept selected prepared
local notation "pointEnv" => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
local notation "reserveEnv" => ghostReserve (n := n) (mlSource := mlSource) (KemSK := KemSK) reserveFrame

/-- The actual gated native dispatcher on the log-extended environment, naming only the original memo misses. -/
noncomputable def ghostPointNative : QueryImpl RegistrationNativeInterface.Spec
    (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryWorldPointSpec n))) :=
  gated_world_native_point actualEnv pointEnv reserveEnv

local notation "pointN" => ghostPointNative setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
local notation "actualN" => RegistrationNativePlatformGatedNativeEntropy.native actualEnv reserveEnv

private theorem native_environment_lazy (query : RegistrationNativeEntropyInterface.EnvSpec.Domain)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (world_point_run (entryPointLiftWorld (pointEnv query))).run (before, aux) =
      (RegistrationNativeEntropyWorld.environmentStep actualEnv query).run before) ∧
    ∀ result ∈ support ((world_point_run (entryPointLiftWorld (pointEnv query))).run (before, aux)),
      GhostPointInvariant result.2.1 result.2.2 := by
  have law := ghost_point_world_environment_lazy setup checks representation writer credential view failure allocation
    reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared
    (RegistrationNativeEntropyInterface.EnvSpec.query query) before aux held
  simpa only [simulateQ_spec_query, RegistrationNativeEntropyWorld.environmentStep, StateT.run, ghostEnvWith, ghostPointWorldStep, entryWorldRunHandler, world_point_run] using law

omit primitive in
private theorem native_gate_invariant {A : Type} (size : A → Nat) (output : Option A)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux)
    (result : Option A × (EA n mlSource KemSK P × Log n))
    (reached : result ∈ support ((RegistrationNativePlatformOrdinaryGate.gate reserveEnv size output).run before)) :
    GhostPointInvariant result.2 aux := by
  cases output with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact held
  | some value =>
    simp only [RegistrationNativePlatformOrdinaryGate.gate, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨reserved, called, tail⟩ := reached
    have kept := (ghost_point_reserve_invariant reserveFrame (size value) before aux held reserved called).1
    rcases reserved with ⟨reservation, middle⟩
    cases reservation <;> simp only [StateT.run_pure, mem_support_pure_iff] at tail
    all_goals
      cases tail
      exact kept

omit primitive in
private theorem native_post_invariant (query : RegistrationNativeInterface.Spec.Domain)
    (reply : RegistrationNativeInterface.Spec.Range query) (before : EA n mlSource KemSK P × Log n)
    (aux : EntryPointAux n) (held : GhostPointInvariant before aux) (result)
    (reached : result ∈ support ((RegistrationNativePlatformGatedNativeEntropy.post (n := n) reserveEnv query reply).run before)) :
    GhostPointInvariant result.2 aux := by
  rcases query with coin | command
  · simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, mem_support_pure_iff] at reached
    cases reached
    exact held
  · cases command
    case serverSend keyId plaintext =>
      exact native_gate_invariant reserveFrame _ reply before aux held result
        (count_support_simulate coinLift _ reached)
    case beaconSend owner plaintext =>
      exact native_gate_invariant reserveFrame _ reply before aux held result
        (count_support_simulate coinLift _ reached)
    all_goals
      simp only [RegistrationNativePlatformGatedNativeEntropy.post, StateT.run_pure, mem_support_pure_iff] at reached
      cases reached
      exact held

/-- Every actual gated native result has the original full EA/log projection and preserves the internal sampler invariant. -/
theorem ghost_point_native_lazy (query : RegistrationNativeInterface.Spec.Domain)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (entryWorldRunHandler pointN query).run (before, aux) = (actualN query).run before) ∧
    ∀ result ∈ support ((entryWorldRunHandler pointN query).run (before, aux)), GhostPointInvariant result.2.1 result.2.2 :=
  gated_world_native_point_lazy actualEnv pointEnv reserveEnv
    (fun state => GhostPointInvariant state.1 state.2)
    (fun command current cache prior => native_environment_lazy setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper hidden selectedAccept selected prepared command current cache prior)
    (fun command reply current cache prior => native_post_invariant reserveFrame command reply current cache prior)
    query before aux held

/-- Uniform interpretation is the literal original native query, with all original gate/refusal outcomes and log. -/
theorem ghost_point_native_source (query : RegistrationNativeInterface.Spec.Domain) (before : EA n mlSource KemSK P × Log n) :
    simulateQ entryWorldUniform ((pointN query).run before) = (actualN query).run before := by
  apply gated_world_native_point_source actualEnv pointEnv reserveEnv
  intro command current
  have same := ghost_point_environment_source setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper hidden selectedAccept selected prepared
    (RegistrationNativeEntropyInterface.EnvSpec.query command) current
  simpa only [simulateQ_spec_query, ghostEnvWith] using same

/-- The original adaptive native program retains its full returned value and actual reached log under uniform interpretation. -/
theorem ghost_point_native_program_source {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (before : EA n mlSource KemSK P × Log n) :
    simulateQ entryWorldUniform ((simulateQ pointN work).run before) = (simulateQ actualN work).run before :=
  simulateQ_StateT_compose pointN entryWorldUniform actualN
    (ghost_point_native_source setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased
      helper reserveFrame hidden selectedAccept selected prepared) work before

/-- The complete arbitrary adaptive native program keeps the original result and EA/log after dropping only sampler auxiliary state. -/
theorem ghost_point_native_program_lazy {A : Type} (work : OracleComp RegistrationNativeInterface.Spec A)
    (before : EA n mlSource KemSK P × Log n) (aux : EntryPointAux n) (held : GhostPointInvariant before aux) :
    (Prod.map id Prod.fst <$> (simulateQ (entryWorldRunHandler pointN) work).run (before, aux) =
      (simulateQ actualN work).run before) ∧
    ∀ result ∈ support ((simulateQ (entryWorldRunHandler pointN) work).run (before, aux)),
      GhostPointInvariant result.2.1 result.2.2 := by
  have preserves : ∀ query (current : (EA n mlSource KemSK P × Log n) × EntryPointAux n), GhostPointInvariant current.1 current.2 →
      ∀ result ∈ support ((entryWorldRunHandler pointN query).run current), GhostPointInvariant result.2.1 result.2.2 := by
    intro query current prior result reached
    exact (ghost_point_native_lazy setup checks representation writer credential view failure allocation reserveRegistration reservePeer
      erased helper reserveFrame hidden selectedAccept selected prepared query current.1 current.2 prior).2 result reached
  constructor
  · exact OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (entryWorldRunHandler pointN) actualN
      (fun state => GhostPointInvariant state.1 state.2) Prod.fst preserves
      (fun query current prior => (ghost_point_native_lazy setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared query current.1 current.2 prior).1)
      work (before, aux) held
  · exact OracleComp.simulateQ_run_preserves_inv_of_query (entryWorldRunHandler pointN)
      (fun state => GhostPointInvariant state.1 state.2) preserves work (before, aux) held
/-- The original Mode P ledger and adaptive post continuation, preserving the actual source/log state. The post remains the literal original World program. -/
noncomputable def ghostPointGatedProgram {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P × Log n)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    OracleComp (EntryWorldPointSpec n) (RegistrationNativeEntropyRun.Outcome (EA n mlSource KemSK P × Log n) (Value × Out)) := do
  let outcome ← (fun result => some (PqxdhRegistrationJointServerBirth.encode created, result)) <$>
    (simulateQ pointN (RegistrationNativeLedger.wrap crypto codec serverKeyId bounds
      (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))).run initial
  simulateQ entryWorldOriginal (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation outcome)

/-- The complete actual ledger/post program has its literal original Ghost source law under uniform interpretation, with no supplied execution certificate. -/
theorem ghost_point_gated_program_source {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P × Log n)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    simulateQ entryWorldUniform (ghostPointGatedProgram setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
      crypto codec serverKeyId bounds work created initial hmac continuation) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program actualEnv reserveEnv crypto codec serverKeyId bounds
        work created initial hmac continuation := by
  simp only [ghostPointGatedProgram, RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program,
    RegistrationNativePlatformGatedNativeEntropy.program, simulateQ_bind, simulateQ_map]
  rw [ghost_point_native_program_source]
  exact bind_congr fun outcome => entry_world_original_source _

omit primitive in
private theorem point_world_suffix {A B : Type} (work : OracleComp (EntryWorldPointSpec n) A)
    (next : A → OracleComp (WorldSpec n) B) (before : EntryPointAux n) :
    Prod.fst <$> (simulateQ entryWorldLazy (work >>= fun value => simulateQ entryWorldOriginal (next value))).run before =
      (Prod.fst <$> (simulateQ entryWorldLazy work).run before) >>= next := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind, entry_world_original_lazy, Functor.map_map, bind_map_left]
  exact bind_congr fun _ => id_map _

/-- Lazy point sampling retains the full actual ledger/post outcome and reached Ghost log, removing only the sampler cache. Actual startup supplies the internal source condition in the whole-client theorem. -/
theorem ghost_point_gated_program_lazy {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P × Log n)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (aux : EntryPointAux n) (held : GhostPointInvariant initial aux) :
    Prod.fst <$> (simulateQ entryWorldLazy (ghostPointGatedProgram setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
      crypto codec serverKeyId bounds work created initial hmac continuation)).run aux =
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program actualEnv reserveEnv crypto codec serverKeyId bounds
        work created initial hmac continuation := by
  rw [ghostPointGatedProgram, point_world_suffix]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program, RegistrationNativePlatformGatedNativeEntropy.program,
    bind_map_left]
  have native := (ghost_point_native_program_lazy setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
    (RegistrationNativeLedger.wrap crypto codec serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))
    initial aux held).1
  rw [entry_world_run_nested] at native
  simp only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta] at native
  have mapped := congrArg (fun run => run >>= fun result =>
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation
      (some (PqxdhRegistrationJointServerBirth.encode created, result))) native
  simpa only [bind_map_left] using mapped

end Native
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointNative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointNative

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointNative includes [BeaconcryptCore.Computational.RegistrationNativePlatformGatedNativeEntropy.post]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_world_environment_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_environment_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointNative]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointGatedProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointGatedProgram

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointGatedProgram includes [BeaconcryptCore.Computational.RegistrationNativeLedger.wrap]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_native_program_lazy]
