-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersFrame
import BeaconcryptCore.Computational.RegistrationNativeKemBirthOwners
import BeaconcryptCore.Computational.RegistrationNativeHiddenBeaconAllocationCaps
import BeaconcryptCore.Computational.RegistrationNativePlatformBundleMetadata
import BeaconcryptCore.Computational.RegistrationNativePlatformHiddenAllocationBundleCaps
/-! Owner alignment for the World-external Beacon birth and bundle programs. The pre-birth prefix preserves the owner table and World count, and successful creation appends exactly one owner recording the returned World index. Bundle preserves immutable owner metadata and performs no owner allocation. The generic support and flattening lemmas connect these actual frontend programs to the external World. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open PqxdhRecordLiftInterface (EnvEffects)
open RegistrationNativeHiddenAllocationProtocol (effectDelta)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env OwnersAligned coins liftLocal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World jointRun)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

/-! ## Generic support and flattening facts -/

/-- The reply of every reached outcome of a stateful simulation into oracle computations is in the support of the simulated program. -/
theorem simulate_run_support {κ τ σ α : Type} {spec : OracleSpec κ} {target : OracleSpec τ}
    (impl : QueryImpl spec (StateT σ (OracleComp target))) (work : OracleComp spec α) (s : σ) :
    ∀ r ∈ support ((simulateQ impl work).run s), r.1 ∈ support work := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value =>
      intro r reached
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst reached
      simp
  | query_bind query next ih =>
      intro r reached
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, _called, continued⟩ := reached
      rw [mem_support_bind_iff]
      exact ⟨middle.1, mem_support_query query middle.1, ih middle.1 middle.2 r continued⟩

/-- A stateful simulation of a program whose queries satisfy `allowed`, by a handler that is frozen at every allowed query, is frozen. -/
theorem simulate_frozen {κ σ α : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (StateT σ (Env n))) (allowed : κ → Prop)
    (step : ∀ query s, allowed query → ((impl query).run s).AllQueriesSatisfy Frozen)
    (work : OracleComp spec α) (safe : work.AllQueriesSatisfy allowed) (s : σ) :
    ((simulateQ impl work).run s).AllQueriesSatisfy Frozen := by
  induction work using OracleComp.inductionOn generalizing s with
  | pure value => exact allQueriesSatisfy_pure _ _
  | query_bind query next ih =>
      obtain ⟨first, later⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact allQueriesSatisfy_bind (step query s first) (fun middle => ih middle.1 (later middle.1) middle.2)

/-- A handler on a state `S` flattened against the World (the leaf form of `LaterDisclosureWorldCommuteLocal.flatten_simulate`). -/
noncomputable def flat {κ S : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (StateT S (Env n))) :
    QueryImpl spec (StateT (S × World n) ProbComp) := fun query => StateT.mk fun (x : S × World n) =>
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects ((impl query).run x.1)).run x.2

/-- A flattened leaf that is frozen keeps the World owner count. -/
theorem flat_length {κ S : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (StateT S (Env n))) (query : κ)
    (frozen : ∀ s, ((impl query).run s).AllQueriesSatisfy Frozen) (x : S × World n) :
    ∀ r ∈ support ((flat impl query).run x), r.2.2.owners.length = x.2.owners.length := by
  intro r reached
  change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ PqxdhRecordLiftWorld.effects ((impl query).run x.1)).run x.2) at reached
  rw [support_map] at reached
  obtain ⟨inner, called, returned⟩ := reached
  subst returned
  exact run_length _ (frozen x.1) x.2 inner called

/-- A flattened simulation of a program whose queries satisfy `allowed`, by a handler frozen at every allowed query, keeps the World owner count. -/
theorem flat_program_length {κ S α : Type} {spec : OracleSpec κ} (impl : QueryImpl spec (StateT S (Env n))) (allowed : κ → Prop)
    (step : ∀ query s, allowed query → ((impl query).run s).AllQueriesSatisfy Frozen)
    (work : OracleComp spec α) (safe : work.AllQueriesSatisfy allowed) (x : S × World n) :
    ∀ r ∈ support ((simulateQ (flat impl) work).run x), r.2.2.owners.length = x.2.owners.length := by
  intro r reached
  exact preserves_allowed (flat impl) allowed (fun y => y.2.owners.length = x.2.owners.length)
    (fun query y safe' before z reachedZ => (flat_length impl query (fun s => step query s safe') y z reachedZ).trans before)
    work safe x rfl r reached

/-! ## The quiet leaf handlers are frozen at non-allocating queries -/

section Leaves
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The World-external trusted leaf handler is frozen at every query whose World request allocates no owner. -/
theorem trusted_frozen (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (safe : ∀ effect, query = .inl effect → effectDelta effect = 0) (c : Core n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks representation created selected
      pairs publicKey challenge query).run c).AllQueriesSatisfy Frozen := by
  rcases query with effect | (other | (provider | encapsulation))
  · change OracleComp.AllQueriesSatisfy (((EnvEffects n).query effect : Env n _) >>= fun reply => pure (reply, c)) Frozen
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr (safe effect rfl)) (fun _ => allQueriesSatisfy_pure _ _)
  · exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (coins_frozen _)
  · cases provider with
    | create => exact coins_frozen _
    | reveal handle => exact coins_frozen _
    | decapsulate handle ciphertext => exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

/-- The World-external Init-bundle leaf handler is frozen at every query allowed by the bundle allocation footprint. -/
theorem bundle_frozen (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (safe : RegistrationNativePlatformHiddenAllocationBundleCaps.Allowed (E := E) (KemSK := KemSK) query) (c : Core n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.bundleCore setup checks representation created selected
      pairs publicKey challenge writer query).run c).AllQueriesSatisfy Frozen := by
  rcases query with trusted | request
  · apply trusted_frozen setup checks representation created selected pairs publicKey challenge trusted _ c
    intro effect same
    subst same
    exact safe
  · exact RegistrationNativeHiddenAllocationCore.mapped _ _ _ (coins_frozen _)

end Leaves

/-! ## The Beacon frontend wrapper -/

/-- The owner indices of the quiet coordinates. -/
def coreIndices (c : Core n mlSource KemSK P) : List Nat := c.beacons.map (·.worldOwner)

/-- Every reached World run of the frontend wrapper comes from a reached flattened run of the frontend program, whose owner table and World it carries. -/
theorem block_support {κ V R : Type} {spec : OracleSpec κ} (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R)
    (c : Core n mlSource KemSK P) (w : World n)
    (r : (R × Core n mlSource KemSK P) × World n)
    (reached : r ∈ support ((simulateQ PqxdhRecordLiftWorld.effects
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock handler work finish).run c)).run w)) :
    ∃ y ∈ support ((simulateQ (flat handler) ((work.run c.beacons).run (RegistrationWorldAgreementCompiler.erase c.world))).run (c, w)),
      r.1.2.beacons = y.1.1.2 ∧ r.2 = y.2.2 := by
  change r ∈ support ((simulateQ PqxdhRecordLiftWorld.effects
    ((simulateQ handler ((work.run c.beacons).run (RegistrationWorldAgreementCompiler.erase c.world))).run c >>= fun result =>
      pure (finish result.1.1.1, { result.2 with
        beacons := result.1.1.2
        world := RegistrationWorldAgreementCompiler.join result.1.2
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld result.2.world) }))).run w) at reached
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
  subst continued
  have flat_eq := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate PqxdhRecordLiftWorld.effects
    handler ((work.run c.beacons).run (RegistrationWorldAgreementCompiler.erase c.world)) c w
  refine ⟨(middle.1.1, (middle.1.2, middle.2)), ?_, rfl, rfl⟩
  change _ ∈ support ((simulateQ (fun query => (StateT.mk fun (x : Core n mlSource KemSK P × World n) =>
    (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects ((handler query).run x.1)).run x.2 :
      StateT (Core n mlSource KemSK P × World n) ProbComp _)) _).run (c, w))
  rw [← flat_eq, support_map]
  exact Set.mem_image_of_mem _ called

/-- The frontend wrapper keeps the owner indices of the quiet coordinates and is frozen when the frontend program keeps the immutable owner fields on its support and performs only queries at which the leaf handler is frozen. -/
theorem block_keeps {κ V R : Type} {spec : OracleSpec κ} (handler : QueryImpl spec (StateT (Core n mlSource KemSK P) (Env n)))
    (work : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet.Frontend κ spec mlSource V) (finish : V → R)
    (allowed : κ → Prop) (step : ∀ query s, allowed query → ((handler query).run s).AllQueriesSatisfy Frozen)
    (safe : ∀ owners env, ((work.run owners).run env).AllQueriesSatisfy allowed)
    (metadata : ∀ owners env, ∀ r ∈ support ((work.run owners).run env),
      r.1.2.map RegistrationNativeOwnerFields.metadata = owners.map RegistrationNativeOwnerFields.metadata) :
    Keeps coreIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreBlock handler work finish) := by
  intro c
  refine ⟨fun r reached => ?_, ?_⟩
  · change r ∈ support ((simulateQ handler ((work.run c.beacons).run (RegistrationWorldAgreementCompiler.erase c.world))).run c >>=
      fun result => pure (finish result.1.1.1, { result.2 with
        beacons := result.1.1.2
        world := RegistrationWorldAgreementCompiler.join result.1.2
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld result.2.world) })) at reached
    rw [mem_support_bind_iff] at reached
    obtain ⟨middle, called, continued⟩ := reached
    simp only [support_pure, Set.mem_singleton_iff] at continued
    subst continued
    have kept := metadata c.beacons _ middle.1 (simulate_run_support handler _ c middle called)
    have indices := congrArg (List.map (·.worldOwner)) kept
    simp only [List.map_map] at indices
    exact indices
  · change ((simulateQ handler ((work.run c.beacons).run (RegistrationWorldAgreementCompiler.erase c.world))).run c >>= _).AllQueriesSatisfy Frozen
    exact allQueriesSatisfy_bind (simulate_frozen handler allowed step _ (safe _ _) c) (fun _ => allQueriesSatisfy_pure _ _)

/-- An entry-zoomed quiet computation keeps the recorded owner indices when it keeps those of the quiet coordinates. -/
theorem entryZoom_keeps {α : Type} (work : StateT (Core n mlSource KemSK P) (Env n) α) (kept : Keeps coreIndices work) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work) :=
  keeps_zoom ownerIndices coreIndices entryCore entryPut (fun _ _ => rfl) (fun _ => rfl) work kept

/-! ## Beacon creation -/

section Create
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)

local notation "trustedOf" => RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore (n := n) (mlSource := mlSource)
  (P := P) setup checks representation created selected pairs publicKey challenge

/-- The `.appendOwner` leaf of the flattened trusted handler answers the World owner count and appends one owner. -/
private theorem flat_append (sender : U64) (identity : RawCtxServerRouting.Identity) (phase : PqxdhRecordLiftInterface.InactivePhase)
    (x : Core n mlSource KemSK P × World n) :
    ∀ r ∈ support ((flat trustedOf (.inl (.inr (.appendOwner sender identity phase)))).run x),
      r.1 = x.2.owners.length ∧ r.2.2.owners.length = x.2.owners.length + 1 := by
  intro r reached
  change r ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ PqxdhRecordLiftWorld.effects
    (((EnvEffects n).query (.inr (.appendOwner sender identity phase)) : Env n _) >>= fun reply => pure (reply, x.1))).run x.2) at reached
  simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  rw [bind_pure_comp, support_map] at called
  obtain ⟨middle, called, rfl⟩ := called
  exact append_owner sender identity phase x.2 middle called

/-- Beacon creation under the flattened trusted handler: if the owner table records `List.range` of the World owner count, so does every reached outcome. -/
theorem create_aligned (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State mlSource)
    (env : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) (x : Core n mlSource KemSK P × World n)
    (aligned : owners.map (·.worldOwner) = List.range x.2.owners.length) :
    ∀ y ∈ support ((simulateQ (flat trustedOf)
      (((RegistrationNativeBeaconFrontend.create (n := n) setup mlSource edPin mlPin keyId).run owners).run env)).run x),
      y.1.1.2.map (·.worldOwner) = List.range y.2.2.owners.length := by
  intro y reached
  rw [RegistrationNativeBeaconBirth.create_program, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨earlier, prefixReached, continued⟩ := reached
  have prefixOwners : earlier.1.1.2 = owners :=
    RegistrationNativeKemBirthOwners.prepare_owners edPin mlPin keyId owners env earlier.1
      (simulate_run_support _ _ _ earlier prefixReached)
  have prefixLength : earlier.2.2.owners.length = x.2.owners.length :=
    flat_program_length trustedOf (RegistrationNativeHiddenBeaconAllocationCaps.Allowed (n := n) (KemSK := KemSK))
      (fun query s safe => trusted_frozen setup checks representation created selected pairs publicKey challenge query
        (fun effect same => by subst same; exact safe) s)
      _ (RegistrationNativeHiddenBeaconAllocationCaps.prepare_safe edPin mlPin keyId owners env) x earlier prefixReached
  rcases earlier with ⟨⟨⟨action, leading⟩, leadingEnv⟩, middle⟩
  simp only at prefixOwners prefixLength
  subst leading
  cases action with
  | fail error =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst continued
      rw [prefixLength]
      exact aligned
  | div =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst continued
      rw [prefixLength]
      exact aligned
  | ok chosen =>
      cases chosen with
      | none =>
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
          subst continued
          rw [prefixLength]
          exact aligned
      | some prepared =>
          obtain ⟨born, between, worldOwner, after, generated, allocated, final⟩ :=
            RegistrationNativeBeaconBirth.append_supported setup mlSource (flat trustedOf) edPin keyId prepared.pin prepared.identity
              prepared.prekey owners leadingEnv middle y continued
          subst final
          have bornLength := flat_length trustedOf (.inr (.inr (.inl .create)))
            (fun s => trusted_frozen setup checks representation created selected pairs publicKey challenge _
              (fun effect same => by cases same) s) middle (born, between) generated
          obtain ⟨reply, afterLength⟩ := flat_append setup checks representation created selected pairs publicKey challenge
            keyId edPin .fresh between (worldOwner, after) allocated
          simp only at reply afterLength bornLength
          rw [List.map_append, aligned, afterLength, bornLength, prefixLength, List.range_succ]
          simp only [List.map_cons, List.map_nil, reply, bornLength, prefixLength]
          rfl

end Create


section Bundle
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- The World-external bundle callback preserves recorded owner indices and allocates no World owner. -/
theorem bundle_keeps (index : Nat) :
    Keeps coreIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet (n := n)
      (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer
        (.inl (.inr (.bundle index))) trivial) := by
  apply keeps_map coreIndices RegistrationNativeRawAdapter.resultOption
  apply block_keeps _ _ _ (RegistrationNativePlatformHiddenAllocationBundleCaps.Allowed (E := E) (KemSK := KemSK))
    (fun query s safe => bundle_frozen setup checks representation created selected pairs publicKey challenge writer query safe s)
  · exact fun owners env => RegistrationNativePlatformHiddenAllocationBundleCaps.program_free setup index owners env
  · exact fun owners env result supported => RegistrationNativePlatformBundleMetadata.program setup mlSource index owners env result supported

end Bundle

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_run_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_run_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.simulate_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.flat

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.flat_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.flat_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.flat_program_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.flat_program_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.trusted_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.trusted_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bundle_frozen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bundle_frozen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coreIndices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.coreIndices

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.block_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.block_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.block_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.block_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.entryZoom_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.entryZoom_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.create_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.create_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bundle_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bundle_keeps
