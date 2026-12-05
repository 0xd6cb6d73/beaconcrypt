-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownGhost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowCore
/-! Run invariants of the decorated known World client (A-FA-17 step V3, generic part).

A World run of the gated native program nests three simulations: the ledger handler over the adversary, the gated native environment over the ledger client, and the record World over the environment program. `wrap_inv` flattens the three (the pattern of `LD.WorldCommuteLocal.flatten_simulate`) and lifts a predicate `Inv transcript environment world` from single native queries to the whole first phase. The obligations are per native query:
- `core`: every native query, run against the World on the joint environment/World state, re-establishes `Inv` on the transcript extended by its own entry;
- `quiet`: the experiment coins and sends (`PqxdhDeploymentSecrecy.coinOrSend`), which the secrecy callbacks issue without a transcript entry (`RegistrationNativeLedger.secrecy_frame`), keep `Inv` on the unchanged transcript;
- `secret`: appending a secrecy entry keeps `Inv`.
`program_inv` adds the post step (which never changes the ledger or the environment state) and `ghost_inv` adds the World startup and KEM preparation of `ghostWork`: on every World-run outcome of `ghostWork`, `Inv` holds of the final native transcript and the final environment state (with its install log) for some World state. No premise beyond the lemma inputs is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec EnvEffects coinLift)
open RegistrationNativeEntropyInterface (Environment)
open RegistrationNativeEntropyRun (Outcome)

/-! ## Invariants under a query-restricted simulation -/

/-- A simulation preserves a state predicate if every query the program can issue preserves it; the program issues no query in `p` (`IsQueryBoundP p 0`). -/
theorem simulate_inv_bound {ι σ α : Type} {spec : OracleSpec ι} (impl : QueryImpl spec (StateT σ ProbComp))
    (p : ι → Prop) [DecidablePred p] (Inv : σ → Prop)
    (step : ∀ t s, ¬ p t → Inv s → ∀ y ∈ support ((impl t).run s), Inv y.2)
    (oa : OracleComp spec α) (bound : oa.IsQueryBoundP p 0) (s : σ) (hs : Inv s) :
    ∀ y ∈ support ((simulateQ impl oa).run s), Inv y.2 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x =>
      intro y hy
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy
      subst hy
      exact hs
  | query_bind t oa ih =>
      rw [isQueryBoundP_query_bind_iff] at bound
      have np : ¬ p t := by
        rcases bound.1 with h | h
        · exact h
        · exact absurd h (Nat.lt_irrefl 0)
      intro y hy
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, mem_support_bind_iff] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have rest := bound.2 x.1
      simp only [np, ite_false] at rest
      exact ih x.1 rest x.2 (step t s np hs x hx) y hyx

/-! ## The first phase against a World -/

section Run
variable {n : Nat} {E W Failure Value Out Reader Response : Type}

/-- The gated native interface run against a World handler, on the joint environment/World state. -/
noncomputable def nativeJoint (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (WorldSpec n) (StateT W ProbComp)) :
    QueryImpl RegistrationNativeInterface.Spec (StateT (E × W) ProbComp) := fun query =>
  StateT.mk fun x => (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ world ((RegistrationNativePlatformGatedNativeEntropy.native env reserve query).run x.1)).run x.2

/-- First-phase run invariant: per-native-query obligations lift to the whole wrapped first phase run against the World. -/
theorem wrap_inv (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (WorldSpec n) (StateT W ProbComp))
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp RegistrationNativeInterface.FullSpec Value)
    (Inv : List RegistrationNativeInterface.Entry → E → W → Prop)
    (core : ∀ query transcript e w, Inv transcript e w →
      ∀ y ∈ support ((nativeJoint env reserve world query).run (e, w)),
        Inv (transcript ++ [⟨.inl query, y.1⟩]) y.2.1 y.2.2)
    (quiet : ∀ query transcript e w,
      PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true → Inv transcript e w →
      ∀ y ∈ support ((nativeJoint env reserve world query).run (e, w)), Inv transcript y.2.1 y.2.2)
    (secret : ∀ transcript e w secrecy reply, Inv transcript e w → Inv (transcript ++ [⟨.inr secrecy, reply⟩]) e w)
    (e : E) (w : W) (start : Inv [] e w) :
    ∀ y ∈ support ((simulateQ world ((simulateQ (RegistrationNativePlatformGatedNativeEntropy.native env reserve)
      (RegistrationNativeLedger.wrap crypto codec serverKid bounds work)).run e)).run w),
      Inv y.1.1.2.transcript y.1.2 y.2 := by
  intro y hy
  have flat₁ := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate world
    (RegistrationNativePlatformGatedNativeEntropy.native env reserve)
    (RegistrationNativeLedger.wrap crypto codec serverKid bounds work) e w
  have mem₁ : (y.1.1, (y.1.2, y.2)) ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ world
      ((simulateQ (RegistrationNativePlatformGatedNativeEntropy.native env reserve)
        (RegistrationNativeLedger.wrap crypto codec serverKid bounds work)).run e)).run w) := by
    rw [support_map]
    exact ⟨y, hy, rfl⟩
  rw [flat₁] at mem₁
  change (y.1.1, (y.1.2, y.2)) ∈ support ((simulateQ (nativeJoint env reserve world)
    ((simulateQ (RegistrationNativeLedger.handler crypto codec serverKid bounds) work).run
      RegistrationNativeLedger.empty)).run (e, w)) at mem₁
  have flat₂ := RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.flatten_simulate
    (nativeJoint env reserve world) (RegistrationNativeLedger.handler crypto codec serverKid bounds) work
    RegistrationNativeLedger.empty (e, w)
  have mem₂ : (y.1.1.1, (y.1.1.2, (y.1.2, y.2))) ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ (nativeJoint env reserve world) ((simulateQ (RegistrationNativeLedger.handler crypto codec serverKid bounds)
        work).run RegistrationNativeLedger.empty)).run (e, w)) := by
    rw [support_map]
    exact ⟨_, mem₁, rfl⟩
  rw [flat₂] at mem₂
  refine simulateQ_run_preserves_inv_of_query _ (fun x => Inv x.1.transcript x.2.1 x.2.2) ?_ work
    (RegistrationNativeLedger.empty, (e, w)) start _ mem₂
  intro query s hs z hz
  rcases s with ⟨ledger, e₀, w₀⟩
  change z ∈ support ((fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ (nativeJoint env reserve world)
    ((RegistrationNativeLedger.handler crypto codec serverKid bounds query).run ledger)).run (e₀, w₀)) at hz
  rw [support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  cases query with
  | inl core₀ =>
      rw [RegistrationNativeLedger.query_forward, simulateQ_map, StateT.run_map, support_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      rw [simulateQ_spec_query] at hv
      exact core core₀ ledger.transcript e₀ w₀ hs v hv
  | inr secrecy =>
      have kept := simulate_inv_bound (nativeJoint env reserve world)
        (fun query => PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = false)
        (fun s => Inv ledger.transcript s.1 s.2)
        (fun t s np held y hy => quiet t ledger.transcript s.1 s.2 (by simpa using np) held y hy)
        _ (RegistrationNativeLedger.secrecy_frame crypto codec serverKid bounds secrecy ledger) (e₀, w₀) hs x hx
      have value : x.1 ∈ support ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr secrecy)).run ledger) :=
        support_simulateQ_run'_subset (nativeJoint env reserve world)
          ((RegistrationNativeLedger.handler crypto codec serverKid bounds (.inr secrecy)).run ledger) (e₀, w₀) (by
          rw [StateT.run'_eq, support_map]
          exact ⟨x, hx, rfl⟩)
      rw [RegistrationNativeLedger.query_secrecy, support_map] at value
      obtain ⟨inner, -, same⟩ := value
      change Inv x.1.2.transcript x.2.1 x.2.2
      rw [← same]
      exact secret ledger.transcript x.2.1 x.2.2 secrecy inner.1 kept

/-- The post-extended gated program against a World: on every outcome, the run invariant holds of the final native transcript and the final environment state for some World state. -/
theorem program_inv (env : Environment n E) (reserve : Nat → StateT E ProbComp (core.result.Result Unit Failure))
    (world : QueryImpl (WorldSpec n) (StateT W ProbComp))
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → E → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (Inv : List RegistrationNativeInterface.Entry → E → W → Prop)
    (core : ∀ query transcript e w, Inv transcript e w →
      ∀ y ∈ support ((nativeJoint env reserve world query).run (e, w)),
        Inv (transcript ++ [⟨.inl query, y.1⟩]) y.2.1 y.2.2)
    (quiet : ∀ query transcript e w,
      PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true → Inv transcript e w →
      ∀ y ∈ support ((nativeJoint env reserve world query).run (e, w)), Inv transcript y.2.1 y.2.2)
    (secret : ∀ transcript e w secrecy reply, Inv transcript e w → Inv (transcript ++ [⟨.inr secrecy, reply⟩]) e w)
    (e : E) (w : W) (start : Inv [] e w)
    (y : Outcome E (Value × Out) × W)
    (supported : y ∈ support ((simulateQ world (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
      env reserve crypto codec serverKid bounds work created e hmac continuation)).run w))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ × ((Value × Out) × RegistrationNativeLedger.State) × E)
    (reached : y.1 = some finished) :
    ∃ w', Inv finished.2.1.2.transcript finished.2.2 w' := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program,
    RegistrationNativePlatformGatedNativeEntropy.program, simulateQ_bind, simulateQ_map, StateT.run_bind,
    StateT.run_map, mem_support_bind_iff, support_map] at supported
  obtain ⟨x, ⟨z, hz, rfl⟩, hy⟩ := supported
  rcases z with ⟨⟨⟨value, ledger⟩, state⟩, w₁⟩
  have held := wrap_inv env reserve world crypto codec serverKid bounds
    (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work) Inv core quiet secret e w start _ hz
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, simulateQ_map, StateT.run_map,
    support_map] at hy
  obtain ⟨u, -, rfl⟩ := hy
  simp only [Option.some.injEq] at reached
  subst reached
  exact ⟨w₁, held⟩

end Run

/-! ## The decorated known World client -/

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Run invariant of the decorated known World client: if, for every startup record and KEM draw, a predicate holds at the start (empty transcript, start state with the empty log) and satisfies the per-native-query obligations of `wrap_inv` for the decorated environment, then on every World-run outcome of `ghostWork` it holds of the final native transcript and the final environment state with its log. -/
theorem ghost_inv {Reader Response : Type} (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (target : Fin budget.accept × Fin budget.capacity)
    (Inv : RegistrationNativeExperiment.Initial n KemSK source →
      RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK →
      List RegistrationNativeInterface.Entry → EA n source KemSK P × Log n →
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.World n → Prop)
    (start : ∀ initial prepared w, Inv initial prepared [] (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA
      previous initial, []) w)
    (core : ∀ initial prepared query transcript e w, Inv initial prepared transcript e w →
      ∀ y ∈ support ((nativeJoint (ghostEnvOf configuration initial target.1.val target.2.val prepared)
        (ghostReserve configuration.reserveFrame)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) query).run (e, w)),
        Inv initial prepared (transcript ++ [⟨.inl query, y.1⟩]) y.2.1 y.2.2)
    (quiet : ∀ initial prepared query transcript e w,
      PqxdhDeploymentSecrecy.coinOrSend (RegistrationNativeInterface.eraseCore query) = true →
      Inv initial prepared transcript e w →
      ∀ y ∈ support ((nativeJoint (ghostEnvOf configuration initial target.1.val target.2.val prepared)
        (ghostReserve configuration.reserveFrame)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup codec route) query).run (e, w)),
        Inv initial prepared transcript y.2.1 y.2.2)
    (secret : ∀ initial prepared transcript e w secrecy reply, Inv initial prepared transcript e w →
      Inv initial prepared (transcript ++ [⟨.inr secrecy, reply⟩]) e w)
    (w₀ : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.World n)
    (r : Outcome (EA n source KemSK P × Log n) (Value × Out) ×
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.World n)
    (supported : r ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.worldImpl setup
      codec route) (ghostWork (n := n) (KemSK := KemSK) configuration bounds first second budget previous ensureInit
        identityIndex serverKeyId target)).run w₀))
    (finished : PqxdhRegistrationJointServerBirth.ClientCreated _ ×
      ((Value × Out) × RegistrationNativeLedger.State) × (EA n source KemSK P × Log n))
    (reached : r.1 = some finished) :
    ∃ initial prepared w, Inv initial prepared finished.2.1.2.transcript finished.2.2 w := by
  unfold ghostWork at supported
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨started, -, rest⟩ := supported
  rcases started with ⟨started, w₁⟩
  cases started with
  | none =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at rest
      subst rest
      cases reached
  | some initial =>
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
      obtain ⟨prepared, -, rest⟩ := rest
      obtain ⟨w, held⟩ := program_inv _ _ _ _ _ _ _ _ _ _ _ (Inv initial prepared.1)
        (core initial prepared.1) (quiet initial prepared.1) (secret initial prepared.1) _ _
        (start initial prepared.1 prepared.2) r rest finished reached
      exact ⟨initial, prepared.1, w, held⟩

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.simulate_inv_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.simulate_inv_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.nativeJoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.nativeJoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.wrap_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.wrap_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.program_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.program_inv

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghost_inv
