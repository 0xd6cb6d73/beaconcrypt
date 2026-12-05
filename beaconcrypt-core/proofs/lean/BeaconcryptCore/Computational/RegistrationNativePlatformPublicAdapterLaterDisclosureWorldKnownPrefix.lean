-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownFirst
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor
/-! Startup and KEM-preparation glue between the known World client and the root-free entry client.

Startup. The World startup hands the first phase a startup record whose Server frontend holds the placeholder record World (`eraseInitial`), while the entry client reads the full native startup record, including its reached record World. A supported native startup records no coin effect, so the native record is recovered exactly by putting the projected World back (`restore_erase`). `start_known` restates `start_commute` for every native continuation, and `start_native` recovers, from every reached World startup, the supported native startup record with the same placed record and the same World analysis view.

Preparation. The World client samples the KEM challenge data through `coinLift` under the shared record World; the entry client samples it through `LaterDisclosureEntryFactor.coins` under the lazy entry table. Both draws have the literal distribution of the preparation sampler (`prepare_commute`). The World draw leaves the World analysis view `maskW` unchanged (`prepare_ledger`), so the World after startup and preparation satisfies the hypothesis of `first_views`/`first_inv`; the entry draw leaves the entry table unchanged. `prepare_bind`/`prepare_dist` and `entry_bind`/`uniform_entryClient` move the draw out of each whole program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationWorldCoinCompiler (eraseCoin)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (startW)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow (worldImpl)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World EntryCache maskW)

/-! ## Startup -/

section Startup
variable {n : Nat} {KemSK A I Reader Response : Type} {source : RegistrationNativeMldsa.Source} {base : OracleSpec I}

/-- Put a record World into the Server frontend of a startup record, keeping every other coordinate. -/
def restoreInitial (initial : RegistrationNativeExperiment.Initial n KemSK source) (world : World n) :
    RegistrationNativeExperiment.Initial n KemSK source :=
  { initial with state := { initial.state with server := { initial.state.server with world :=
    { initial.state.server.world with world := (world, initial.state.server.world.world.2) } } } }

private theorem sampled_effects (work : ProbComp A) (world : World n) (result : A × World n)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run world)) :
    result.2.primitive.1.effects = world.primitive.1.effects := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at reached
  obtain ⟨actual, _called, rfl⟩ := reached
  rfl

/-- A World without a recorded coin effect is fixed by the coin-ledger projection. -/
theorem eraseCoin_of_zero (world : World n) (zero : world.primitive.1.effects .coin = 0) : eraseCoin world = world := by
  have same : Function.update world.primitive.1.effects .coin 0 = world.primitive.1.effects :=
    Function.update_eq_self_iff.mpr zero.symm
  exact (congrArg (fun effects => ({ world with primitive := ({ world.primitive.1 with effects := effects },
    world.primitive.2) } : World n)) same).trans rfl

/-- A supported native startup records no coin effect in its reached record World. -/
theorem native_coin_free (setup : PqxdhServerAuthExperiment.Setup base KemSK) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    eraseCoin initial.state.server.world.world.1 = initial.state.server.world.world.1 := by
  apply eraseCoin_of_zero
  simp only [RegistrationNativeExperiment.start, mem_support_bind_iff] at supported
  obtain ⟨constructed, constructorSupport, continued⟩ := supported
  have constructorEffects := sampled_effects _ _ constructed constructorSupport
  cases constructor : constructed.1.1 with
  | none => simp only [constructor, mem_support_pure_iff, reduceCtorEq] at continued
  | some created =>
    simp only [constructor, mem_support_bind_iff] at continued
    obtain ⟨generated, generationSupport, continued⟩ := continued
    have generationEffects := sampled_effects _ _ generated generationSupport
    cases generation : generated.1 with
    | none => simp only [generation, mem_support_pure_iff, reduceCtorEq] at continued
    | some credential =>
      simp only [generation] at continued
      rw [frontend_start] at continued
      simp only [pure_bind, mem_support_pure_iff, Option.some.injEq] at continued
      cases continued
      have kept : (installWorld created generated.2).primitive = generated.2.primitive := by
        unfold installWorld
        split <;> rfl
      change (installWorld created generated.2).primitive.1.effects .coin = 0
      rw [kept, generationEffects, constructorEffects]
      rfl

/-- On a supported native startup, restoring the projected reached World into the placed startup record gives back the native startup record. -/
theorem restore_erase (setup : PqxdhServerAuthExperiment.Setup base KemSK) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId)) :
    restoreInitial (eraseInitial initial) (eraseCoin initial.state.server.world.world.1) = initial := by
  rw [native_coin_free setup ensureInit identityIndex serverKeyId initial supported]
  rfl

/-- Every reached successful World startup comes from a supported native startup record with the same placed record and the same World analysis view. -/
theorem start_native (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (reached : Option (RegistrationNativeExperiment.Initial n KemSK source) × World n)
    (supported : reached ∈ support ((simulateQ (worldImpl setup codec route)
      (startW setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (found : reached.1 = some initial) :
    some (restoreInitial initial (eraseCoin reached.2)) ∈
        support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId) ∧
      eraseInitial (restoreInitial initial (eraseCoin reached.2)) = initial ∧
      maskW reached.2 = maskW (restoreInitial initial (eraseCoin reached.2)).state.server.world.world.1 := by
  have packet : worldPacket reached ∈
      support (nativePacket <$> RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId) := by
    rw [← start_packets setup codec route source ensureInit identityIndex serverKeyId, support_map]
    exact Set.mem_image_of_mem _ supported
  rw [support_map] at packet
  obtain ⟨native, nativeSupport, same⟩ := packet
  cases native with
  | none => simp only [nativePacket, worldPacket, found, Option.map_none, Option.map_some, reduceCtorEq] at same
  | some actual =>
    simp only [nativePacket, worldPacket, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨erased, ledger⟩ := same
    subst erased
    have restored : restoreInitial (eraseInitial actual) (eraseCoin reached.2) = actual := by
      rw [← ledger]
      exact restore_erase setup ensureInit identityIndex serverKeyId actual nativeSupport
    rw [restored]
    refine ⟨nativeSupport, rfl, ?_⟩
    rw [← maskW_eraseCoin reached.2, ← ledger, maskW_eraseCoin]

/-- Startup comparison for every continuation of the native startup record: the World startup feeds the restored record. -/
theorem start_known (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (after : RegistrationNativeExperiment.Initial n KemSK source → ProbComp Bool) :
    (do
      let initial ← RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId
      match initial with
      | none => pure false
      | some initial => after initial) =
    (do
      let reached ← (simulateQ (worldImpl setup codec route)
        (startW setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial
      match reached.1 with
      | none => pure false
      | some initial => after (restoreInitial initial (eraseCoin reached.2))) := by
  refine Eq.trans ?_ (start_commute setup codec route source ensureInit identityIndex serverKeyId
    (fun initial world => after (restoreInitial initial world)))
  refine bind_congr_of_forall_mem_support _ ?_
  intro initial supported
  cases initial with
  | none => rfl
  | some initial => exact congrArg after (restore_erase setup ensureInit identityIndex serverKeyId initial supported).symm

end Startup

/-! ## KEM preparation on the World side -/

section Prepare
variable {n : Nat} {KemSK A B I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
  (route : RawCtxServerRouting.SenderDecoder)

/-- A `coinLift` sampler under the shared record World has its literal draw and keeps the World analysis view. -/
theorem prepare_world (work : ProbComp A) (world : World n) :
    Prod.map id maskW <$> (simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world =
      (fun value => (value, maskW world)) <$> work := by
  have erased := startup_program setup codec route (simulateQ (coinLift (n := n)) work) (startup_coin_queries work) world
  rw [native_startup_coins] at erased
  calc Prod.map id maskW <$> (simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world
      = Prod.map id RegistrationNativeWorldView.eraseNative <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (Prod.map id eraseCoin <$> (simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world)) := by
        simp only [Functor.map_map]
        rfl
    _ = Prod.map id RegistrationNativeWorldView.eraseNative <$> (Prod.map id RegistrationNativeKemWorldUniform.mask <$>
          (PqxdhRecordLiftWorld.sampled work).run (eraseCoin world)) := by
        rw [erased]
    _ = (fun value => (value, maskW world)) <$> work := by
        rw [RegistrationNativeKemWorldUniform.sampled_mask, Functor.map_map]
        rfl

/-- Every reached World after a `coinLift` sampler has the analysis view of the World before it. -/
theorem prepare_ledger (work : ProbComp A) (world : World n) :
    ∀ result ∈ support ((simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world),
      maskW result.2 = maskW world := by
  intro result reached
  have mapped : Prod.map id maskW result ∈
      support (Prod.map id maskW <$> (simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world) := by
    rw [support_map]
    exact Set.mem_image_of_mem _ reached
  rw [prepare_world, support_map] at mapped
  obtain ⟨value, _drawn, same⟩ := mapped
  exact (congrArg Prod.snd same).symm

/-- The value drawn by a `coinLift` sampler under the shared record World has the distribution of the sampler. -/
theorem prepare_marginal (work : ProbComp A) (world : World n) :
    Prod.fst <$> (simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world = work := by
  have projected := congrArg (fun computation => Prod.fst <$> computation) (prepare_world setup codec route work world)
  simp only [Functor.map_map] at projected
  exact projected.trans (by simp only [id_map'])

/-- A World continuation that agrees on every reached prepared World with a World-free continuation moves out of the `coinLift` draw. -/
theorem prepare_bind (work : ProbComp A) (world : World n) (after : A → World n → ProbComp B) (other : A → ProbComp B)
    (same : ∀ result ∈ support ((simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world),
      after result.1 result.2 = other result.1) :
    ((simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world >>= fun result => after result.1 result.2) =
      work >>= other :=
  (bind_congr_of_forall_mem_support _ same).trans ((bind_map_left Prod.fst _ other).symm.trans
    (congrArg (· >>= other) (prepare_marginal setup codec route work world)))

/-- Distribution form of `prepare_bind`. -/
theorem prepare_dist (work : ProbComp A) (world : World n) (after : A → World n → ProbComp B) (other : A → ProbComp B)
    (same : ∀ result ∈ support ((simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world),
      after result.1 result.2 =ᵈ other result.1) :
    ((simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world >>= fun result => after result.1 result.2) =ᵈ
      work >>= other := by
  refine (OracleComp.EvalDistEq.bind_congr_of_support _ same).trans ?_
  rw [(bind_map_left Prod.fst _ other).symm, prepare_marginal setup codec route work world]

end Prepare

/-! ## KEM preparation on the entry side -/

section Entry

/-- Entry-oracle coins are answered by the lazy entry table as the literal sampler and leave the table unchanged. -/
theorem entry_coins {A : Type} (work : ProbComp A) (cache : EntryCache) :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coins work)).run cache =
      (fun value => (value, cache)) <$> work := by
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coins,
    QueryImpl.simulateQ_liftComp_left_eq_of_apply PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (fun coin => PqxdhRegistrationJointKemSecondEntry.lazyImpl (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn generalizing cache with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    have step : (PqxdhRegistrationJointKemSecondEntry.lazyImpl (D := PqxdhCorrelatedExtractFamily.Message)
        (R := PqxdhServerAuthKeySchedule.Output) (.inl coin)).run cache =
        (fun result => (result, cache)) <$> (liftM (unifSpec.query coin) : ProbComp _) := by
      simp [PqxdhRegistrationJointKemSecondEntry.lazyImpl, QueryImpl.liftTarget]
    rw [step, bind_map_left]
    exact bind_congr fun result => ih result cache

/-- An entry-oracle coin draw moves out of the lazy entry table run. -/
theorem entry_bind {A B : Type} (work : ProbComp A)
    (after : A → OracleComp RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.EntrySpec B) (cache : EntryCache) :
    (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coins work >>= after)).run cache =
      work >>= fun value => (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl (after value)).run cache := by
  rw [simulateQ_bind, StateT.run_bind, entry_coins, bind_map_left]

/-- Both clients draw the KEM challenge data with the distribution of the literal sampler. -/
theorem prepare_commute {n : Nat} {KemSK A I Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : ProbComp A) (world : World n) (cache : EntryCache) :
    Prod.fst <$> (simulateQ (worldImpl setup codec route) (simulateQ coinLift work)).run world =
      Prod.fst <$> (simulateQ PqxdhRegistrationJointKemSecondEntry.lazyImpl
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coins work)).run cache := by
  rw [prepare_marginal, entry_coins, Functor.map_map]
  exact (id_map' work).symm

end Entry

/-! ## The configured entry client -/

section Configured
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
variable (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
variable (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) →
  RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The ideal entry game of the entry client draws the KEM challenge data with the literal preparation sampler and then plays the ideal entry game of the template program for that draw. -/
theorem uniform_entryClient (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (selectedAccept : Fin budget.accept) (selected : Fin (budget.create + 1)) :
    RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient configuration bounds mode first after budget previous
          initial selectedAccept selected) =
      RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create selected >>= fun prepared =>
        RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform
          (Prod.fst <$> (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.service configuration initial
              selected.val prepared.pairs prepared.publicKey prepared.challenge selectedAccept.val)
            (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
              (RegistrationNativeKemServerState.project initial.state) []
              (RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial)
              (after initial.public))).run
            (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.coldOf (KemSK := KemSK)
              (RegistrationNativeKemServerState.project initial.state) previous)) := by
  simp only [RegistrationNativePlatformPublicAdapterRootDerivationHybrid.uniform,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryFactor.entryClient, StateT.run'_eq, entry_bind, map_bind]

end Configured

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.restoreInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.restoreInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseCoin_of_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseCoin_of_zero

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_coin_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.native_coin_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.restore_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.restore_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.start_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_world

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_ledger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_marginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_marginal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_dist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_coins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_coins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.entry_bind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.prepare_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.uniform_entryClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.uniform_entryClient
