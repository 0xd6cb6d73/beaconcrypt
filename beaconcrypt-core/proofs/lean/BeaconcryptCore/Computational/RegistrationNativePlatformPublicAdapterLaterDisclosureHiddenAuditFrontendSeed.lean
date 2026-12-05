-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditKernelSites

/-! The complete original Beacon frontend commutes with assigned-seed materialization. Opening charges, source primitives, journals, owner updates, failures and refused installations remain in their original branches. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot EnvEffects)
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (Quiet OnlyWorld restrict)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksAccept (Tail)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish (Frontend)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (runFrontend)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P A B : Type}

private theorem restrict_congr (left right : OracleComp (Trusted n KemSK) A)
    (first : left.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (second : right.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (same : left = right) :
    restrict left first = restrict right second := by
  subst right
  rfl

private theorem restrict_map (work : OracleComp (Trusted n KemSK) A) (f : A → B)
    (first : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)))
    (second : (f <$> work).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (f <$> work) second = f <$> restrict work first := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    rcases query with query | query
    · change (OracleComp.lift ((EnvEffects n).query query) >>= fun reply =>
        restrict (f <$> next reply) _) =
        f <$> (OracleComp.lift ((EnvEffects n).query query) >>= fun reply => restrict (next reply) _)
      rw [map_bind]
      exact bind_congr fun reply => ih reply _ _
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp first).1)

/-- World-only frontend compilation preserves an actual value projection and both reached state coordinates. The two local scope proofs have no semantic effect. -/
theorem run_frontend_map (slot : Option (Slot n)) (work : Frontend n KemSK mlSource A) (f : A → B)
    (first : Quiet work) (second : Quiet (f <$> work)) (before : Tail n mlSource KemSK P) :
    (runFrontend slot (f <$> work) second).run before =
      Prod.map f id <$> (runFrontend slot work first).run before := by
  let native := (work.run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world)
  let mapped : ((A × RegistrationNativeBeaconFrontend.State mlSource) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) →
      ((B × RegistrationNativeBeaconFrontend.State mlSource) ×
        RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :=
    fun result => ((f result.1.1, result.1.2), result.2)
  have source : ((f <$> work).run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world) =
      mapped <$> native := by
    simp only [StateT.run_map]
    rfl
  have mappedQuiet : (mapped <$> native).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)) :=
    source ▸ second before.beacons (RegistrationWorldAgreementCompiler.erase before.world)
  have exactSource := restrict_congr _ _
    (second before.beacons (RegistrationWorldAgreementCompiler.erase before.world)) mappedQuiet source
  change ((fun result => (result.1.1, { before with
      beacons := result.1.2
      world := RegistrationWorldAgreementCompiler.join result.2
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world) })) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
          (restrict (((f <$> work).run before.beacons).run (RegistrationWorldAgreementCompiler.erase before.world))
            (second _ _))) = _
  rw [exactSource, restrict_map native mapped (first _ _) mappedQuiet, simulateQ_map]
  unfold runFrontend
  dsimp only [StateT.run]
  simp only [Functor.map_map]
  rfl

private theorem environment_quiet (work : OracleComp (EnvEffects n) A) :
    (simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) work).AllQueriesSatisfy
      (OnlyWorld (KemSK := KemSK)) := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 trivial) ih

private theorem restrict_environment (work : OracleComp (EnvEffects n) A)
    (quiet : (simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) work).AllQueriesSatisfy
      (OnlyWorld (KemSK := KemSK))) :
    restrict (simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) work) quiet = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    change (OracleComp.lift ((EnvEffects n).query query) >>= fun reply =>
      restrict (simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) (next reply)) _) =
      OracleComp.lift ((EnvEffects n).query query) >>= next
    exact bind_congr fun reply => ih reply _

/-- The actual lifted World program is re-emitted unchanged by the World-only frontend compiler, retaining its original continuation and every other local state coordinate. -/
theorem run_frontend_lift (slot : Option (Slot n)) (work : OracleComp (EnvEffects n) A)
    (before : Tail n mlSource KemSK P) :
    (runFrontend slot (RegistrationBeaconChargedNative.lift work)
      (lift_quiet work)).run before =
      (fun result => (result, before)) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot) work := by
  let embedded := simulateQ (RegistrationBeaconReferenceNativeRecord.environment (n := n) (KemSK := KemSK)) work
  let mapped : A → ((A × RegistrationNativeBeaconFrontend.State mlSource) ×
      RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :=
    fun result => ((result, before.beacons), RegistrationWorldAgreementCompiler.erase before.world)
  have source : ((RegistrationBeaconChargedNative.lift work).run before.beacons).run
      (RegistrationWorldAgreementCompiler.erase before.world) = mapped <$> embedded := by
    simp only [RegistrationBeaconChargedNative.lift, StateT.run_lift, bind_pure_comp, StateT.run_map, Functor.map_map]
    rfl
  have mappedQuiet : (mapped <$> embedded).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK)) :=
    source ▸ lift_quiet work before.beacons (RegistrationWorldAgreementCompiler.erase before.world)
  have exactSource := restrict_congr _ _
    (lift_quiet work before.beacons (RegistrationWorldAgreementCompiler.erase before.world)) mappedQuiet source
  change ((fun result => (result.1.1, { before with
      beacons := result.1.2
      world := RegistrationWorldAgreementCompiler.join result.2
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.localWorld before.world) })) <$>
        simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
          (restrict (((RegistrationBeaconChargedNative.lift work).run before.beacons).run
            (RegistrationWorldAgreementCompiler.erase before.world))
            (lift_quiet work _ _))) = _
  rw [exactSource, restrict_map embedded mapped (environment_quiet work) mappedQuiet,
    restrict_environment, simulateQ_map, Functor.map_map]
  rfl

private theorem frontend_effect (slot : Option (Slot n)) (query : (EnvEffects n).Domain)
    (before : Tail n mlSource KemSK P) :
    (runFrontend slot (RegistrationNativeBeaconFrontend.effect query)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet query)).run before =
      (fun result => (result, before)) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot query := by
  have same : (RegistrationBeaconChargedNative.lift (OracleComp.lift ((EnvEffects n).query query)) :
      Frontend n KemSK mlSource ((EnvEffects n).Range query)) = RegistrationNativeBeaconFrontend.effect query := by
    apply StateT.ext
    intro owners
    apply StateT.ext
    intro environment
    simp only [RegistrationBeaconChargedNative.lift, RegistrationNativeBeaconFrontend.effect,
      StateT.run_lift, bind_pure_comp, simulateQ_spec_query, RegistrationBeaconReferenceNativeRecord.environment]
  rw [← run_frontend_congr slot _ _ (lift_quiet _)
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet query) same before]
  simpa only [simulateQ_spec_query] using run_frontend_lift slot
    (OracleComp.lift ((EnvEffects n).query query)) before

/-- Actual local KDF-kind charging changes only its original journal and cannot inspect the slot choice or assigned seeds. -/
theorem frontend_charge_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (slot : Option (Slot n)) (kind : RegistrationWorldAgreement.RecordCall) (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((runFrontend slot (RegistrationBeaconChargedNative.charge kind)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _)).run before) =
      (runFrontend none (RegistrationBeaconChargedNative.charge kind)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _)).run before := by
  rfl

private theorem frontend_abort_return (slot : Option (Slot n))
    (owner : RegistrationNativeBeaconFrontend.Owner mlSource) (value : A) (before : Tail n mlSource KemSK P) :
    (runFrontend slot (RegistrationNativeBeaconFrontend.abort owner *> pure value)
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.abort_quiet owner)
        (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet value))).run before =
      (fun (_ : Bool) => (value, before)) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot
          (.inr (.advanceOwner owner.worldOwner .aborted)) := by
  have actual : (RegistrationNativeBeaconFrontend.abort owner *> pure value : Frontend n KemSK mlSource A) =
      (do
        let _ ← RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .aborted))
        pure value) := by
    simp only [RegistrationNativeBeaconFrontend.abort, seqRight_eq_bind, bind_assoc, pure_bind]
  rw [run_frontend_congr slot _ _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet value)) actual before,
    run_frontend_bind slot _ _
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.effect_quiet _)
      (fun _ => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.pure_quiet value) before,
    frontend_effect]
  simp only [run_frontend_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- Complete original Beacon settlement commutes with seed materialization. Failure, divergence, rejected opening and refused installation remain their actual original branches. -/
theorem beacon_settle_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Slot n)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (opened : RustM RegistrationBeaconRecordExecutor.Result) (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((runFrontend (some slot)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle index owner opened)
        (settle_quiet index owner opened)).run before) =
      (runFrontend none
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle index owner
          (RegistrationBeaconSeed.replace (PqxdhRecordLiftWorld.kernel .beacon (seeds slot)) opened))
        (settle_quiet index owner _)).run before := by
  cases opened with
  | fail error =>
    change simulateQ (seedEffects seeds)
      ((runFrontend (some slot) (RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error : RustM (Option Pqxdh.Bytes))) _).run before) =
        (runFrontend none (RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error : RustM (Option Pqxdh.Bytes))) _).run before
    rw [frontend_abort_return, frontend_abort_return]
    rfl
  | div =>
    change simulateQ (seedEffects seeds)
      ((runFrontend (some slot) (RegistrationNativeBeaconFrontend.abort owner *> pure (.div : RustM (Option Pqxdh.Bytes))) _).run before) =
        (runFrontend none (RegistrationNativeBeaconFrontend.abort owner *> pure (.div : RustM (Option Pqxdh.Bytes))) _).run before
    rw [frontend_abort_return, frontend_abort_return]
    rfl
  | ok value => cases value with
    | Err aborted =>
      change simulateQ (seedEffects seeds)
        ((runFrontend (some slot) (RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none : RustM (Option Pqxdh.Bytes))) _).run before) =
        (runFrontend none (RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none : RustM (Option Pqxdh.Bytes))) _).run before
      rw [frontend_abort_return, frontend_abort_return]
      rfl
    | Ok completed => exact beacon_install_seed seeds index owner completed slot before

private theorem through_inner {I : Type} {spec : OracleSpec I}
    (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (impl : QueryImpl spec (OracleComp (EnvEffects n)))
    (same : ∀ query,
      simulateQ (seedEffects seeds)
          (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot) (impl query)) =
        simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none) (impl query))
    (work : OracleComp spec A) :
    simulateQ (seedEffects seeds)
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot) (simulateQ impl work)) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none) (simulateQ impl work) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    rw [same query]
    exact bind_congr ih

private theorem primitive_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (crypto : Pqxdh.Crypto) (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (query : RawCtxSourceOpen.NativeSpec.Domain) :
    simulateQ (seedEffects seeds)
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
          (PqxdhDeploymentEnvironment.primFwd crypto source query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none)
        (PqxdhDeploymentEnvironment.primFwd crypto source query) := by
  rcases query with kdf | (bytes | input)
  · rfl
  · simp only [PqxdhDeploymentEnvironment.primFwd, PqxdhDeploymentEnvironment.request,
      simulateQ_map, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route, seedEffects]
  · rfl

private theorem shared_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : MldsaSharedNative.Spec.Domain) :
    simulateQ (seedEffects seeds)
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
          (RegistrationBoundSourceCompiler.sharedCompiler source writer query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none)
        (RegistrationBoundSourceCompiler.sharedCompiler source writer query) := by
  cases query with
  | inl hash => rfl
  | inr request =>
    exact through_inner seeds slot (PqxdhDeploymentEnvironment.primFwd source.crypto source)
      (primitive_routing seeds slot source.crypto source) (RawCtxMixedShared.sharedAdapter source.crypto writer request)

private theorem raw_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawSealBridge.Spec.Domain) :
    simulateQ (seedEffects seeds)
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
          (RegistrationBoundSourceCompiler.rawCompiler source writer query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none)
        (RegistrationBoundSourceCompiler.rawCompiler source writer query) :=
  through_inner seeds slot (RegistrationBoundSourceCompiler.sharedCompiler source writer)
    (shared_routing seeds slot source writer) (RegistrationBoundSourceCompiler.rawCallbacks source query)

/-- The actual source Beacon reader emits only its original pure primitive replies and shared hashes. Neither its public opening effects nor any optional failure can inspect or install a hidden slot. -/
theorem beacon_read_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (writer : RawCtxMixedShared.Writer)
    (query : RegistrationRawReceiveBridge.Spec.Domain) :
    simulateQ (seedEffects seeds)
        (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route slot)
          (RegistrationBeaconRecordSourceProgram.read source writer query)) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.route none)
        (RegistrationBeaconRecordSourceProgram.read source writer query) :=
  through_inner seeds slot (RegistrationBoundSourceCompiler.rawCompiler source writer)
    (raw_routing seeds slot source writer) (RegistrationNativePairedBeaconService.read source query)

section Reader
variable {I : Type} {base : OracleSpec I}

private theorem charged_read_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (query : RegistrationRawReceiveBridge.Spec.Domain) :
    Quiet (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query) :=
  RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _)
    (fun _ => lift_quiet _)

private theorem charged_read_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationRawReceiveBridge.Spec.Domain) (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((runFrontend slot (RegistrationBeaconChargedNative.read setup wire query)
        (charged_read_quiet setup wire query)).run before) =
      (runFrontend none (RegistrationBeaconChargedNative.read setup wire query)
        (charged_read_quiet setup wire query)).run before := by
  let charge : Frontend n KemSK mlSource Unit :=
    RegistrationBeaconChargedNative.charge (RegistrationBeaconChargedNative.kind query)
  let job : Frontend n KemSK mlSource (RegistrationRawReceiveBridge.Spec.Range query) :=
    RegistrationBeaconChargedNative.lift (RegistrationBeaconRecordSourceProgram.read setup.source wire.frameWrite query)
  have chargeQuiet : Quiet charge := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _
  have jobQuiet : Quiet job := lift_quiet _
  have bodyQuiet := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet
    charge (fun _ => job) chargeQuiet (fun _ => jobQuiet)
  have source : RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire query = (charge >>= fun _ => job) := rfl
  rw [run_frontend_congr slot _ _ (charged_read_quiet setup wire query) bodyQuiet source before,
    run_frontend_congr none _ _ (charged_read_quiet setup wire query) bodyQuiet source before,
    run_frontend_bind slot charge (fun _ => job) chargeQuiet (fun _ => jobQuiet) before,
    run_frontend_bind none charge (fun _ => job) chargeQuiet (fun _ => jobQuiet) before,
    simulateQ_bind, frontend_charge_seed]
  apply bind_congr
  intro charged
  rw [run_frontend_lift, run_frontend_lift, simulateQ_map, beacon_read_routing]

private theorem read_program_quiet (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (work : OracleComp RegistrationRawReceiveBridge.Spec A) :
    Quiet (simulateQ (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
      (Auxiliary := RegistrationServerRoleBackend.State) setup wire) work) :=
  RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet _ _ (charged_read_quiet setup wire) work

private theorem read_program_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationRawReceiveBridge.Spec A) (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((runFrontend slot (simulateQ (RegistrationBeaconChargedNative.read setup wire) work)
        (read_program_quiet setup wire work)).run before) =
      (runFrontend none (simulateQ (RegistrationBeaconChargedNative.read setup wire) work)
        (read_program_quiet setup wire work)).run before := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => simp only [simulateQ_pure, run_frontend_pure]
  | query_bind query next ih =>
    let head : Frontend n KemSK mlSource (RegistrationRawReceiveBridge.Spec.Range query) :=
      RegistrationBeaconChargedNative.read setup wire query
    let tail : RegistrationRawReceiveBridge.Spec.Range query → Frontend n KemSK mlSource A :=
      fun reply => simulateQ (RegistrationBeaconChargedNative.read setup wire) (next reply)
    have headQuiet : Quiet head := charged_read_quiet setup wire query
    have tailQuiet : ∀ reply, Quiet (tail reply) := fun reply => read_program_quiet setup wire (next reply)
    have bodyQuiet := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet head tail headQuiet tailQuiet
    have source : simulateQ (RegistrationBeaconChargedNative.read (n := n) (source := mlSource)
        (Auxiliary := RegistrationServerRoleBackend.State) setup wire)
        ((RegistrationRawReceiveBridge.Spec.query query : OracleComp RegistrationRawReceiveBridge.Spec _) >>= next) =
        (head >>= tail) := by
      rw [simulateQ_bind, simulateQ_spec_query]
    rw [run_frontend_congr slot _ _
        (read_program_quiet setup wire ((RegistrationRawReceiveBridge.Spec.query query : OracleComp RegistrationRawReceiveBridge.Spec _) >>= next))
        bodyQuiet source before,
      run_frontend_congr none _ _
        (read_program_quiet setup wire ((RegistrationRawReceiveBridge.Spec.query query : OracleComp RegistrationRawReceiveBridge.Spec _) >>= next))
        bodyQuiet source before,
      run_frontend_bind slot head tail headQuiet tailQuiet before,
      run_frontend_bind none head tail headQuiet tailQuiet before,
      simulateQ_bind, charged_read_routing]
    exact bind_congr fun result => ih result.1 result.2

private theorem charge_prefix_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (kind : RegistrationWorldAgreement.RecordCall) (work : Frontend n KemSK mlSource A) (quiet : Quiet work)
    (same : ∀ before : Tail n mlSource KemSK P,
      simulateQ (seedEffects seeds) ((runFrontend slot work quiet).run before) =
        (runFrontend none work quiet).run before)
    (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((runFrontend slot (RegistrationBeaconChargedNative.charge kind >>= fun _ => work)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
          (show Quiet (RegistrationBeaconChargedNative.charge kind) from
            RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _)
          (fun _ => quiet))).run before) =
      (runFrontend none (RegistrationBeaconChargedNative.charge kind >>= fun _ => work)
        (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
          (show Quiet (RegistrationBeaconChargedNative.charge kind) from
            RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _)
          (fun _ => quiet))).run before := by
  have chargeQuiet : Quiet (RegistrationBeaconChargedNative.charge kind : Frontend n KemSK mlSource Unit) :=
    RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _
  rw [run_frontend_bind slot (RegistrationBeaconChargedNative.charge kind) (fun _ => work)
      chargeQuiet (fun _ => quiet) before,
    run_frontend_bind none (RegistrationBeaconChargedNative.charge kind) (fun _ => work)
      chargeQuiet (fun _ => quiet) before,
    simulateQ_bind, frontend_charge_seed]
  exact bind_congr fun result => same result.2

/-- The complete original Beacon opening, with both actual KDF charges and every adaptive source primitive, is independent of installation routing and private assigned seeds. -/
theorem beacon_opening_routing (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Option (Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (agreed : RegistrationBeaconBoundSource.PublicAgreement) (output : PqxdhServerAuthKeySchedule.Output)
    (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((runFrontend slot
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening setup wire agreed output)
        (opening_quiet setup wire agreed output)).run before) =
      (runFrontend none
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening setup wire agreed output)
        (opening_quiet setup wire agreed output)).run before := by
  let raw := simulateQ RegistrationRawReceiveBridge.modelAdapter
    (simulateQ RawCtxSourceOpen.nativeAdapter (RegistrationBeaconSeed.program setup.source agreed output))
  let job : Frontend n KemSK mlSource (RustM RegistrationBeaconRecordExecutor.Result) :=
    simulateQ (RegistrationBeaconChargedNative.read setup wire) raw
  have jobQuiet : Quiet job := read_program_quiet setup wire raw
  have jobSame := fun (state : Tail n mlSource KemSK P) => read_program_routing seeds slot setup wire raw state
  have firstQuiet : Quiet (RegistrationBeaconChargedNative.charge .initialKdf : Frontend n KemSK mlSource Unit) :=
    RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _
  have nextQuiet : Quiet (RegistrationBeaconChargedNative.charge .ratchetKdf : Frontend n KemSK mlSource Unit) :=
    RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.updateEnv_quiet _
  by_cases valid : RawCtxReceive.ValidFrame agreed.candidate.server_binding.identity_key_id
      (PqxdhRefinement.absBytes agreed.binding.associated_data) (RegistrationBeaconBoundSource.frame agreed)
  · let tail : Frontend n KemSK mlSource (RustM RegistrationBeaconRecordExecutor.Result) :=
      RegistrationBeaconChargedNative.charge .ratchetKdf >>= fun _ => job
    have tailQuiet : Quiet tail := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _
      nextQuiet (fun _ => jobQuiet)
    have wholeQuiet := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet
      (RegistrationBeaconChargedNative.charge .initialKdf) (fun _ => tail) firstQuiet (fun _ => tailQuiet)
    have source : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
        (n := n) (mlSource := mlSource) setup wire agreed output =
        (RegistrationBeaconChargedNative.charge .initialKdf >>= fun _ => tail) := by
      dsimp only [tail, job, raw]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening,
        valid, ite_true, RegistrationBeaconChargedSource.primitive, QueryImpl.simulateQ_compose]
    rw [run_frontend_congr slot _ _ (opening_quiet setup wire agreed output) wholeQuiet source before,
      run_frontend_congr none _ _ (opening_quiet setup wire agreed output) wholeQuiet source before]
    exact charge_prefix_routing seeds slot .initialKdf tail tailQuiet
      (fun state => charge_prefix_routing seeds slot .ratchetKdf job jobQuiet jobSame state) before
  · have wholeQuiet := RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet
      (RegistrationBeaconChargedNative.charge .initialKdf) (fun _ => job) firstQuiet (fun _ => jobQuiet)
    have source : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
        (n := n) (mlSource := mlSource) setup wire agreed output =
        (RegistrationBeaconChargedNative.charge .initialKdf >>= fun _ => job) := by
      dsimp only [job, raw]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening,
        valid, ite_false, RegistrationBeaconChargedSource.primitive, QueryImpl.simulateQ_compose]
    rw [run_frontend_congr slot _ _ (opening_quiet setup wire agreed output) wholeQuiet source before,
      run_frontend_congr none _ _ (opening_quiet setup wire agreed output) wholeQuiet source before]
    exact charge_prefix_routing seeds slot .initialKdf job jobQuiet jobSame before

private theorem mapped_frontend_quiet (work : Frontend n KemSK mlSource A) (f : A → B) (quiet : Quiet work) :
    Quiet (f <$> work) := by
  intro owners environment
  simp only [StateT.run_map]
  exact (isQueryBound_map_iff _ _ () _ _).2 (quiet owners environment)

/-- At fixed material the actual complete opening changes only its retained completed kernel, for any two seed pairs. -/
theorem opening_seed_replace (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (wire : RegistrationNativeWire.Wire) (agreed : RegistrationBeaconBoundSource.PublicAgreement)
    (material : PqxdhDeploymentHiddenLayout.Material) (first second : PqxdhRecordLiftSeed.Seed) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
        (n := n) (mlSource := mlSource) setup wire agreed (PqxdhDeploymentHiddenLayout.joinOutput material second) =
      RegistrationBeaconSeed.replace (PqxdhRecordLiftWorld.kernel .beacon second) <$>
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening
          (n := n) (mlSource := mlSource) setup wire agreed (PqxdhDeploymentHiddenLayout.joinOutput material first) := by
  rw [beacon_opening_seed setup wire agreed material second,
    beacon_opening_seed setup wire agreed material first, Functor.map_map]
  apply congrArg (fun observe => observe <$>
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening (n := n) (mlSource := mlSource)
      setup wire agreed (PqxdhDeploymentHiddenLayout.joinOutput material RegistrationBeaconSeed.fixedSeed))
  funext opened
  cases opened with
  | fail error => rfl
  | div => rfl
  | ok value => cases value <;> rfl

/-- The complete original entry-fed Beacon post-opening callback materializes its hidden slot to the assigned seed, retaining every readiness/failure branch, actual opening and original install refusal. -/
theorem beacon_posttail_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (slot : Slot n)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner mlSource)
    (ready : RustM (Option RegistrationNativePlatformPublicAdapterArchivalRootReference.Beacon))
    (material : PqxdhDeploymentHiddenLayout.Material) (first : PqxdhRecordLiftSeed.Seed)
    (before : Tail n mlSource KemSK P) :
    simulateQ (seedEffects seeds)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail (some slot) setup wire
        index owner ready (some (PqxdhDeploymentHiddenLayout.joinOutput material first))).run before) =
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.postTail none setup wire
        index owner ready (some (PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot)))).run before := by
  cases ready with
  | fail error =>
    change simulateQ (seedEffects seeds)
      ((runFrontend (some slot) (RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error : RustM (Option Pqxdh.Bytes))) _).run before) =
        (runFrontend none (RegistrationNativeBeaconFrontend.abort owner *> pure (.fail error : RustM (Option Pqxdh.Bytes))) _).run before
    rw [frontend_abort_return, frontend_abort_return]
    rfl
  | div =>
    change simulateQ (seedEffects seeds)
      ((runFrontend (some slot) (RegistrationNativeBeaconFrontend.abort owner *> pure (.div : RustM (Option Pqxdh.Bytes))) _).run before) =
        (runFrontend none (RegistrationNativeBeaconFrontend.abort owner *> pure (.div : RustM (Option Pqxdh.Bytes))) _).run before
    rw [frontend_abort_return, frontend_abort_return]
    rfl
  | ok found => cases found with
    | none =>
      change simulateQ (seedEffects seeds)
        ((runFrontend (some slot) (RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none : RustM (Option Pqxdh.Bytes))) _).run before) =
          (runFrontend none (RegistrationNativeBeaconFrontend.abort owner *> pure (.ok none : RustM (Option Pqxdh.Bytes))) _).run before
      rw [frontend_abort_return, frontend_abort_return]
      rfl
    | some ready =>
      let firstOpen : Frontend n KemSK mlSource (RustM RegistrationBeaconRecordExecutor.Result) :=
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening setup wire
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.descriptor ready)
          (PqxdhDeploymentHiddenLayout.joinOutput material first)
      let secondOpen : Frontend n KemSK mlSource (RustM RegistrationBeaconRecordExecutor.Result) :=
        RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.opening setup wire
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.descriptor ready)
          (PqxdhDeploymentHiddenLayout.joinOutput material (seeds slot))
      let finish := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksFinish.settle (n := n) (KemSK := KemSK) index owner
      have firstQuiet : Quiet firstOpen := opening_quiet _ _ _ _
      have secondQuiet : Quiet secondOpen := opening_quiet _ _ _ _
      have finishQuiet : ∀ opened, Quiet (finish opened) := settle_quiet index owner
      change simulateQ (seedEffects seeds)
        ((runFrontend (some slot) (firstOpen >>= finish)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _ firstQuiet finishQuiet)).run before) =
        (runFrontend none (secondOpen >>= finish)
          (RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.bind_quiet _ _ secondQuiet finishQuiet)).run before
      rw [run_frontend_bind (some slot) firstOpen finish firstQuiet finishQuiet before,
        run_frontend_bind none secondOpen finish secondQuiet finishQuiet before,
        simulateQ_bind, beacon_opening_routing]
      let replace := RegistrationBeaconSeed.replace (PqxdhRecordLiftWorld.kernel .beacon (seeds slot))
      have mappedQuiet : Quiet (replace <$> firstOpen) := mapped_frontend_quiet firstOpen replace firstQuiet
      have same : secondOpen = replace <$> firstOpen := opening_seed_replace setup wire _ material first (seeds slot)
      rw [run_frontend_congr none secondOpen (replace <$> firstOpen) secondQuiet mappedQuiet same before,
        run_frontend_map none firstOpen replace firstQuiet mappedQuiet before, bind_map_left]
      apply bind_congr
      intro opened
      exact beacon_settle_seed seeds slot index owner opened.1 opened.2

end Reader

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_map

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_map excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_lift

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.run_frontend_lift excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_charge_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_charge_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.frontend_charge_seed excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_settle_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_settle_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_settle_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_install_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_read_routing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_read_routing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_read_routing excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_routing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_routing

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_routing includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_read_routing]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_posttail_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_posttail_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_posttail_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_settle_seed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_routing]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_seed_replace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_seed_replace

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.opening_seed_replace includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.beacon_opening_seed]
