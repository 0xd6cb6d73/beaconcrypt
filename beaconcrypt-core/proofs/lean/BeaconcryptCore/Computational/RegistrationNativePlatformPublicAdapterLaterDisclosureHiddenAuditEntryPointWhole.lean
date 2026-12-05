-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryPointNative

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The complete named-miss client retains the original startup, preparation, ledger and post work under lazy interpretation. The actual cold state supplies the sampler invariant; no capacity or execution certificate is supplied by a caller. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec coinLift)
variable {n : Nat}

private theorem point_world_suffix {A B : Type} (work : OracleComp (EntryWorldPointSpec n) A)
    (next : A → OracleComp (WorldSpec n) B) (before : EntryPointAux n) :
    Prod.fst <$> (simulateQ entryWorldLazy (work >>= fun value => simulateQ entryWorldOriginal (next value))).run before =
      (Prod.fst <$> (simulateQ entryWorldLazy work).run before) >>= next := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind, entry_world_original_lazy, Functor.map_map, bind_map_left]
  exact bind_congr fun _ => id_map _

private theorem point_world_prefix {A B : Type} (work : OracleComp (WorldSpec n) A)
    (next : A → OracleComp (EntryWorldPointSpec n) B) (before : EntryPointAux n) :
    Prod.fst <$> (simulateQ entryWorldLazy (simulateQ entryWorldOriginal work >>= next)).run before =
      work >>= fun value => Prod.fst <$> (simulateQ entryWorldLazy (next value)).run before := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind, entry_world_original_lazy, bind_map_left]

private theorem whole_first_touch_coins {A : Type} (work : ProbComp A) (before : EntryPointAux n) :
    (simulateQ RegistrationNativeG3FirstTouch.lazySlots (simulateQ entryWorldPointCoins work)).run before =
      (fun result => (result, before)) <$> work := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value => rfl
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, entryWorldPointCoins, StateT.run_bind, map_bind]
    have head : (RegistrationNativeG3FirstTouch.lazySlots (.inl query)).run before =
        (fun reply => (reply, before)) <$> (unifSpec.query query : ProbComp _) :=
      PqxdhRegistrationJointKemSecondEntry.slot_coin _ query before
    rw [head, bind_map_left]
    exact bind_congr fun reply => ih reply before

private theorem whole_world_metric_coins {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : ProbComp A) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route) (simulateQ coinLift work)).run before =
      (fun result => (result, RegistrationNativeG3MetricWorld.mask before)) <$> work := by
  calc
    _ = (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route) (simulateQ coinLift work)).run
        (RegistrationNativeG3MetricWorld.mask before) :=
      RegistrationNativeG3MetricWorld.handler_program_mask setup codec route (simulateQ coinLift work) before
    _ = _ := by
      have law := RegistrationNativeG3MetricCoins.program_source setup codec route work before
      have same : RegistrationNativeG3MetricCoins.program (n := n) work = simulateQ coinLift work := by
        rw [RegistrationNativeG3MetricCoins.program, ← QueryImpl.simulateQ_compose]
        congr 1
      rw [same] at law
      exact law

private theorem whole_lift_nested {ι S T A : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT T ProbComp)) (work : OracleComp spec A) (before : S) (inner : T) :
    (simulateQ impl ((StateT.lift work : StateT S (OracleComp spec) A).run before)).run inner =
      (fun result => ((result.1, before), result.2)) <$> (simulateQ impl work).run inner := by
  simp only [StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map]

private theorem whole_metric_lazy_step {ι KemSK Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (query : (EntryWorldPointSpec n).Domain)
    (aux : EntryPointAux n) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id (fun state : EntryPointAux n × PqxdhRecordLiftWorld.State n =>
      (RegistrationNativeG3MetricWorld.mask state.2, state.1)) <$>
        (((RegistrationNativeG3MetricWorld.handler setup codec route).mapStateTBase entryWorldLazy).flattenStateT query).run
          (aux, before) =
      ((RegistrationNativeG3FirstTouch.lazySlots.mapStateTBase
        (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))).flattenStateT query).run
          (RegistrationNativeG3MetricWorld.mask before, aux) := by
  rw [QueryImpl.flattenStateT_mapStateTBase_apply_run, QueryImpl.flattenStateT_mapStateTBase_apply_run]
  rcases query with query | point
  · change Prod.map id (fun state : EntryPointAux n × PqxdhRecordLiftWorld.State n =>
        (RegistrationNativeG3MetricWorld.mask state.2, state.1)) <$>
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          ((StateT.lift (OracleComp.lift ((WorldSpec n).query query)) :
            StateT (EntryPointAux n) (OracleComp (WorldSpec n)) _).run aux)).run before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ RegistrationNativeG3FirstTouch.lazySlots (simulateQ entryWorldPointCoins
          ((RegistrationNativeG3MetricWorld.handler setup codec route query).run
            (RegistrationNativeG3MetricWorld.mask before)))).run aux
    rw [whole_lift_nested, simulateQ_spec_query, whole_first_touch_coins]
    have law := congrArg (fun run => (fun result => (result.1, (result.2, aux))) <$> run)
      (RegistrationNativeG3MetricWorld.handler_mask setup codec route query before)
    simpa only [Functor.map_map, Prod.map, id_eq] using law
  · change Prod.map id (fun state : EntryPointAux n × PqxdhRecordLiftWorld.State n =>
        (RegistrationNativeG3MetricWorld.mask state.2, state.1)) <$>
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (simulateQ coinLift ((RegistrationNativeG3FirstTouch.lazySlots (.inr point)).run aux))).run before) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ RegistrationNativeG3FirstTouch.lazySlots
          ((StateT.lift (OracleComp.lift (RegistrationNativeG3FirstTouch.Spec.query (.inr point))) :
            StateT (PqxdhRecordLiftWorld.State n) (OracleComp RegistrationNativeG3FirstTouch.Spec) _).run
              (RegistrationNativeG3MetricWorld.mask before))).run aux
    rw [whole_lift_nested, simulateQ_spec_query]
    have law := congrArg (fun run => (fun result => (result.1.1, (result.2, result.1.2))) <$> run)
      (whole_world_metric_coins setup codec route ((RegistrationNativeG3FirstTouch.lazySlots (.inr point)).run aux) before)
    simpa only [Functor.map_map, Prod.map, id_eq] using law

/-- The stateful lazy point sampler commutes with the actual normalized World on every adaptive program. The full allocator/cache and semantic World are retained; only the named accounting fields are explicitly masked. -/
theorem entry_world_point_metric_lazy {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (aux : EntryPointAux n) (before : PqxdhRecordLiftWorld.State n) :
    (fun result => ((result.1.1, RegistrationNativeG3MetricWorld.mask result.2), result.1.2)) <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          ((simulateQ entryWorldLazy work).run aux)).run before =
      (simulateQ RegistrationNativeG3FirstTouch.lazySlots
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
          (RegistrationNativeG3MetricWorld.mask before))).run aux := by
  have law := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (((RegistrationNativeG3MetricWorld.handler setup codec route).mapStateTBase entryWorldLazy).flattenStateT)
    ((RegistrationNativeG3FirstTouch.lazySlots.mapStateTBase
      (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))).flattenStateT)
    (fun state : EntryPointAux n × PqxdhRecordLiftWorld.State n => (RegistrationNativeG3MetricWorld.mask state.2, state.1))
    (fun query current => whole_metric_lazy_step setup codec route query current.1 current.2) work (aux, before)
  have mapped := congrArg (fun run => (fun result => ((result.1, result.2.1), result.2.2)) <$> run) law
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  simpa only [Functor.map_map, Prod.map, id_eq] using mapped

private theorem whole_metric_drop {ι KemSK Reader Response A : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (route : RawCtxServerRouting.SenderDecoder) (work : OracleComp (EntryWorldPointSpec n) A)
    (aux : EntryPointAux n) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (Prod.fst <$> (simulateQ entryWorldLazy work).run aux)).run before =
      Prod.fst <$> (simulateQ RegistrationNativeG3FirstTouch.lazySlots
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route)) work).run
          (RegistrationNativeG3MetricWorld.mask before))).run aux := by
  have mapped := congrArg (fun run => Prod.fst <$> run)
    (entry_world_point_metric_lazy setup codec route work aux before)
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq] using mapped

section Gated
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
local notation "reserveEnv" => RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA (n := n) (mlSource := mlSource)
  (KemSK := KemSK) reserveFrame

/-- The complete original ledger and post continuation have their exact lazy source law, after projecting only the private sampler bookkeeping. -/
theorem entry_point_gated_program_lazy {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (aux : EntryPointAux n) (holds : EntryPointInvariant initial.entry aux)
    (live : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.FlightRefs initial.entry) :
    Prod.fst <$> (simulateQ entryWorldLazy (entryPointGatedProgram setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
      crypto codec serverKeyId bounds work created initial hmac continuation)).run aux =
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program actualEnv reserveEnv crypto codec serverKeyId bounds
      work created initial hmac continuation := by
  rw [entryPointGatedProgram, point_world_suffix]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map,
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program, RegistrationNativePlatformGatedNativeEntropy.program,
    bind_map_left]
  have native := (entry_point_native_program_lazy setup checks representation writer credential view failure allocation reserveRegistration
    reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
    (RegistrationNativeLedger.wrap crypto codec serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))
    initial aux holds live).1
  rw [entry_world_run_nested] at native
  simp only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta] at native
  have mapped := congrArg (fun run => run >>= fun result =>
    RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation
      (some (PqxdhRegistrationJointServerBirth.encode created, result))) native
  simpa only [bind_map_left] using mapped

end Gated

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

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the lazy first-touch source law from the empty private sampler. Cold startup supplies all invariants internally; startup failure, preparation, full ledger and post continuation remain original. -/
theorem entry_point_work_lazy (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    Prod.fst <$> (simulateQ entryWorldLazy
      (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) =
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget previous
      ensureInit identityIndex serverKeyId hidden target := by
  rw [entryPointWorkWith, point_world_prefix]
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith
  apply bind_congr
  intro started
  cases started with
  | none => rfl
  | some initial =>
    rw [point_world_prefix]
    apply bind_congr
    intro prepared
    have startFacts := entry_point_startup_invariant previous initial
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf] using
      entry_point_gated_program_lazy setup checks configuration.agreement.representation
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
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) startFacts.1 startFacts.2

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the lazy first-touch probability source after the explicit accounting mask. It retains its whole outcome and semantic World and removes only private sampler state. -/
theorem entry_point_work_first_touch_source {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before =
      Prod.fst <$> RegistrationNativeG3FirstTouchEager.lazyRun (n := n)
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
          (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
            (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc ∅ := by
  calc
    _ = (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
          previous ensureInit identityIndex serverKeyId hidden target)).run (RegistrationNativeG3MetricWorld.mask before) :=
      RegistrationNativeG3MetricWorld.program_source setup codec route _ before
    _ = Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before :=
      (RegistrationNativeG3MetricWorld.handler_program_mask setup codec route _ before).symm
    _ = _ := by
      rw [← entry_point_work_lazy configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target]
      have law := whole_metric_drop setup codec route
        (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) before
      simpa only [RegistrationNativeG3FirstTouchEager.lazyRun, Functor.map_map, Prod.map, id_eq] using law

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the same full outcome and semantic World law with one eager full-output table. Concrete overflow draws are retained; there is no query-cap or freshness premise. -/
theorem entry_point_work_eager {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          Prod.fst <$> RegistrationNativeG3FirstTouchEager.fixedRun outputs
            ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
              (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc) := by
  rw [entry_point_work_first_touch_source configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route hidden target before]
  have law := LazyOracleDiscard.LawEq.map Prod.fst (RegistrationNativeG3FirstTouchEager.cached_eager
    ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
      (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
        (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc
    (∅ : RegistrationNativeG3FirstTouch.Cache n))
  simpa only [map_bind, OracleComp.completeTable_empty] using law

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the independent material/seed table law. The first 44 bytes and remaining 64 bytes are split through the existing exact table bijection; concrete overflow remains in the same continuation. -/
theorem entry_point_work_split {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.workWith (n := n) configuration bounds first second budget
            previous ensureInit identityIndex serverKeyId hidden target)).run before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          Prod.fst <$> RegistrationNativeG3FirstTouchEager.fixedRun (RegistrationNativeG3Tables.join materials seeds)
            ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
              (entryPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc) :=
  (entry_point_work_eager configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route hidden target before).trans
    (RegistrationNativeG3Tables.uniform_tables _)

end Client

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_lazy includes [BeaconcryptCore.Computational.RegistrationNativeG3MetricWorld.handler_mask, BeaconcryptCore.Computational.RegistrationNativeG3MetricCoins.program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_native_program_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_gated_program_lazy, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_startup_invariant]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_first_touch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_first_touch_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_first_touch_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_lazy, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_eager

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_eager includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouchEager.cached_eager]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_split includes [BeaconcryptCore.Computational.RegistrationNativeG3Tables.uniform_tables, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_point_work_eager]
