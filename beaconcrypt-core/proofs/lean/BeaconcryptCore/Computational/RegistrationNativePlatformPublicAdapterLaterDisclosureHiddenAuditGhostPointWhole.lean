-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostPointNative

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Whole original Ghost source laws, including actual startup, Prepared, the full adaptive ledger/post computation and concrete full-output overflow. Finite eager material/seed tables preserve the actual log and source outcome. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
variable {n : Nat}

private theorem point_world_prefix {A B : Type} (work : OracleComp (WorldSpec n) A)
    (next : A → OracleComp (EntryWorldPointSpec n) B) (before : EntryPointAux n) :
    Prod.fst <$> (simulateQ entryWorldLazy (simulateQ entryWorldOriginal work >>= next)).run before =
      work >>= fun value => Prod.fst <$> (simulateQ entryWorldLazy (next value)).run before := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind, entry_world_original_lazy, bind_map_left]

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

/-- The binding decorated projection: common Value/ledger, actual note log and final inFlight. Private EA bookkeeping and the created record are not observer inputs. -/
def decoratedPublic {mlSource : RegistrationNativeMldsa.Source} {KemSK P Value : Type}
    (outcome : RegistrationNativeEntropyRun.Outcome
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.EA n mlSource KemSK P × Log n) Value) :
    Option ((Value × RegistrationNativeLedger.State) × Log n × List RegistrationNativeSecretWord.Key) :=
  outcome.map fun finished => (finished.2.1, finished.2.2.2, finished.2.2.1.entry.inFlight)

section Client
open AdapterPublicWrapperRequestMonad
open _root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT (RustT)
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


local notation "actualW" => (fun (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) =>
  ghostWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf hidden) target)

/-- The complete original client with actual startup and Prepared draws retained, naming only actual entry misses inside the gated first phase. -/
noncomputable def ghostPointWorkWith (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    OracleComp (EntryWorldPointSpec n) (RegistrationNativeEntropyRun.Outcome (EA n source KemSK P × Log n) (Value × Out)) := do
  let started ← simulateQ entryWorldOriginal
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) (KemSK := KemSK)
      setup source ensureInit identityIndex serverKeyId)
  match started with
  | none => pure none
  | some initial =>
    let prepared ← simulateQ entryWorldOriginal
      (simulateQ coinLift (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2))
    ghostPointGatedProgram setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
      hidden target.1.val target.2.val prepared setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) setup.hmac
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostContinuation (second initial.public))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Uniform interpretation gives the exact complete original known or hidden client, including startup failure, actual preparation, original ledger, adaptive replies and full post continuation. -/
theorem ghost_point_work_source (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    simulateQ entryWorldUniform
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target) =
    actualW hidden target := by
  simp only [ghostPointWorkWith, ghostWorkWith,
    simulateQ_bind, entry_world_original_source]
  apply bind_congr
  intro started
  cases started with
  | none => rfl
  | some initial =>
    simp only [simulateQ_bind, entry_world_original_source]
    apply bind_congr
    intro prepared
    simpa only [ghostEnvOfWith] using
      ghost_point_gated_program_source setup checks configuration.agreement.representation
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
        configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
        hidden target.1.val target.2.val prepared setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        initial.public.serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
        initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostContinuation (second initial.public))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the lazy first-touch source law from the empty private sampler. Cold startup supplies all invariants internally; startup failure, preparation, full ledger and post continuation remain original. -/
theorem ghost_point_work_lazy (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    Prod.fst <$> (simulateQ entryWorldLazy
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) =
    actualW hidden target := by
  rw [ghostPointWorkWith, point_world_prefix]
  unfold ghostWorkWith
  apply bind_congr
  intro started
  cases started with
  | none => rfl
  | some initial =>
    rw [point_world_prefix]
    apply bind_congr
    intro prepared
    have startFacts := entry_point_startup_invariant previous initial
    simpa only [ghostEnvOfWith] using
      ghost_point_gated_program_lazy setup checks configuration.agreement.representation
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
        configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
        configuration.reserveRegistration configuration.reservePeer configuration.erased
        (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
        hidden target.1.val target.2.val prepared setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        initial.public.serverKeyId bounds
        (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
        initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostContinuation (second initial.public))
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) startFacts

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the lazy first-touch probability source after the explicit accounting mask. It retains its whole outcome and semantic World and removes only private sampler state. -/
theorem ghost_point_work_first_touch_source {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (actualW hidden target)).run before =
      Prod.fst <$> RegistrationNativeG3FirstTouchEager.lazyRun (n := n)
        ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
          (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
            (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc ∅ := by
  calc
    _ = (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
        (actualW hidden target)).run (RegistrationNativeG3MetricWorld.mask before) :=
      RegistrationNativeG3MetricWorld.program_source setup codec route _ before
    _ = Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
          (actualW hidden target)).run before :=
      (RegistrationNativeG3MetricWorld.handler_program_mask setup codec route _ before).symm
    _ = _ := by
      rw [← ghost_point_work_lazy configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target]
      have law := whole_metric_drop setup codec route
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)
        (PqxdhRegistrationJointKemSecondEntry.emptyAlloc, ∅) before
      simpa only [RegistrationNativeG3FirstTouchEager.lazyRun, Functor.map_map, Prod.map, id_eq] using law

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the same full outcome and semantic World law with one eager full-output table. Concrete overflow draws are retained; there is no query-cap or freshness premise. -/
theorem ghost_point_work_eager {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (actualW hidden target)).run before)
      (do let outputs ← $ᵗ RegistrationNativeG3FirstTouch.Table n
          Prod.fst <$> RegistrationNativeG3FirstTouchEager.fixedRun outputs
            ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
              (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc) := by
  rw [ghost_point_work_first_touch_source configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    codec route hidden target before]
  have law := LazyOracleDiscard.LawEq.map Prod.fst (RegistrationNativeG3FirstTouchEager.cached_eager
    ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
        (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc
    (∅ : RegistrationNativeG3FirstTouch.Cache n))
  simpa only [map_bind, OracleComp.completeTable_empty] using law

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual complete client has the independent material/seed table law. The first 44 bytes and remaining 64 bytes are split through the existing exact table bijection; concrete overflow remains in the same continuation. -/
theorem ghost_point_work_split {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (Prod.map id RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route)
          (actualW hidden target)).run before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          Prod.fst <$> RegistrationNativeG3FirstTouchEager.fixedRun (RegistrationNativeG3Tables.join materials seeds)
            ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
              (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc) :=
  (ghost_point_work_eager configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route hidden target before).trans
    (RegistrationNativeG3Tables.uniform_tables _)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The known specialization restores the EXACT accepted Ghost marginal, rather than a raw known client without its log. -/
theorem ghost_point_work_known_source (target : Fin budget.accept × Fin budget.capacity) :
    simulateQ entryWorldUniform
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.ghostWork (n := n) configuration bounds first second budget
        previous ensureInit identityIndex serverKeyId target := by
  rw [ghost_point_work_source]
  exact ghostWorkWith_known configuration bounds first second budget previous ensureInit identityIndex serverKeyId target

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The independent material/seed tables preserve the exact binding public/log/inFlight projection. Neither World accounting nor sampler state is included in this observer projection; actual overflow remains in the same continuation. -/
theorem ghost_point_work_public_split {Reader Response : Type}
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) (before : PqxdhRecordLiftWorld.State n) :
    LazyOracleDiscard.LawEq
      (decoratedPublic (n := n) (mlSource := source) (KemSK := KemSK) (P := P) <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup codec route) (actualW hidden target)).run' before)
      (do let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable n
          let seeds ← $ᵗ RegistrationNativeG3Tables.SeedTable n
          (fun result => decoratedPublic (n := n) (mlSource := source) (KemSK := KemSK) (P := P) result.1.1) <$>
            RegistrationNativeG3FirstTouchEager.fixedRun (RegistrationNativeG3Tables.join materials seeds)
              ((simulateQ (entryWorldPointInterpret (RegistrationNativeG3MetricWorld.handler setup codec route))
                (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)).run
                  (RegistrationNativeG3MetricWorld.mask before)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc) := by
  have mapped := LazyOracleDiscard.LawEq.map
    (fun result => decoratedPublic (n := n) (mlSource := source) (KemSK := KemSK) (P := P) result.1)
    (ghost_point_work_split configuration bounds first second budget previous ensureInit identityIndex serverKeyId codec route hidden target before)
  simpa only [StateT.run'_eq, Functor.map_map, map_bind, Prod.map_def, id_eq] using mapped

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedPublic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedPublic

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedPublic excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointWorkWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointWorkWith

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointWorkWith includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostPointGatedProgram]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_lazy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_lazy

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_lazy includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_gated_program_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_first_touch_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_first_touch_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_first_touch_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_world_point_metric_lazy]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_eager' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_eager

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_eager includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouchEager.cached_eager]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_split includes [BeaconcryptCore.Computational.RegistrationNativeG3Tables.uniform_tables]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_known_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_known_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghostWorkWith_known]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_public_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_public_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_public_split includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_work_split]
