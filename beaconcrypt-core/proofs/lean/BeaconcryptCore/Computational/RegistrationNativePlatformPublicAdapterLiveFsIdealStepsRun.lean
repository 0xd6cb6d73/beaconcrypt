-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsFirst
/-! Each original record query preserves the same masked joint view on initialized reachable states. The first-test and same-bit cases are assembled without changing the handler or its coin; support closure and absorbing badness then lift the comparison through every adaptive program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (AdversarySpec wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E J : Type} {base : OracleSpec J}
variable [primitive : AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)



open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (CoreState innerFlat)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (ledgerImplWith drawConst)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
local notation "codecP" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)

open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCoin (coinNext)

/-- A triggering first admitted test has the same masked joint law for the two fixed bits, with its original real coin. -/
theorem step_test (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (query : (AdversarySpec source KemSK).Domain) (before : FlatState n source P KemSK)
    (fire : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first before.1 &&
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query before.1) = true) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds false query).run before =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds true query).run before := by
  classical
  cases query with
  | inr request => simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, Bool.and_false, Bool.false_eq_true] at fire
  | inl query =>
      cases query with
      | inl command => simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, Bool.and_false, Bool.false_eq_true] at fire
      | inr secrecy =>
          cases secrecy with
          | fresh handle length => simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, Bool.and_false, Bool.false_eq_true] at fire
          | test handle left right =>
              have gates := Bool.and_eq_true_iff.mp fire
              have waiting : before.1.1.ledger.ledger.test = none := by
                simpa only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first, Option.isNone_iff_eq_none] using gates.1
              have admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right) := by
                exact of_decide_eq_true gates.2
              exact first_test_compare cfg rootIndex target world stop direction position serverKid bounds hcell
                false true handle left right before before rfl waiting waiting admitted

/-- Quiet queries are identical and the sole first-test trigger uses the accepted two-payload law; this comparison is valid even before reachability is imposed. -/
theorem step_bits (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (query : (AdversarySpec source KemSK).Domain) (before : FlatState n source P KemSK) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds false query).run before =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds true query).run before := by
  cases active : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first before.1 &&
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query before.1) with
  | false =>
      rw [step_quiet cfg rootIndex target world stop direction position serverKid bounds query before active]
  | true => exact step_test cfg rootIndex target world stop direction position serverKid bounds hcell query before active

section Initialized
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

/-- Every actual query has the same masked joint law from projection-equal states in the initialized joint closure. Stored test-count positivity is derived from that closure. -/
theorem congr {R : Type} (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (hcell : (direction, position) ≠ (.serverToBeacon, 0)) (bit : Bool)
    (query : (AdversarySpec source KemSK).Domain) (leftBefore rightBefore : FlatState n source P KemSK)
    (leftReach : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) leftBefore)
    (rightReach : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) rightBefore)
    (same : piR direction position leftBefore = piR direction position rightBefore)
    (_safe : ¬ badR (piR direction position leftBefore)) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit query).run leftBefore =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit query).run rightBefore := by
  classical
  cases query with
  | inr request => exact read_masked_congr cfg rootIndex target world stop direction position serverKid bounds hcell bit request leftBefore rightBefore same
  | inl query =>
      cases query with
      | inl command => exact core_masked_congr cfg rootIndex target world stop direction position serverKid bounds hcell bit command leftBefore rightBefore same
      | inr secrecy =>
          cases secrecy with
          | fresh handle length => exact fresh_masked_congr cfg rootIndex target world stop direction position serverKid bounds hcell bit handle length leftBefore rightBefore same
          | test handle left right =>
              cases present : leftBefore.1.1.ledger.ledger.test with
              | none =>
                  have waiting := (test_waiting_view leftBefore.1.1 rightBefore.1.1 (piR_fields direction position leftBefore rightBefore same).1).mp present
                  by_cases admitted : PqxdhDeploymentSecrecy.Admissible (TranscriptAuthParts.absSlice left) (TranscriptAuthParts.absSlice right)
                  · exact first_test_compare cfg rootIndex target world stop direction position serverKid bounds hcell bit bit
                      handle left right leftBefore rightBefore same present waiting admitted
                  · exact (test_not_admitted_congr cfg rootIndex target world stop direction position serverKid bounds bit handle left right admitted
                      leftBefore rightBefore same).map (maskOut badR)
              | some session =>
                  exact test_after_reachable_congr cfg rootIndex target world stop direction position serverKid bounds previous ready bit handle left right
                    leftBefore rightBefore leftReach rightReach same session present

/-- The actual initialized joint closure supplies all premises of the generic adaptive mask theorem, for every program and every reachable entering state. -/
theorem record_masked_ready {R A : Type} (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (hcell : (direction, position) ≠ (.serverToBeacon, 0))
    (program : OracleComp (AdversarySpec source KemSK) A) (before : FlatState n source P KemSK)
    (held : ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready) before) :
    maskOut badR <$> Prod.map id (piR direction position) <$>
        (simulateQ (recordFamily cfg rootIndex target world stop direction position serverKid bounds false) program).run before =ᵈ
      maskOut badR <$> Prod.map id (piR direction position) <$>
        (simulateQ (recordFamily cfg rootIndex target world stop direction position serverKid bounds true) program).run before := by
  apply masked_projection_on (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
    (piR direction position) badR
    (ReachR (recordFamily cfg rootIndex target world stop direction position serverKid bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready))
    (reach_closed _ _) (absorb cfg rootIndex target world stop direction position serverKid bounds)
    (congr cfg rootIndex target world stop direction position serverKid bounds previous ready hcell)
    (fun query state _ _ => step_bits cfg rootIndex target world stop direction position serverKid bounds hcell query state)
    program before held

end Initialized

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error A : Type} {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [standard : AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A)
variable (index : Fin (budget.accept + budget.finish)) (direction : Direction) (depth : Nat)


/-- The actual source runtime is initialized from this same Ready and single preparation. -/
noncomputable def runtimeR (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime
    (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
      configuration ready.initial.created ready.initial.credential target prepared) ready.initial

/-- The required record family is the unchanged actual record handler with its original real constant-bit coin. -/
noncomputable def H (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (bit : Bool) :=
  recordFamily (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds bit

/-- The same actual successful Ready and previous platform state supply the original initialized record state. -/
noncomputable def s0R (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.initial previous ready

/-- Joint reachability is the closure of both original bit handlers from this same original initialized state. -/
def SourceReachR (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK) : Prop :=
  ReachR (H (n := n) configuration target bounds index direction depth ready prepared world) (s0R previous ready) before

omit standard in
/-- The actual initialized source family supplies its reachable closure directly. -/
theorem source_closed (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (bit : Bool) (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (held : SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world before)
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (reached : result ∈ support ((H (n := n) configuration target bounds index direction depth ready prepared world bit query).run before)) :
    SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world result.2 :=
  ReachR.step bit query before result held reached

omit standard in
/-- Every state in the actual initialized joint closure has positive stored test counts internally. -/
theorem source_positive (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (held : SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world before) :
    PositiveTest before.1.1.ledger.ledger :=
  reachable_initial_positive (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth ready.initial.public.serverKeyId bounds
    previous ready before held

omit standard in
/-- Original runReady is exactly the H/s0R execution before its literal final result projection. -/
theorem source_ready (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)
    (bit : Bool) (program : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) A) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.runReady
      (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
        configuration ready.initial.created ready.initial.credential target prepared)
      index.val target world (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) ready.initial.public.serverKeyId bounds program previous ready =
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.project <$>
      (simulateQ (H (n := n) configuration target bounds index direction depth ready prepared world bit) program).run (s0R previous ready) := rfl

omit standard in
/-- Original slotRun retains the same public packet and truncated World after the exact H/s0R run. -/
theorem source_slot (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World) (bit : Bool) :
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun (n := n)
      configuration target index.val previous bounds adversary direction depth
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) world ready prepared =
      (fun result => (some ((ready.initial.public, (result.1, result.2.1.1)),
        RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.truncate direction depth world), result.2.2)) <$>
        (simulateQ (H (n := n) configuration target bounds index direction depth ready prepared world bit)
          (adversary ready.initial.public)).run (s0R previous ready) := by
  simp only [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.slotRun, source_ready, Functor.map_map]
  rfl

section SourceLaws
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK Rng source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
variable (world : RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.World)

omit standard in
/-- The actual initialized state is in its joint reachable closure by construction. -/
theorem source_initial :
    SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world (s0R previous ready) :=
  ReachR.init

omit standard in
/-- Badness is absorbing for the exact actual source family, on every state and for either bit. -/
theorem source_absorb (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (bad : badR (piR direction depth before))
    (result : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (reached : result ∈ support ((H (n := n) configuration target bounds index direction depth ready prepared world bit query).run before)) :
    badR (piR direction depth result.2) :=
  absorb (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds bit query before bad result reached

omit standard in
/-- Every nontriggering actual source query has the identical complete law for both supplied test bits. -/
theorem source_quiet
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (quiet : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first before.1 &&
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query before.1) = false) :
    (H (n := n) configuration target bounds index direction depth ready prepared world false query).run before =
      (H (n := n) configuration target bounds index direction depth ready prepared world true query).run before :=
  step_quiet (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds query before quiet

omit standard in
/-- A safe actually reachable source state either has no stored test or has count exactly one. -/
theorem source_single
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (held : SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world before)
    (safe : ¬ badR (piR direction depth before)) :
    before.1.1.ledger.ledger.test = none ∨
      ∃ session, before.1.1.ledger.ledger.test = some session ∧ session.count = 1 :=
  reachable_single (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds previous ready before held safe

omit standard in
/-- The actual source family inherits the first admitted-test comparison, retaining its original real coin. -/
theorem source_step (hcell : (direction, depth) ≠ (.serverToBeacon, 0))
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (fire : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.first before.1 &&
      RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger query before.1) = true) :
    maskOut badR <$> Prod.map id (piR direction depth) <$>
        (H (n := n) configuration target bounds index direction depth ready prepared world false query).run before =ᵈ
      maskOut badR <$> Prod.map id (piR direction depth) <$>
        (H (n := n) configuration target bounds index direction depth ready prepared world true query).run before :=
  step_test (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds hcell query before fire

omit standard in
/-- Same-bit congruence applies to the actual initialized source family and its exact joint reachable closure. -/
theorem source_congr (hcell : (direction, depth) ≠ (.serverToBeacon, 0)) (bit : Bool)
    (query : (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK).Domain)
    (left right : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (leftHeld : SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world left)
    (rightHeld : SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world right)
    (same : piR direction depth left = piR direction depth right) (safe : ¬badR (piR direction depth left)) :
    maskOut badR <$> Prod.map id (piR direction depth) <$>
        (H (n := n) configuration target bounds index direction depth ready prepared world bit query).run left =ᵈ
      maskOut badR <$> Prod.map id (piR direction depth) <$>
        (H (n := n) configuration target bounds index direction depth ready prepared world bit query).run right :=
  congr (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds previous ready hcell bit query left right leftHeld rightHeld same safe

omit standard in
/-- Every adaptive program has equal masked joint laws for the two original record bits, from any state in the actual initialized joint closure. -/
theorem record_masked {Z : Type} (hcell : (direction, depth) ≠ (.serverToBeacon, 0))
    (program : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) Z)
    (before : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady.FlatState n source P KemSK)
    (held : SourceReachR (n := n) configuration target previous bounds index direction depth ready prepared world before) :
    maskOut badR <$> Prod.map id (piR direction depth) <$>
        (simulateQ (H (n := n) configuration target bounds index direction depth ready prepared world false) program).run before =ᵈ
      maskOut badR <$> Prod.map id (piR direction depth) <$>
        (simulateQ (H (n := n) configuration target bounds index direction depth ready prepared world true) program).run before :=
  record_masked_ready (runtimeR (n := n) configuration target ready prepared) index.val target world
    (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom direction depth) direction depth
    ready.initial.public.serverKeyId bounds previous ready hcell program before held

omit standard in
/-- The original initialized state itself needs no reachability or safety certificate from the caller. -/
theorem record_masked_initial {Z : Type} (hcell : (direction, depth) ≠ (.serverToBeacon, 0))
    (program : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.AdversarySpec source KemSK) Z) :
    maskOut badR <$> Prod.map id (piR direction depth) <$>
        (simulateQ (H (n := n) configuration target bounds index direction depth ready prepared world false) program).run (s0R previous ready) =ᵈ
      maskOut badR <$> Prod.map id (piR direction depth) <$>
        (simulateQ (H (n := n) configuration target bounds index direction depth ready prepared world true) program).run (s0R previous ready) :=
  record_masked configuration target previous bounds index direction depth ready prepared world hcell program (s0R previous ready) ReachR.init

end SourceLaws

/-- The accepted all-outcome test-slot result is reused unchanged, including every zero-seal refusal. -/
abbrev test_slot := @RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot

/-- Every bad supported actual ideal-run output rejects the complete original byte-exclusion event, for both winning flags. -/
theorem decision_bad (hcell : (direction, depth) ≠ (.serverToBeacon, 0))
    (filter : RegistrationNativeLorEvents.Filter A) (guess : A → Bool) (bit winning : Bool)
    (result : RegistrationNativePlatformPublicAdapterLiveFsIdealFlatStartup.RecordResult source KemSK A × Bool)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterLiveFsIdealFlat.idealRun (n := n)
      configuration target identityIndex identifier rng previous bounds adversary index direction depth bit))
    (bad : badOut result) :
    RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecision setup.source budget filter guess target index direction depth winning result.1 = false := by
  apply Bool.of_not_eq_true
  intro accepted
  have escaped := decision_bad_escape setup.source budget filter guess target index direction depth winning result bad accepted
  have eligible := decision_eligible setup.source budget filter guess target index direction depth winning result.1 accepted
  have clear := RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot (n := n)
    configuration target identityIndex identifier rng previous bounds adversary index direction depth hcell filter guess bit winning result reached eligible
  rw [escaped] at clear
  cases clear

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_test
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_test includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_test_compare]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_bits
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_bits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_quiet,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_test]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.read_masked_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_masked_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fresh_masked_congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.first_test_compare,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_after_reachable_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_ready
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_ready includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_projection_on,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reach_closed,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.absorb,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.congr,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_bits]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.runtimeR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.runtimeR
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.runtimeR includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.H
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.H includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.recordFamily,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.runtimeR]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.s0R' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.s0R

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.SourceReachR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.SourceReachR

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_closed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_positive
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_positive includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_initial_positive]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_ready

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_slot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_absorb
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_absorb includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.absorb]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_quiet
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_quiet includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_quiet]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_single
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_single includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.reachable_single]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_step
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_step includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.step_test]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_congr
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.source_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_ready]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_initial
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked_initial includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_masked]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_slot
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.test_slot includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_bad_escape,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.decision_eligible,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlot.test_slot]
