-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBoundsWord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleEventCands

/-! Public CTX bills of the initial route. The literal initial CTX challenger at the first Server-to-Beacon cell, with its startup, own Ready, one preparation and eager world, makes at most `initialQHashRun` selected public hashes, `initialQSeal` selected seals and `initialQRaw` raw receives, and enters at most `initialQSeal` plaintexts of at most the public payload cap each. These are the generic startup bills of the live CTX route at the Word-class caps of the initial client, which follow from the original public caps and read cap. Every final candidate list on the raw challenger support and on the checked joint has at most six candidates per permitted read, so candidate probing adds at most `qCand` hashes and nothing else. The validation resources follow with the uniform-coin allowance as an explicit local input. No assumption beyond `LiveFsInitialEvents.LiveRespects` is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxBounds (QueryClass coreCost run_bounds_of cands_joint_of)
open RegistrationNativePlatformPublicAdapterLiveFsCtxRoute (ctxRunOf candsOf slotReadyRun)
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG initialClientGI initial_history_bound)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterLiveFsAliasPrivacy (probing_hash_bound probing_seal_bound probing_raw_bound
  probing_plaintext_bound)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds

/-- Probe-free selected-hash bill of the initial challenger: the startup bill at the initial Word-class caps. Reads cost no hash. -/
def initialQHashRun (budget : PqxdhDeploymentInterface.Budget) (_qRead : Nat) : Nat :=
  budget.bundle + budget.accept + 3 * budget.build + 4 * budget.finish + budget.hash +
    budget.serverSend + budget.serverRaw + budget.beaconSend + budget.beaconRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQHashRun' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQHashRun

/-- Probing adds the candidate allowance of six candidates per permitted read. -/
noncomputable def initialQHash (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Nat :=
  initialQHashRun budget qRead + RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQHash' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQHash

/-- Selected seals: the challenge Build and the two record-send classes. -/
def initialQSeal (budget : PqxdhDeploymentInterface.Budget) (_qRead : Nat) : Nat :=
  budget.build + budget.serverSend + budget.beaconSend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQSeal' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQSeal

/-- Raw receives: Finish and the two raw-receive classes. -/
def initialQRaw (budget : PqxdhDeploymentInterface.Budget) (_qRead : Nat) : Nat :=
  budget.finish + budget.serverRaw + budget.beaconRaw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQRaw' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initialQRaw

private theorem core_cost_at (kind : QueryClass) (index : Fin 12) :
    coreCost kind index = ![0, 0,
      (match kind with | .hash => 1 | _ => 0), (match kind with | .hash => 1 | _ => 0),
      (match kind with | .hash => 3 | .seal => 1 | .raw => 0),
      (match kind with | .hash => 4 | .seal => 0 | .raw => 1), 0,
      (match kind with | .hash => 1 | _ => 0), (match kind with | .raw => 0 | _ => 1),
      RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost kind,
      (match kind with | .raw => 0 | _ => 1),
      RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost kind] index := by
  fin_cases index <;> rfl

private theorem initial_cap_at (budget : PqxdhDeploymentInterface.Budget) (index : Fin 12) :
    initialCap budget index = ![budget.coin, budget.create, budget.bundle, budget.accept, budget.build, budget.finish,
      budget.hmac, budget.hash, budget.serverSend, budget.serverRaw, budget.beaconSend, budget.beaconRaw] index := by
  fin_cases index <;> rfl

/-- The weighted hash bill of the generic startup theorem at the initial caps is exactly `initialQHashRun`. -/
theorem initial_hash_sum (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) :
    (∑ index, coreCost .hash index * initialCap budget index) + qRead * 0 = initialQHashRun budget qRead := by
  simp [Fin.sum_univ_succ, core_cost_at, initial_cap_at, initialQHashRun,
    RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost]
  omega

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_hash_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_hash_sum

/-- The weighted seal bill at the initial caps is exactly `initialQSeal`. -/
theorem initial_seal_sum (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) :
    (∑ index, coreCost .seal index * initialCap budget index) + qRead * 0 = initialQSeal budget qRead := by
  simp [Fin.sum_univ_succ, core_cost_at, initial_cap_at, initialQSeal,
    RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost]
  omega

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_seal_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_seal_sum

/-- The weighted raw bill at the initial caps is exactly `initialQRaw`. -/
theorem initial_raw_sum (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) :
    (∑ index, coreCost .raw index * initialCap budget index) + qRead * 0 = initialQRaw budget qRead := by
  simp [Fin.sum_univ_succ, core_cost_at, initial_cap_at, initialQRaw,
    RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost]
  omega

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_raw_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_raw_sum

/-- The initial probe-free hash bill is below the record bill of the live route. -/
theorem initial_hash_le (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) :
    initialQHashRun budget qRead ≤ RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHashRun budget qRead := by
  simp only [initialQHashRun, RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.qHashRun,
    PqxdhDeploymentInterface.Budget.sends, PqxdhDeploymentInterface.Budget.receives]
  omega

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_hash_le' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_hash_le

private theorem simulate_supported {ι κ X : Type} {S : OracleSpec ι} {T : OracleSpec κ}
    (impl : QueryImpl S (OracleComp T)) (work : OracleComp S X) (result : X)
    (supported : result ∈ support (simulateQ impl work)) : result ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa using supported
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query] at supported
    obtain ⟨answer, _head, rest⟩ := mem_support_bind_peel _ _ supported
    simp only [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer rest⟩

section Ready
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Value : Type}
variable {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}

private theorem initial_ready_history
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (target : Session budget) (bit : Bool)
    (previous : P) (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
    (qRead : Nat) (respects : ∀ publication, LiveRespects budget qRead (adversary publication))
    (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (depth : Nat)
    (result : Value × StateGI CellService.Handle source KemSK)
    (supported : result ∈ support (ClientRun.ctxRun cfg rootIndex target world stop direction depth
      (initialG last (some target.2.val) bit) (adversary ready.initial.public) initialClientGI previous ready)) :
    result.2.core.history.observations.length ≤ qRead := by
  rw [ClientRun.ctxRun, support_map] at supported
  obtain ⟨full, reached, rfl⟩ := supported
  have compiled : full.1 ∈ support (simulateQ (evaluateCells cfg.setup.source world stop direction depth)
      (InitializedWord.clientWork cfg rootIndex target (initialG last (some target.2.val) bit)
        (adversary ready.initial.public) initialClientGI previous ready)) := by
    apply OracleComp.support_simulateQ_run'_subset Known.compiler _ 0
    rw [StateT.run'_eq, support_map]
    exact ⟨full, reached, rfl⟩
  have raw := simulate_supported (evaluateCells cfg.setup.source world stop direction depth) _ full.1 compiled
  simpa only [initialClientGI, List.length_nil, Nat.zero_add] using
    initial_history_bound
      (wordQueries (RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initializedRuntime cfg ready.initial) rootIndex target)
      last (some target.2.val) bit (adversary ready.initial.public) qRead (respects ready.initial.public).2
      (initialClientGI, cold (RegistrationNativeKemServerState.project ready.initial.state, previous)) full.1 raw

end Ready

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}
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
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)
variable (fresh : PqxdhDeploymentInterface.FreshBounds)

/-- The probe-free initial challenger has the four generic startup bills at the initial Word-class caps: selected hashes, selected seals, raw receives and cumulative entered plaintext of at most `initialQSeal` payloads. -/
theorem initial_run_bounds (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    let result := initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index
    result.IsQueryBoundP HashRoute (initialQHashRun budget qRead) ∧
      result.IsQueryBoundP (TargetClass SourceSeal) (initialQSeal budget qRead) ∧
      result.IsQueryBoundP (TargetClass IsRawQuery) (initialQRaw budget qRead) ∧
      PlaintextBound result (initialQSeal budget qRead * RegistrationNativePlaintextPredicates.payloadCap fresh) := by
  have words := initial_word_class_bounds budget target bit adversary qRead bounded
  have raw := run_bounds_of (n := n) configuration target index.val identityIndex identifier rng previous
    (initialUpper target bit) adversary (fun _ => initialClientGI) .serverToBeacon 0 fresh (initialCap budget) qRead
    words.1 words.2
  dsimp only at raw
  rw [initial_hash_sum, initial_seal_sum, initial_raw_sum] at raw
  exact raw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_run_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_run_bounds

/-- On the raw initial challenger support every final candidate list has at most six candidates per permitted read. A failed startup has no candidate. -/
theorem initial_cands_raw (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ∀ result ∈ support (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit index),
      (initialCtxCands target index result).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead := by
  intro result supported
  unfold initialCtxRun ctxRunOf at supported
  obtain ⟨actual, _packet, continued⟩ := mem_support_bind_peel _ _ supported
  cases available : actual.val.1.ready with
  | none =>
    simp only [available, mem_support_pure_iff] at continued
    subst result
    exact Nat.zero_le _
  | some ready =>
    rw [available] at continued
    obtain ⟨prepared, _preparation, continued⟩ := mem_support_bind_peel _ _ continued
    obtain ⟨world, _world, continued⟩ := mem_support_bind_peel _ _ continued
    rw [slotReadyRun, support_map] at continued
    obtain ⟨point, reached, rfl⟩ := continued
    have observations := initial_ready_history
      (RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime (n := n)
        configuration ready.initial.created ready.initial.credential target prepared)
      index.val target bit previous ready adversary qRead bounded world
      (RegistrationNativePlatformPublicAdapterLiveFsHandleStop.stopFrom .serverToBeacon 0) .serverToBeacon 0 point reached
    have known := RegistrationNativePlatformPublicAdapterLiveFsHandleCands.known_length [] point.2.core.history
    simp only [initialCtxCands, candsOf, initialCandsU, List.length_map,
      RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand]
    have disclosed : (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] point.2.core.history).length ≤
        6 * point.2.core.history.observations.length := by
      simpa only [List.length_nil, Nat.zero_add] using known
    exact disclosed.trans (Nat.mul_le_mul_left 6 observations)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_raw

/-- On the checked key-retaining joint every final candidate list has at most six candidates per permitted read; withheld reads add no candidate. This is the generic joint transport of the raw count. -/
theorem initial_cands_slot (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ∀ z ∈ support (initialCtxJoint (n := n) configuration adversary identityIndex identifier rng previous target bit index),
      (initialCtxCands target index z.2).length ≤ RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead :=
  cands_joint_of (n := n) configuration target index.val identityIndex identifier rng previous
    (initialUpper target bit) adversary (fun _ => initialClientGI) .serverToBeacon 0 (fun _ => initialCandsU)
    (RegistrationNativePlatformPublicAdapterLiveFsHandleCands.qCand budget qRead)
    (initial_cands_raw (n := n) configuration adversary identityIndex identifier rng previous target bit index qRead bounded)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_slot

/-- The joint candidate count is also below the probing hash bill, the count premise of the alias-closed privacy theorem at `qProbe := initialQHash`. -/
theorem initial_cands_probe (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ∀ z ∈ support (initialCtxJoint (n := n) configuration adversary identityIndex identifier rng previous target bit index),
      (initialCtxCands target index z.2).length ≤ initialQHash budget qRead := fun z supported =>
  (initial_cands_slot (n := n) configuration adversary identityIndex identifier rng previous target bit index qRead bounded
    z supported).trans (Nat.le_add_left _ _)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_probe

/-- The probing initial client: candidate probes add at most `qCand` selected hashes and preserve the seal, raw and plaintext bills. -/
theorem initial_bounds (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    let client := initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning
    client.IsQueryBoundP HashRoute (initialQHash budget qRead) ∧
      client.IsQueryBoundP (TargetClass SourceSeal) (initialQSeal budget qRead) ∧
      client.IsQueryBoundP (TargetClass IsRawQuery) (initialQRaw budget qRead) ∧
      PlaintextBound client (initialQSeal budget qRead * RegistrationNativePlaintextPredicates.payloadCap fresh) := by
  dsimp only
  have raw := initial_run_bounds (n := n) configuration adversary identityIndex identifier rng previous target bit index fresh
    qRead bounded
  dsimp only at raw
  unfold initialCtxClient
  exact ⟨probing_hash_bound _ _ _ _ _ raw.1
      (initial_cands_raw (n := n) configuration adversary identityIndex identifier rng previous target bit index qRead bounded),
    probing_seal_bound _ _ _ _ raw.2.1, probing_raw_bound _ _ _ _ raw.2.2.1, probing_plaintext_bound _ _ _ _ raw.2.2.2⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_bounds

/-- The validation resources of the probing initial client at the fixed CTX decoder, with its four bills. The uniform-coin allowance is an explicit local input, as in the record route. -/
theorem initial_validation_resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) (qCoins : Nat)
    (coins : (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index
      winning).IsQueryBoundP UniformRoute qCoins) :
    AdaptiveCtxFullOutputResourceBounds.ValidationResources ctxDecode setup.source.crypto
      (AdaptiveCtxDynamicKnownKeys.decisionClient setup.source.crypto
        (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit index winning))
      qCoins (initialQHash budget qRead) (initialQSeal budget qRead) (initialQRaw budget qRead)
      (initialQSeal budget qRead * RegistrationNativePlaintextPredicates.payloadCap fresh) := by
  have resources := initial_bounds (n := n) configuration adversary guess identityIndex identifier rng previous target bit index
    winning fresh qRead bounded
  have classes := decision_budgets setup.source.crypto _ qCoins (initialQHash budget qRead) (initialQSeal budget qRead)
    (initialQRaw budget qRead) coins resources.1 resources.2.1 resources.2.2.1
  exact AdaptiveCtxFullOutputResourceBounds.validation_resources ctxDecode setup.source.crypto _
    qCoins (initialQHash budget qRead) (initialQSeal budget qRead) (initialQRaw budget qRead)
    (initialQSeal budget qRead * RegistrationNativePlaintextPredicates.payloadCap fresh)
    classes.1 classes.2.1 classes.2.2.1 classes.2.2.2
    (decision_plaintext_bound setup.source.crypto _ _ resources.2.2.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_validation_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_validation_resources

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds
