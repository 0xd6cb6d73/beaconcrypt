-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHop
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHopStart
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsStartHopSampler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialRootBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleBills

/-! The public resource certificate of the initial-payload forward-secrecy route. For every target session and winning flag, `InitialResources` collects five clause groups, all derived from the original public per-class caps and the live-read cap of every publication. Root: the actual initial template makes at most Accept+Finish root-family queries. KEM: the compiled initial program creates at most the public creation budget, reveals at most the read cap and never reveals the selected key. Hop: at the source runtime of every supplied Ready and Prepared value the actual initial client stays within the explicit public work cap `initialQWork` of part 1; both constructed INIT reductions make at most two HMAC challenge queries and at most `32 + initialQWork` uniform queries and the INIT tester at most `qCand` real evaluations; every INIT challenger world, both first-cell reductions and their challenger worlds keep the record start-hop bills with the client work normalized to `initialQWork`; and every interpreted client result has at most `qCand` candidates. No intrinsic least bill appears in any statement. CTX: the initial CTX challenger keeps its hash, seal, raw-receive and plaintext bills and its raw candidate count. Startup: the physical startup, the one preparation and every sampled cell world keep their explicit coin bills, independently of the target and of every Ready value. The premises of `initial_resources` are the live-read restriction and exactly the resource-only cost premises of the record certificate (allocation, signing, generation, KEM key generation and encapsulation, functional decapsulation and the four reservation bounds); they enter resource statements only, never a loss. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects)
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopAt)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (initialClient okI spanI candsI tposI initial_cands_bound)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHop (initialWork initialCoreWork initial_core_bounded initial_start_bounded)
open RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork (initialQWork initial_total initial_world_bound
  initial_core_work_bound)
open RegistrationNativePlatformPublicAdapterLiveFsStartHop (Context observed observedWorld restOk hiddenCands sampleContext parentAddress
  sample_context_queries observed_bounded sampleWorld)
open RegistrationNativePlatformPublicAdapterLiveFsHandleCands (qCand)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (initialCtxClient initialCtxRun initialCtxCands)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds (initialQHash initialQSeal initialQRaw)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCompile (liveTemplate liveProgram)
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds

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
variable {budget : PqxdhDeploymentInterface.Budget}
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (previous : P)

local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire

/-- Root clause (F-WP42a `template_roots`): for every bit, created server, credential and publication, the actual initial template pays for root-family queries only from Accept+Finish. -/
def RootResources (target : Session budget) (winning : Bool) : Prop :=
  ∀ (bit : Bool) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (publication : RegistrationNativeExperiment.Public),
    (liveTemplate (n := n) setup.source budget target winning (guess publication) bit created credential
      (adversary publication)).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsIndexedFamilyBounds.Active (n := n) (source := source) (KemSK := KemSK))
      (budget.accept + budget.finish)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.RootResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.RootResources

/-- KEM clause (F-WP42a `program_bills`): the compiled initial program creates at most `budget.create` keys, reveals at most `qRead` keys and reveals the selected key zero times. -/
def KemResources (qRead : Nat) (target : Session budget) (winning : Bool) : Prop :=
  ∀ (bit : Bool) (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (publication : RegistrationNativeExperiment.Public),
    (liveProgram (n := n) (E := E) setup checks budget target winning (guess publication) bit created credential
      (adversary publication)).IsQueryBoundP
      (RegistrationNativeKemReservation.IsCreate
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E))
        (KemSK := KemSK)) budget.create ∧
    (liveProgram (n := n) (E := E) setup checks budget target winning (guess publication) bit created credential
      (adversary publication)).IsQueryBoundP
      (RegistrationNativeKemPoolSource.IsReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E))
        (KemSK := KemSK)) qRead ∧
    (liveProgram (n := n) (E := E) setup checks budget target winning (guess publication) bit created credential
      (adversary publication)).IsQueryBoundP
      (RegistrationNativePlatformPublicAdapterLiveFsKemRevealStop.IsSelectedReveal
        (ambient := RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.RoutedAmbient (n := n) (source := source) (E := E))
        (KemSK := KemSK) target.2.val) 0

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.KemResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.KemResources

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
/-- The root clause from the live-read restriction of every publication. -/
theorem root_resources (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    RootResources (n := n) (setup := setup) adversary guess target winning := by
  intro bit created credential publication
  exact RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.template_roots (n := n) setup.source budget target winning
    (guess publication) bit created credential (adversary publication) qRead (bounded publication)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.root_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.root_resources

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] originalGenerators originalCrypto in
/-- The KEM clause from the live-read restriction of every publication. -/
theorem kem_resources (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    KemResources (n := n) (E := E) (setup := setup) (checks := checks) adversary guess qRead target winning := by
  intro bit created credential publication
  exact RegistrationNativePlatformPublicAdapterLiveFsInitialRoot.program_bills (n := n) (E := E) setup checks budget target
    winning (guess publication) bit created credential (adversary publication) qRead (bounded publication)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.kem_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.kem_resources

/-- Hop clauses at every bit, root index, Ready and Prepared value: the client work cap, the INIT reduction and challenger bills (`LiveFsInitialCore.reduction_queries`, `challenger_queries`), the start-hop reduction and challenger bills for every direction and opposite prefix (the `LiveFsStartHopBills` pattern), and the interpreted candidate cap of `initial_cands_bound`. -/
def HopResources (qRead qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
    (target : Session budget) (winning : Bool) : Prop :=
  ∀ (bit : Bool) (index : Fin (budget.accept + budget.finish))
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK),
    let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
    (initialClient cfg index.val target bit previous ready adversary).IsTotalQueryBound
      (initialQWork budget qRead qSign qKeygen qEncap caps) ∧
    ((∀ forTester, let observe := (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reductionObserver cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed cfg.setup.source CellService.coins
          (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index))
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.decision cfg.setup.source
          (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
          (fun direction point => spanI direction point.1) (fun point => candsI point.1))
        (fun point => candsI point.1) forTester)
      (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
        IsHmacChallengeQuery 2 ∧
      (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32 observe).IsQueryBoundP
        PqxdhFullSecretInputKdf.IsHmacUniformQuery (32 + initialQWork budget qRead qSign qKeygen qEncap caps)) ∧
     (∀ context output result, result ∈ support
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.continuation
          (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed cfg.setup.source CellService.coins
            (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index)) context output) →
        (RawCtxFullPreimageTester.evaluate output (candsI result.1)).IsTotalQueryBound (qCand budget qRead))) ∧
    (∀ forTester, let observe := (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.reductionObserver cfg.setup.source
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.observed cfg.setup.source CellService.coins
          (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index))
        (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.decision cfg.setup.source
          (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
          (fun direction point => spanI direction point.1) (fun point => candsI point.1))
        (fun point => candsI point.1) forTester)
      (extractRealGame cfg.setup.hmac PqxdhServerAuthKeySchedule.uniform32
        (fullExtractReduction cfg.setup.hmac .initial observe)).IsTotalQueryBound
          (32 + initialQWork budget qRead qSign qKeygen qEncap caps) ∧
      (extractUniformGame PqxdhServerAuthKeySchedule.uniform32
        (fullExtractReduction cfg.setup.hmac .initial observe)).IsTotalQueryBound
          (32 + (64 + initialQWork budget qRead qSign qKeygen qEncap caps)) ∧
      (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32
        observe)).IsTotalQueryBound (64 + (32 + initialQWork budget qRead qSign qKeygen qEncap caps)) ∧
      (hmacPrfRandomGame (fullExpandReduction .initial PqxdhServerAuthKeySchedule.uniform32
        observe)).IsTotalQueryBound (32 + (64 + (64 + initialQWork budget qRead qSign qKeygen qEncap caps))) ∧
      (independentFullGame PqxdhServerAuthKeySchedule.uniform32 observe).IsTotalQueryBound
        (32 + (76 + initialQWork budget qRead qSign qKeygen qEncap caps))) ∧
    (∀ (direction : Direction) (opposite : Nat),
      (∀ forTester, let observe := (RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reductionObserver cfg.setup.source
          (observed cfg.setup.source direction CellService.coins
            (initialWork cfg target bit index previous ready adversary) (stopAt target index))
          (restOk cfg.setup.source direction
            (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
            (fun direction point => spanI direction point.1) (fun point => candsI point.1))
          (hiddenCands direction (fun direction point => spanI direction point.1) (fun point => candsI point.1)) forTester)
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext opposite) parentAddress)
          observe).IsQueryBoundP IsHmacChallengeQuery 2 ∧
        (fullExpandReduction .ratchet (RawCtxSelectedParentSecrecy.joint (sampleContext opposite) parentAddress)
          observe).IsQueryBoundP PqxdhFullSecretInputKdf.IsHmacUniformQuery
            (((64 + 76 * opposite) + 76) + initialQWork budget qRead qSign qKeygen qEncap caps)) ∧
      (∀ context child point, point ∈ support (observed cfg.setup.source direction CellService.coins
          (initialWork cfg target bit index previous ready adversary) (stopAt target index) context child) →
        (RawCtxFullPreimageTester.evaluate child
          (hiddenCands direction (fun direction point => spanI direction point.1) (fun point => candsI point.1)
            point)).IsTotalQueryBound (qCand budget qRead))) ∧
    (∀ (direction : Direction) (opposite : Nat) (forTester : Bool),
      let observe := (RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reductionObserver cfg.setup.source
        (observed cfg.setup.source direction CellService.coins
          (initialWork cfg target bit index previous ready adversary) (stopAt target index))
        (restOk cfg.setup.source direction
          (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
          (fun direction point => spanI direction point.1) (fun point => candsI point.1))
        (hiddenCands direction (fun direction point => spanI direction point.1) (fun point => candsI point.1)) forTester)
      let joint := RawCtxSelectedParentSecrecy.joint (sampleContext opposite) parentAddress
      (extractRealGame cfg.setup.hmac joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
        (((64 + 76 * opposite) + 76) + initialQWork budget qRead qSign qKeygen qEncap caps) ∧
      (extractUniformGame joint (fullExtractReduction cfg.setup.hmac .ratchet observe)).IsTotalQueryBound
        (((64 + 76 * opposite) + 76) + (64 + initialQWork budget qRead qSign qKeygen qEncap caps)) ∧
      (hmacPrfRealGame cfg.setup.hmac (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (64 + (((64 + 76 * opposite) + 76) + initialQWork budget qRead qSign qKeygen qEncap caps)) ∧
      (hmacPrfRandomGame (fullExpandReduction .ratchet joint observe)).IsTotalQueryBound
        (((64 + 76 * opposite) + 76) + (64 + (64 + initialQWork budget qRead qSign qKeygen qEncap caps))) ∧
      (RawCtxSelectedParentSecrecy.random (sampleContext opposite) parentAddress observe).IsTotalQueryBound
        (((64 + 76 * opposite) + 76) + (76 + initialQWork budget qRead qSign qKeygen qEncap caps))) ∧
    (∀ (world : CellService.World) (stop : Direction → Nat) point,
      point ∈ support (simulateQ (CellService.impl cfg.setup.source world stop + CellService.coins)
        (initialClient cfg index.val target bit previous ready adversary)) →
      (candsI point).length ≤ qCand budget qRead)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.HopResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.HopResources

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- CTX clause (F-WP43b `initial_bounds`, `initial_cands_raw`): at every bit and root index the probing initial CTX challenger makes at most `initialQHash` selected hashes, `initialQSeal` selected seals and `initialQRaw` raw receives, enters at most `initialQSeal` payloads of the public payload cap each, and every raw challenger result has at most `qCand` candidates. -/
def CtxResources (qRead : Nat) (target : Session budget) (winning : Bool) : Prop :=
  ∀ (bit : Bool) (index : Fin (budget.accept + budget.finish)),
    let client := (initialCtxClient (n := n) configuration adversary guess identityIndex identifier rng previous target bit
      index winning)
    client.IsQueryBoundP HashRoute (initialQHash budget qRead) ∧
      client.IsQueryBoundP (TargetClass SourceSeal) (initialQSeal budget qRead) ∧
      client.IsQueryBoundP (TargetClass IsRawQuery) (initialQRaw budget qRead) ∧
      (∀ fresh : PqxdhDeploymentInterface.FreshBounds,
        PlaintextBound client (initialQSeal budget qRead * RegistrationNativePlaintextPredicates.payloadCap fresh)) ∧
      ∀ result ∈ support (initialCtxRun (n := n) configuration adversary identityIndex identifier rng previous target bit
        index), (initialCtxCands target index result).length ≤ qCand budget qRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.CtxResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.CtxResources

/-- The CTX clause from the live-read restriction of every publication. -/
theorem ctx_resources (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    CtxResources (n := n) configuration adversary guess previous identityIndex identifier rng qRead target winning := by
  intro bit index
  have work := fun fresh => RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_bounds (n := n)
    configuration adversary guess identityIndex identifier rng previous target bit index winning fresh qRead bounded
  exact ⟨(work ⟨0, 0⟩).1, (work ⟨0, 0⟩).2.1, (work ⟨0, 0⟩).2.2.1, fun fresh => (work fresh).2.2.2,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds.initial_cands_raw (n := n)
      configuration adversary identityIndex identifier rng previous target bit index qRead bounded⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.ctx_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.ctx_resources

/-- Startup clause (analogue of the record clause of decision 1375): the physical startup, the one preparation and every sampled cell world keep their explicit coin bills, independently of the target slot and of every Ready value. -/
def StartupResources (budget : PqxdhDeploymentInterface.Budget) (qGenerate qKeygen qEncap : Nat) : Prop :=
  (∀ (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R),
    IsTotalQueryBound (RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n) setup
      configuration.generator configuration.view previous identityIndex identifier rng : ProbComp _)
      (32 + qGenerate)) ∧
  (∀ target : Session budget,
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup budget.create target.2).IsTotalQueryBound
      (qKeygen + qKeygen * budget.create + qEncap)) ∧
  (∀ (direction : Direction) (selected other : Nat),
    (sampleWorld direction selected other).IsTotalQueryBound (96 + 76 * other + 76 * selected))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.StartupResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.StartupResources

/-- The five clause groups of the initial-payload resource certificate, with the startup clause outside every slot and Ready quantifier. -/
def InitialResources (target : Session budget) (winning : Bool) (qRead qGenerate qSign qKeygen qEncap : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Prop :=
  RootResources (n := n) (setup := setup) adversary guess target winning ∧
  KemResources (n := n) (E := E) (setup := setup) (checks := checks) adversary guess qRead target winning ∧
  HopResources (n := n) configuration adversary guess previous qRead qSign qKeygen qEncap caps target winning ∧
  CtxResources (n := n) configuration adversary guess previous identityIndex identifier rng qRead target winning ∧
  StartupResources (n := n) configuration budget qGenerate qKeygen qEncap

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.InitialResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.InitialResources

variable (qGenerate : Nat)
variable (generation : source.generate.IsTotalQueryBound qGenerate)
variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qSign qKeygen qEncap : Nat)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)


include allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound in
omit [AdapterServerConstructorPrimitive.Standard] in
private theorem start_observed_bound (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (index : Fin (budget.accept + budget.finish)) (target : Session budget) (bit : Bool)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (direction : Direction) (context : Context × RawCtxSelectedParentEntry.Entry) (child : FullOutput) :
    (observed (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared).setup.source
      direction CellService.coins
      (initialWork (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
        target bit index previous ready adversary) (stopAt target index) context child).IsTotalQueryBound
      (initialQWork budget qRead qSign qKeygen qEncap caps) := by
  apply (isQueryBound_map_iff _ _ _ _ _).mpr
  exact CellService.targetProbe_queries _ (observedWorld direction context.1 child) (stopAt target index) CellService.coins
    tposI (initialClient (sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared)
      index.val target bit previous ready adversary) _
    (initial_world_bound configuration caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound previous qRead adversary bounded index target bit ready prepared
      (observedWorld direction context.1 child) (stopAt target index))

include allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound in
omit [AdapterServerConstructorPrimitive.Standard] in
/-- Every hop resource clause holds for the actual initial client under the original live-read restriction and the resource-only cost premises. -/
theorem hop_resources (qRead : Nat)
    (bounded : ∀ publication, LiveRespects budget qRead (adversary publication))
    (target : Session budget) (winning : Bool) :
    HopResources (n := n) configuration adversary guess previous qRead qSign qKeygen qEncap caps target winning := by
  intro bit index ready prepared cfg
  have workBound := initial_core_work_bound configuration caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound
    previous qRead adversary bounded index target bit ready prepared
  have coreBounded := initial_core_bounded cfg target bit index previous ready adversary qRead bounded
  refine ⟨initial_total configuration caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound previous qRead adversary bounded index target bit
      ready prepared,
    RegistrationNativePlatformPublicAdapterLiveFsInitialCore.reduction_queries cfg.setup.source CellService.coins
      (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1)
      (initialQWork budget qRead qSign qKeygen qEncap caps) (qCand budget qRead) workBound coreBounded,
    fun forTester => RegistrationNativePlatformPublicAdapterLiveFsInitialCore.challenger_queries cfg.setup.hmac
      cfg.setup.source CellService.coins
      (initialCoreWork cfg target bit index previous ready adversary) (stopAt target index)
      (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
      (fun direction point => spanI direction point.1) (fun point => candsI point.1)
      (initialQWork budget qRead qSign qKeygen qEncap caps) workBound forTester,
    fun direction opposite => ?_, fun direction opposite forTester => ?_,
    fun world stop point supported => initial_cands_bound cfg index.val target bit previous ready adversary qRead
      (bounded ready.initial.public) world stop point supported⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.reduction_queries cfg.setup.source
      (sampleContext opposite) parentAddress
      (observed cfg.setup.source direction CellService.coins
        (initialWork cfg target bit index previous ready adversary) (stopAt target index))
      (restOk cfg.setup.source direction
        (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
        (fun direction point => spanI direction point.1) (fun point => candsI point.1))
      (hiddenCands direction (fun direction point => spanI direction point.1) (fun point => candsI point.1))
      (64 + 76 * opposite) (initialQWork budget qRead qSign qKeygen qEncap caps) (qCand budget qRead)
      (sample_context_queries opposite)
      (start_observed_bound configuration adversary previous caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound qRead bounded index target bit
        ready prepared direction)
      (observed_bounded cfg.setup.source direction CellService.coins
        (initialWork cfg target bit index previous ready adversary) (stopAt target index)
        (fun direction point => spanI direction point.1) (fun point => candsI point.1) (qCand budget qRead)
        (initial_start_bounded cfg target bit index previous ready adversary qRead bounded))
  · exact RegistrationNativePlatformPublicAdapterLiveFsLazyLineageCore.challenger_queries cfg.setup.source cfg.setup.hmac
      (sampleContext opposite) parentAddress
      (observed cfg.setup.source direction CellService.coins
        (initialWork cfg target bit index previous ready adversary) (stopAt target index))
      (restOk cfg.setup.source direction
        (CellService.okTarget (okI cfg.setup.source canonical budget target winning (guess ready.initial.public) bit) candsI)
        (fun direction point => spanI direction point.1) (fun point => candsI point.1))
      (hiddenCands direction (fun direction point => spanI direction point.1) (fun point => candsI point.1))
      (64 + 76 * opposite) (initialQWork budget qRead qSign qKeygen qEncap caps)
      (sample_context_queries opposite)
      (start_observed_bound configuration adversary previous caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound qRead bounded index target bit
        ready prepared direction) forTester

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.hop_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.hop_resources

include generation keygenBound encapBound in
/-- The startup clause from the generation, key-generation and encapsulation cost premises. -/
theorem startup_resources (budget : PqxdhDeploymentInterface.Budget) :
    StartupResources (n := n) configuration budget qGenerate qKeygen qEncap := by
  refine ⟨fun previous identityIndex identifier rng => ?_, fun target => ?_, fun direction selected other => ?_⟩
  · exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.startup_queries (n := n)
      configuration qGenerate generation previous identityIndex identifier rng
  · exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.prepare_queries setup budget target
      qKeygen qEncap keygenBound encapBound
  · exact RegistrationNativePlatformPublicAdapterLiveFsHandleBills.sample_world_queries direction selected other

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.startup_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.startup_resources

include generation allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound in
/-- The initial-payload resource certificate: under the live-read restriction of every publication and the resource-only cost premises, every target session and winning flag satisfy all five clause groups. -/
theorem initial_resources (qRead : Nat) (bounded : ∀ publication, LiveRespects budget qRead (adversary publication)) :
    ∀ (target : Session budget) (winning : Bool),
      InitialResources (n := n) configuration adversary guess previous identityIndex identifier rng target winning
        qRead qGenerate qSign qKeygen qEncap caps := by
  intro target winning
  exact ⟨root_resources (n := n) (setup := setup) adversary guess qRead bounded target winning,
    kem_resources (n := n) (E := E) (setup := setup) (checks := checks) adversary guess qRead bounded target winning,
    hop_resources configuration adversary guess previous caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound qRead bounded target winning,
    ctx_resources (n := n) configuration adversary guess previous identityIndex identifier rng qRead bounded target winning,
    startup_resources (n := n) configuration qGenerate generation qKeygen qEncap keygenBound encapBound budget⟩

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.initial_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources.initial_resources

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResources
