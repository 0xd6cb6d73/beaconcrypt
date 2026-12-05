-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
/-! The literal tagged source and the actual initialized observer share one complete production computation. The cold invariant and both source marginals are supplied internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance (sourceRuntime provenanceLayer coldClientO coldClientO_inv initializedObserver sourceRuntime_initialized source_provenance projectClientO initializedObserver_handle eraseClientO)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWitness (eventB okAt spanAt candsAt tposAt provenance_game)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (cells handleClient)
open RegistrationNativePlatformPublicAdapterLiveFsRootSplit (taggedImplB initialTagged)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {E I R Error : Type} {base : OracleSpec I}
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
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
include objects serverEd

/-- The same sampled root game has the literal complete tagged marginal and actual keyed Handle marginal. -/
theorem source_game {Value : Type} (bounds : PqxdhDeploymentInterface.FreshBounds)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (index : Fin (budget.accept + budget.finish))
    (filter : RegistrationNativeLorEvents.Filter Value) (guess : Value → Bool) (winning : Bool)
    (sample : ProbComp RootOutput)
    (adversary : RegistrationNativeExperiment.Public → OracleComp
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
        (source := source) (KemSK := KemSK) .P) Value) :
    let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
    (sample >>= fun root => eventB cfg budget filter guess target index winning <$>
      (simulateQ (taggedImplB setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
        budget.create target.2 target.1.val ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential target)
        setup.source.crypto ready.initial.public.serverKeyId bounds (some target.2.val) prepared index.val root)
        (adversary ready.initial.public)).run
          (initialTagged (RegistrationNativeKemServerState.project ready.initial.state, previous))) =
    (sample >>= fun root => CellService.eventK setup.source (CellService.ofRoot setup.source root)
      (okAt setup.source.crypto budget filter guess target index winning)
      (spanAt setup.source.crypto budget target index) (candsAt budget target index)
      (tposAt setup.source.crypto budget target index) <$>
      simulateQ (cells cfg root) (handleClient cfg index.val target bounds previous ready adversary)) := by
  let cfg := sourceRuntime (n := n) configuration ready.initial.created ready.initial.credential target prepared
  have game := provenance_game cfg budget filter guess target index winning ready.initial.public.serverKeyId
    bounds (some target.2.val) sample (adversary ready.initial.public)
    (coldClientO (RegistrationNativeKemServerState.project ready.initial.state, previous))
    (coldClientO_inv setup.hmac index.val _)
  have observer :
      (simulateQ (provenanceLayer cfg index.val target
        ready.initial.public.serverKeyId bounds (some target.2.val)).implH (adversary ready.initial.public)).run
        (coldClientO
          (RegistrationNativeKemServerState.project ready.initial.state, previous)) =
      initializedObserver cfg index.val target
        bounds previous ready adversary := by
    rw [initializedObserver,
      sourceRuntime_initialized]
    rfl
  have literal (root : RootOutput) :=
    ((provenanceLayer cfg index.val target
      ready.initial.public.serverKeyId bounds (some target.2.val)).run root (adversary ready.initial.public)
        (coldClientO
          (RegistrationNativeKemServerState.project ready.initial.state, previous))
        (coldClientO_inv setup.hmac index.val _)).symm.trans
      ((congrArg (fun work => Prod.map id
        (projectClientO cfg root) <$>
        simulateQ (cells cfg root) work) observer).trans
        (source_provenance configuration target prepared
          objects ensureInit serverEd bounds previous identityIndex identifier rng packet ready returned index root adversary).2.1)
  dsimp only [provenanceLayer] at literal
  simp only [literal, observer] at game
  refine game.trans (bind_congr (fun root => ?_))
  rw [← initializedObserver_handle
    (sourceRuntime (n := n) configuration
      ready.initial.created ready.initial.credential target prepared) index.val target bounds previous ready adversary,
    simulateQ_map, Functor.map_map]
  rfl
#guard_full_output_values source_game includes [provenance_game, source_provenance, coldClientO_inv,
  RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.Layer.run, initializedObserver_handle]
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.source_game' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin.source_game

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellJoin
