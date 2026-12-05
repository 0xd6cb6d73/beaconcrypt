-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGeneric
/-! Server case of the tested-root coverage law `TagCover`, part 3 (product world to the literal producer-monitor client): the obligation `ProductLib` of `LiveFsRootIndexServerAtomGeneric`.

`productRun` runs the tagged client stack (provenance tags on the client state, token table beside the Word state) on the producer monitor `LiveFsCellKernelTypedProducerSelected.service`; `libClient` runs the literal stopped client `LiveFsClientLoweringLedger.clientLedger` on the same producer monitor, from the same cold monitor state, as a nested simulation. `product_lib` proves that every supported product run has a supported literal run with the same adversary output, the same byte client state (`proj1` of the literal client state equals `projC Prod.fst` of the tagged one) and the same producer-monitor state (the token table is dropped).

Route: `literal_projectionG` of `LiveFsRootIndexServerAtomGenericCore`, instantiated at the producer monitor with its RootModel trace and the initial-state agreement `rfl`, equates the projected literal stack run with the projected product run (`lib_projection`); `LiveFsOpacityLayer.stack_run` rewrites the nested `libClient` as a reassociation of the literal stack run (`lib_stack`); `support_map` on both sides gives the witness. No premise beyond the section variables of the product world is used. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (projC proj1)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_run)

section ProductLib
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
variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- `literal_projectionG` at the producer monitor: the projected literal stack run is the projected product run. -/
private theorem lib_projection (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    Prod.map id (Prod.map proj1 id) <$> (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
        setup.source.crypto ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
        (some σ.2.val) ready.initial.public.serverKeyId bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
          configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val))
      (adversary ready.initial.public)).run (ClientState.initial,
        (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), [])) =
      Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$> productRun configuration bounds adversary budget previous ready σ prepared candidate roots :=
  literal_projectionG (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
          configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val)
    (fun x : LibState => x.1.1.1.2.2) ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val) (adversary ready.initial.public) ClientState.initial
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initialT rfl
    ((((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []), fun _ => none)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- `libClient` is the reassociated literal stack run over the producer monitor (`LiveFsOpacityLayer.stack_run`). -/
private theorem lib_stack (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    libClient configuration bounds adversary budget previous ready σ prepared candidate roots =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (stack (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
        setup.source.crypto ready.initial.created ready.initial.credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
        (some σ.2.val) ready.initial.public.serverKeyId bounds)
      (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
          configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val))
      (adversary ready.initial.public)).run (ClientState.initial,
        (((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), [])) :=
  stack_run _ _ _ _ _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Obligation `ProductLib`: every supported product run has a supported literal producer-monitor run with the same adversary output, the same byte client state and the same producer-monitor state. -/
theorem product_lib : ProductLib (n := n) configuration identityIndex identifier rng bounds adversary budget previous := by
  intro packet ready _ σ prepared candidate roots p hp
  have hmem : Prod.map id (Prod.map (projC Prod.fst) Prod.fst) p ∈
      support (Prod.map id (Prod.map (projC Prod.fst) Prod.fst) <$>
        productRun configuration bounds adversary budget previous ready σ prepared candidate roots) := by
    rw [support_map]
    exact ⟨p, hp, rfl⟩
  rw [← lib_projection configuration bounds adversary budget previous ready σ prepared candidate roots, support_map] at hmem
  obtain ⟨z, hz, hzp⟩ := hmem
  refine ⟨((z.1, z.2.1), z.2.2), ?_, ?_⟩
  · rw [lib_stack configuration bounds adversary budget previous ready σ prepared candidate roots, support_map]
    exact ⟨z, hz, rfl⟩
  · simp only [Prod.map, id, Prod.mk.injEq] at hzp
    exact ⟨hzp.1, hzp.2.1, hzp.2.2⟩

end ProductLib

#guard_full_output_values product_lib includes [literal_projectionG, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_lib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_lib
