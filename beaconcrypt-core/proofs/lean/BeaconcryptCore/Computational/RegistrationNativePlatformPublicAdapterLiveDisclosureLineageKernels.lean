-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBackend
import BeaconcryptCore.Computational.RawCtxSelectedQueryTrace
import BeaconcryptCore.Refinement.RatchetInitialization
import BeaconcryptCore.Computational.RawCtxPositionedOwner
/-! Exact source initial-domain and message-step post-registration kernels. The role counters record that the Server sent sequence one and the Beacon consumed sequence one. All skipped cells are initially empty; ordinary later execution retains them through the dynamic handle backend. These are functional source-kernel facts, not a root-distribution or confidentiality conclusion. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
open RawCtxSourceChainHandles RawCtxChainInterpretation RawCtxMaterialInterpretation

/-- Complete counter/cache constructors commute with arbitrary private chain handles; no inverse-key choice occurs. -/
theorem from_counters {Atom : Type}
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (roots : Atom → RatchetChain)
    (sent received : U64) (send receive : Chain Atom) :
    ConcreteRatchetKernel.from_counters sent received (chainOf source roots send) (chainOf source roots receive) =
      nativeKernel source roots <$> RefinedRatchet.from_counters (Chain Atom) sent received send receive := by
  simp only [ConcreteRatchetKernel.from_counters, RefinedRatchet.from_counters, map_bind, bind_assoc]
  congr 1

def server (root : RatchetChain) : RustM (HandleKernel RatchetChain) :=
  RefinedRatchet.from_counters (Chain RatchetChain) 1#u64 0#u64 (.next (.initialFirst (.root root))) (.initialSecond (.root root))

def beacon (root : RatchetChain) : RustM (HandleKernel RatchetChain) :=
  RefinedRatchet.from_counters (Chain RatchetChain) 0#u64 1#u64 (.initialSecond (.root root)) (.next (.initialFirst (.root root)))

/-- The actual server post-sequence-one chains use next(initialFirst(root)) for send and initialSecond(root) for receive. -/
theorem server_native (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RatchetChain) :
    ConcreteRatchetKernel.from_counters 1#u64 0#u64
      (chainOf source id (.next (.initialFirst (.root root)))) (chainOf source id (.initialSecond (.root root))) =
      nativeKernel source id <$> server root :=
  from_counters source id 1#u64 0#u64 _ _

/-- The opposite Beacon consumes the same Server sequence-one step in receive, keeping its send stream at initialSecond(root). -/
theorem beacon_native (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (root : RatchetChain) :
    ConcreteRatchetKernel.from_counters 0#u64 1#u64
      (chainOf source id (.initialSecond (.root root))) (chainOf source id (.next (.initialFirst (.root root)))) =
      nativeKernel source id <$> beacon root :=
  from_counters source id 0#u64 1#u64 _ _

/-- Private Server post-registration handles are total for every actual root value, including byte aliases. -/
theorem server_total (root : RatchetChain) : ∃ current, server root = .ok current := ⟨_, rfl⟩

/-- Private Beacon post-registration handles are total, independently of cryptographic acceptance or publication. -/
theorem beacon_total (root : RatchetChain) : ∃ current, beacon root = .ok current := ⟨_, rfl⟩

/-- Abstracting then restoring actual source chain bytes is exact, so origin values retain aliases across representations. -/
theorem concrete_rootVector (chain : RatchetChain) :
    RawCtxFreshChainCut.concreteChain (RawCtxSelectedQueryTrace.rootVector chain) = chain := by
  apply BeaconcryptCore.Refinement.RepresentationBridge.absChain_injective
  simp [BeaconcryptCore.Refinement.RepresentationBridge.absChain,
    RawCtxFreshChainCut.concreteChain, RawCtxSelectedQueryTrace.rootVector,
    PqxdhRefinement.absBytes, List.map_map, Function.comp_def]

/-- The canonical Server post-sequence-one root handles establish both original directional source positions, with an empty receive cache. -/
theorem server_positioned (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : RatchetChain) (current : ConcreteRatchetKernel)
    (actual : nativeKernel source id <$> server root = .ok current) :
    RawCtxPositionedOwner.Positioned source.crypto
      (chainOf source id (.initialFirst (.root root))) (chainOf source id (.initialSecond (.root root))) current := by
  rw [← server_native source root] at actual
  obtain ⟨kernel, constructed, refined, _⟩ := from_counters_reachable (RawCtxPositionedOwner.crypto source.crypto)
    (chainOf source id (.initialFirst (.root root))) (chainOf source id (.initialSecond (.root root))) 1#u64 0#u64
    (chainOf source id (.next (.initialFirst (.root root)))) (chainOf source id (.initialSecond (.root root)))
    (by rfl) (by rfl)
  have same : kernel = current := RustM.ok.inj (constructed.symm.trans actual)
  subst kernel
  exact ⟨_, _, refined, rfl⟩

/-- The canonical Beacon consumes the Server's first message and retains the opposite initial send origin and exact receive position one. -/
theorem beacon_positioned (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : RatchetChain) (current : ConcreteRatchetKernel)
    (actual : nativeKernel source id <$> beacon root = .ok current) :
    RawCtxPositionedOwner.Positioned source.crypto
      (chainOf source id (.initialSecond (.root root))) (chainOf source id (.initialFirst (.root root))) current := by
  rw [← beacon_native source root] at actual
  obtain ⟨kernel, constructed, refined, _⟩ := from_counters_reachable (RawCtxPositionedOwner.crypto source.crypto)
    (chainOf source id (.initialSecond (.root root))) (chainOf source id (.initialFirst (.root root))) 0#u64 1#u64
    (chainOf source id (.initialSecond (.root root))) (chainOf source id (.next (.initialFirst (.root root))))
    (by rfl) (by rfl)
  have same : kernel = current := RustM.ok.inj (constructed.symm.trans actual)
  subst kernel
  exact ⟨_, _, refined, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.from_counters' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.from_counters

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.concrete_rootVector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.server_positioned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.beacon_positioned
