-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHalvesGuard
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! Both initialization directions are opaque references to one root, with source interpretation kept on the world side. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial
open PqxdhJointKdfGame
open RawCtxSourceChainHandles (Chain chainOf HandleKernel nativeKernel)
open RawCtxChainInitialization (initialSend initialReceive)

/-- A root reference is a public private-client identifier, not the source root bytes. -/
abbrev RootRef := Nat
abbrev InitialHandle := Chain RootRef

/-- Both role-specific initial handles refer to the same root reference and carry no chain bytes. -/
def initialHandles (beacon : Bool) (root : RootRef) : InitialHandle × InitialHandle :=
  (initialSend beacon (.root root), initialReceive beacon (.root root))

/-- The Server after its first send and the Beacon after receiving it retain the literal two directions. -/
def server (root : RootRef) : RustM (HandleKernel RootRef) :=
  RefinedRatchet.from_counters InitialHandle 1#u64 0#u64 (.next (.initialFirst (.root root))) (.initialSecond (.root root))
def beacon (root : RootRef) : RustM (HandleKernel RootRef) :=
  RefinedRatchet.from_counters InitialHandle 0#u64 1#u64 (.initialSecond (.root root)) (.next (.initialFirst (.root root)))

/-- The actual native split is one initial-label response, shared by the two handles in both roles. -/
theorem initial_source (source : FixedHkdfSha512NoSaltSource) (roots : RootRef → RatchetChain) (root : RootRef) (isBeacon : Bool) :
    pqxdh.split_initial_ratchet_kdf_output
      (RawCtxSourceHkdf.initialResponse source.crypto ⟨(roots root).bytes, ratchet.INITIAL_RATCHET_INFO⟩).bytes
      (if isBeacon then (PqxdhInitialRatchetComplementarity.beaconPending (roots root).bytes).initialization
        else (PqxdhInitialRatchetComplementarity.serverPending (roots root).bytes).initialization) =
      ok ⟨chainOf source roots (initialHandles isBeacon root).1, chainOf source roots (initialHandles isBeacon root).2⟩ := by
  simpa only [initialHandles, RawCtxSourceChainHandles.chainOf] using
    RawCtxChainInitialization.initial_split source roots isBeacon (.root root)

/-- The exact post-first-send Server source kernel is recovered without sending root bytes to its handle constructor. -/
theorem server_source (source : FixedHkdfSha512NoSaltSource) (roots : RootRef → RatchetChain) (root : RootRef) :
    ConcreteRatchetKernel.from_counters 1#u64 0#u64
      (chainOf source roots (.next (.initialFirst (.root root)))) (chainOf source roots (.initialSecond (.root root))) =
      nativeKernel source roots <$> server root :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.from_counters source roots 1#u64 0#u64 _ _

/-- The exact post-first-receive Beacon source kernel uses the opposite direction and same root reference. -/
theorem beacon_source (source : FixedHkdfSha512NoSaltSource) (roots : RootRef → RatchetChain) (root : RootRef) :
    ConcreteRatchetKernel.from_counters 0#u64 1#u64
      (chainOf source roots (.initialSecond (.root root))) (chainOf source roots (.next (.initialFirst (.root root)))) =
      nativeKernel source roots <$> beacon root :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.from_counters source roots 0#u64 1#u64 _ _


/-- Handle allocation only: one symbolic initialization query returns both directional handles. Sampling, shared-cell storage and native accounting remain separate obligations. -/
def InitSpec : OracleSpec RootRef := fun _ => InitialHandle × InitialHandle

def initService : QueryImpl InitSpec ProbComp := fun root =>
  pure (.initialFirst (.root root), .initialSecond (.root root))

/-- Each initialization request obtains both opaque halves in one service query. -/
def initQuery (root : RootRef) : OracleComp InitSpec (InitialHandle × InitialHandle) := InitSpec.query root

/-- Production interprets that one opaque query as the two actual Server-direction initial chains. -/
theorem init_query_source (source : FixedHkdfSha512NoSaltSource) (roots : RootRef → RatchetChain) (root : RootRef) :
    (fun result => (chainOf source roots result.1, chainOf source roots result.2)) <$> simulateQ initService (initQuery root) =
      pure (chainOf source roots (.initialFirst (.root root)), chainOf source roots (.initialSecond (.root root))) := by
  simp [initQuery, initService]

/-- Equal referenced root bytes produce exactly the same actual initial-label cell; references need not be distinct. -/
theorem initial_alias (source : FixedHkdfSha512NoSaltSource) (roots : RootRef → RatchetChain) (left right : RootRef)
    (equal : roots left = roots right) :
    (chainOf source roots (.initialFirst (.root left)), chainOf source roots (.initialSecond (.root left))) =
      (chainOf source roots (.initialFirst (.root right)), chainOf source roots (.initialSecond (.root right))) := by
  simp only [RawCtxSourceChainHandles.chainOf, equal]

/-- Both source initialization halves are the projections of the same 76-byte stream under the initial label. -/
theorem initial_shared (source : FixedHkdfSha512NoSaltSource) (input : Pqxdh.Bytes) :
    Pqxdh.rootChains source.crypto input = PqxdhJointKdf.initialProjection
      (PqxdhJointKdf.productionStream source.crypto (PqxdhJointKdf.initialAddress input)) :=
  PqxdhJointKdf.rootChains_eq_initialProjection source.crypto source.prefixConsistent input


/-- Allocating both directions issues exactly one symbolic initialization request. -/
theorem init_query_bound (root : RootRef) : (initQuery root).IsTotalQueryBound 1 := by
  exact ⟨by change 0 < 1; decide, fun _ => True.intro⟩

#guard_full_output_values init_query_source includes [initService, initQuery]
#guard_full_output_values initial_shared includes [PqxdhJointKdf.rootChains_eq_initialProjection]
#guard_full_output_values initial_source includes [RawCtxChainInitialization.initial_split, pqxdh.split_initial_ratchet_kdf_output,
  RawCtxSourceHkdf.initialResponse]
#guard_full_output_values server_source includes [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.from_counters]
#guard_full_output_values beacon_source includes [RegistrationNativePlatformPublicAdapterLiveDisclosureLineageKernels.from_counters]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.RootRef' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.RootRef

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.InitialHandle' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.InitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initialHandles' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initialHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.server

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.beacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initial_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initial_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.server_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.beacon_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.beacon_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.InitSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.InitSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initService' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initQuery' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initQuery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.init_query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.init_query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initial_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initial_alias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initial_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.initial_shared

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.init_query_bound' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitial.init_query_bound
