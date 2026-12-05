-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRouteRecord
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotExports

/-! The accepted fixed-World withholding law uses the SAME literal startup and actual Configuration witnesses. This lemma retains the FULL supplied World on both events; generic event transfer to a truncated World is proved separately under the approved SpanFits condition. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec StateG)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error A J U : Type}
variable {base : OracleSpec I} {upperSpec : OracleSpec J}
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
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (rootIndex : Nat) (identityIndex : Nat) (identifier : U64) (rng : R) (previous : P)
variable (upper : RegistrationNativeExperiment.Public → QueryImpl upperSpec
  (StateT U (OracleComp (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK))))
variable (work : RegistrationNativeExperiment.Public → OracleComp upperSpec A)
variable (upperBefore : RegistrationNativeExperiment.Public → U)
variable (world : CellService.World) (direction : Direction) (depth : Nat)
variable (core : U → StateG CellService.Handle source KemSK) (refused : Option Nat)
variable (ok : RegistrationNativeExperiment.Public → A × U → Bool)
variable (cands : RegistrationNativeExperiment.Public → A × U → List CtxKey)
variable (discipline : ∀ publication, SlotClient (upper publication) core refused (ok publication) (cands publication))
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view setup.joint
  (AdapterServerConstructorStartup.edCore ensureInit))

include objects ensureInit serverEd discipline in
/-- Fixed FULL-World exact event withholding for every original disciplined upper client/event triple/position. Conversion, AEAD length, ML-DSA generation and both getters are the EXISTING Configuration fields, never new caller premises. -/
theorem withhold_world_of
    (spans : RegistrationNativeExperiment.Public → Direction → A × U → Nat)
    (tpos : RegistrationNativeExperiment.Public → A × U → Option (Direction × Nat)) :
    Pr{let result ← (Startup.native (n := n) configuration target rootIndex identityIndex identifier rng previous
      upper work upperBefore world (stopFrom direction depth))}[
      StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
        (direction := direction) (ordinal := depth) spans tpos result = true] =
    Pr{let result ← (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.component
      ctxDecode setup.source.crypto (CellService.keyAt setup.source world (direction, depth)))
      (Startup.ctx (n := n) configuration target rootIndex identityIndex identifier rng previous
        upper work upperBefore world (stopFrom direction depth) direction depth)).run AdaptiveCtxDynamicKnownKeys.initialSource}[
      StartupWithholding.eventK (setup := setup) (ok := ok) (cands := cands) (world := world)
        (direction := direction) (ordinal := depth) spans tpos result.1 = true] := by
  exact RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withhold_exact (n := n)
    (configuration := configuration) (target := target) (rootIndex := rootIndex)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (upper := upper) (work := work) (upperBefore := upperBefore)
    (world := world) (direction := direction) (ordinal := depth)
    (core := core) (refused := refused) (ok := ok) (cands := cands) (discipline := discipline)
    (views := views) (objects := objects) (ensureInit := ensureInit) (serverEd := serverEd)
    (ml := configuration.mlGeneration) (edGetter := configuration.edGetter) (mlGetter := configuration.mlGetter)
    configuration.converted configuration.sealLength spans tpos

#guard_full_output_values withhold_world_of includes [RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.withhold_exact]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.withhold_world_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.withhold_world_of
