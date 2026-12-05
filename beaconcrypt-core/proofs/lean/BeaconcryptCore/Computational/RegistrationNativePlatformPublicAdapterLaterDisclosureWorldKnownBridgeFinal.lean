-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownAssembly
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeOwnerFinal
/-! The step V3 bridge (A-FA-17): `bridge_holds` proves `BridgeTarget` (the STEP-V2 §5 target, WK.Assembly) by splitting every admitted test handle into the Server peer case (`ghost_peer_final`, WK.BridgePeerFinal) and the Beacon owner case (`ghost_owner_final`, WK.BridgeOwnerFinal), both instantiated at the D5 codec `ledgerCodec RegistrationNativeConcreteCodec.wire`, the route `RegistrationNativePlatformPublicAdapterRouting.route` and the initial record World `PqxdhRecordLiftWorld.initial`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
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
/-- The step V3 target holds: `BridgeTarget` for every observer filter, guess, target and winning bit. -/
theorem bridge_holds (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    BridgeTarget (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId filter guess
      target winning := by
  intro bounded r supported finished reached hit
  have peers := ghost_peer_final configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    bounded _ _ target _ filter guess winning r supported finished reached hit
  have owners := ghost_owner_final configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    bounded _ _ target _ filter guess winning r supported finished reached hit
  intro before entry after handle left right split query admitted
  cases handle with
  | peer keyId => exact peers before entry after _ left right split query admitted keyId rfl
  | owner index => exact owners before entry after _ left right split query admitted index rfl

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bridge_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.bridge_holds
