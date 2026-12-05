-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownBridgeFinal
/-! Known World (A-FA-17 endpoint).

`known_world`: the LR entry game `LaterDisclosureKeyStage.lorEntryGame` equals in distribution the record observer `RegistrationNativeLorRecordSecurity.recordObserver` on the ghost record views `ghostReal` of the decorated known World client `ghostWork`, at the concrete codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)` and route `RegistrationNativePlatformPublicAdapterRouting.route` (decisions D3, D5 of the A-FA-17 plan).

It is `known_world_of_bridge` (WK.Assembly: entry game = known World run, record-view naturality, coverage given the trace bridge) applied to `bridge_holds` (WK.BridgeFinal: the step V3 trace bridge on every World run). The only hypothesis is `bounded` (decision D9), the same original-budget hypothesis that `LaterDisclosureKeyStage.lor_key_hop` already carries. -/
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
variable {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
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
variable (identityIndex : Nat) (serverKeyId : U64)
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "codecD" => CborRawCanonicalBuild.canonical
  (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- **`known_world` (A-FA-17).** The left side is literally the LR entry game `LaterDisclosureKeyStage.lorEntryGame` (= `entryGame (n := budget.cap 4 + budget.cap 5) … (pure true) …`), so A-FA-21 can use this statement by `exact`. The right side is the record observer on the ghost record views of the decorated known World client at the D5 codec and route (decision D3; `ghost_lrView` gives the skeleton form `(lrView target winning ∘ ghostView) <$> RecordViewCrypto.real …`). The only hypothesis is `bounded`: every first-phase publication respects the original public budget in mode P (decision D9; the identical hypothesis of `LaterDisclosureKeyStage.lor_key_hop`). -/
theorem known_world
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget) (winning : Bool) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorEntryGame configuration identityIndex serverKeyId bounds
        first second budget previous filter guess target winning =ᵈ
      RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target
          winning <$> ghostReal setup codecD routeD
        (ghostWork (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
          serverKeyId target) :=
  known_world_of_bridge configuration bounds first second budget previous identityIndex serverKeyId filter guess bounded
    target winning
    (bridge_holds (n := cap) (KemSK := KemSK) configuration bounds first second budget previous (pure true) identityIndex
      serverKeyId filter guess target winning)

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-! ## Dependency guards -/

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_world
