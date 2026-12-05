-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterUnifiedStartupEd
/-! The archival prefix hop specializes the existing initialized current-source distance bound to the LR and APP target views. The intermediate game has consistent uniform roots at the same parsed-accept and owner coordinates. Its explicit loss is the same-startup expectation of the existing KEM, correctness, correlated Extract and root Expand reductions, with the initial root book fixed to the empty book. The startup Ed contract and root correctness are derived from the existing configuration and full source key-schedule correctness. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEvents (book₀ lift lorShare appShare)

variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (rng : R) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire


variable (objects : AdapterServerConstructorObjects.Leaves configuration.views)
variable (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (bounded : ∀ publication,
  RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
local notation "cap" => budget.cap 4 + budget.cap 5

section Lor
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "observe" => RegistrationNativeLorRecordSecurity.observer setup.source.crypto canonical serverKeyId budget filter guess

/-- The LR intermediate game: the existing consistent uniform-root experiment at the canonical target coordinates, including the same adaptive archival post client. -/
noncomputable def mid (target : Target budget) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.uniformGame (n := cap) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second (lift (observe target winning)) (pure true)
    identityIndex serverKeyId budget previous target.1 target.2

/-- The exact initialized prefix loss of the existing KEM-first reduction at the LR view, fixing the empty initial root book. -/
noncomputable def prefixLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.loss (n := cap) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second (lift (observe target winning)) (pure true)
    identityIndex serverKeyId budget previous book₀ target.1 target.2

include objects correct functional bounded in
/-- The actual archival LR share is within the explicit prefix loss of its consistent uniform-root intermediate game. -/
theorem prefix_hop (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((lorShare configuration identityIndex serverKeyId rng bounds first second budget previous
        filter guess target winning).boolDistance
      (mid configuration identityIndex serverKeyId bounds first second budget previous filter guess target winning)) ≤
      prefixLoss configuration identityIndex serverKeyId bounds first second budget previous filter guess target winning :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_distance (n := cap) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second (lift (observe target winning)) (pure true)
    identityIndex serverKeyId budget previous book₀ objects
    (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) rng correct.root functional bounded
    target.1 target.2
end Lor

section App
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
/-- The APP intermediate game at the same canonical target coordinates, for winning or selector decisions on the first value and post output. -/
noncomputable def appMid (target : Target budget) (winning : Bool) : ProbComp Bool :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.uniformGame (n := cap) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)) (pure true)
    identityIndex serverKeyId budget previous target.1 target.2

/-- The same exact KEM-first prefix loss specialized to the APP winning or selector view. -/
noncomputable def appPrefixLoss (target : Target budget) (winning : Bool) : ℝ≥0∞ :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.loss (n := cap) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)) (pure true)
    identityIndex serverKeyId budget previous book₀ target.1 target.2

include objects correct functional bounded in
/-- The actual archival APP share is within the explicit prefix loss of its consistent uniform-root intermediate game. -/
theorem app_prefix_hop (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((appShare configuration identityIndex serverKeyId rng bounds first second budget previous
        claim target winning).boolDistance
      (appMid configuration identityIndex serverKeyId bounds first second budget previous claim target winning)) ≤
      appPrefixLoss configuration identityIndex serverKeyId bounds first second budget previous claim target winning :=
  RegistrationNativePlatformPublicAdapterArchivalIndexedGame.source_distance (n := cap) configuration bounds
    PqxdhDeploymentInterface.Mode.P first second (lift (if winning then RegistrationNativeCanonicalCoverage.decision setup.source.crypto canonical serverKeyId budget claim target
      else fun result => RegistrationNativeCanonicalSelector.selected setup.source.crypto canonical serverKeyId budget claim target
        result.1 result.2)) (pure true)
    identityIndex serverKeyId budget previous book₀ objects
    (RegistrationNativePlatformPublicAdapterUnifiedStartupEd.contract configuration) rng correct.root functional bounded
    target.1 target.2
end App

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefixLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefix_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.prefix_hop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appMid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appMid

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appPrefixLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.app_prefix_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.app_prefix_hop
