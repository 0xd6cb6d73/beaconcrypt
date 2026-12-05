-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton

/-! The archival LR middle hop retains the accepted key-stage loss. The LR entry game equals the decorated known record observation, and that observation equals the original hidden World record observation. Composing these exact equalities changes no event and adds no loss. Both event bits and the original optional startup are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (identityIndex : Nat) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

/-- The archival LR intermediate game is within the existing key-stage loss of the original hidden World record observation, for every target and either event bit. -/
theorem middle_hop
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects
      PqxdhDeploymentInterface.Mode.P budget (first publication))
    (target : Target budget) (winning : Bool) :
    ENNReal.ofReal ((RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid configuration identityIndex serverKeyId
        bounds first second budget previous filter guess target winning).boolDistance
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
        RegistrationNativeRecordViewCrypto.real setup codecD routeD
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second
            budget previous (pure true) identityIndex serverKeyId target))) ≤
      RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss configuration identityIndex serverKeyId bounds
        first second budget previous filter guess target winning := by
  simpa only [ProbComp.boolDistance,
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_world configuration bounds first second budget previous
      identityIndex serverKeyId filter guess bounded target winning).trans
      (RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_lr_eq configuration bounds first second budget previous
        identityIndex serverKeyId bounded filter guess target winning)).evalDist_eq] using
    (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lor_key_hop configuration identityIndex serverKeyId bounds
      first second budget previous filter guess correct bounded target winning)

/-- The exact LR skeleton obligation at the prescribed codec, routing, World capacity and pure-true startup is discharged with only the key-stage loss. -/
theorem middle_hyp
    (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects
      PqxdhDeploymentInterface.Mode.P budget (first publication)) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.MiddleHyp setup serverKeyId budget codecD routeD
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second
        budget previous (pure true) identityIndex serverKeyId)
      filter guess
      (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.mid configuration identityIndex serverKeyId bounds first second
        budget previous filter guess)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lorLoss configuration identityIndex serverKeyId bounds first second
        budget previous filter guess) :=
  middle_hop configuration identityIndex serverKeyId bounds first second budget previous filter guess correct bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hop
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hop includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.lor_key_hop,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.known_world,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_lr_eq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hyp
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hyp includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureMiddle.middle_hop]
