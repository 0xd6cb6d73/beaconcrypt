-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFinalObservers

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
open scoped ENNReal
set_option autoImplicit false
set_option warningAsError true

/-! The LaterDisclosure hidden-recovery step. A-FA-19 proved that the ghost (known) run and the actual hidden run give exactly the same LR record observation and the same APP view, so the unused-seed audit is the constant `pure false`. By the owner's decision of 2026-12-03 the hidden-recovery loss is therefore the constant zero: this module packages the audit bound and the LR and APP known/hidden distances against that zero loss, with no PRF, byte-guess or startup-expectation term. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open Classical
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- The hidden-recovery loss: zero, because the known/hidden step is exact (owner decision 2026-12-03). -/
def hiddenLoss {accept capacity : Nat} (_target : Fin accept × Fin capacity) : ℝ≥0∞ := 0

/-- The prescribed unused-seed audit is bounded by the hidden-recovery loss. -/
theorem audit_bound {accept capacity : Nat} (target : Fin accept × Fin capacity) :
    Pr{let bit ← RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit target}[bit = true] ≤
      hiddenLoss target :=
  (RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.audit_probability_zero target).le

section Endpoints
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {ι : Type} {base : OracleSpec ι}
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

local notation "cap" => budget.cap 4 + budget.cap 5
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativePlatformConcreteSource.wire
local notation "codecD" => CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The LR known/hidden step: A-FA-19's exact until-bad bound with the audit replaced by the zero hidden-recovery loss. -/
theorem lr_hidden_step
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (filter : RegistrationNativeLorEvents.Filter (Value × Out)) (guess : Value × Out → Bool)
    (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    ENNReal.ofReal (discreteDistance
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
        ghostReal setup codecD routeD (ghostWork (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId target))
      (RegistrationNativeLorRecordSecurity.recordObserver setup.source.crypto canonical serverKeyId budget filter guess target winning <$>
        RegistrationNativeRecordViewCrypto.real setup codecD routeD
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second budget previous
            (pure true) identityIndex serverKeyId target))) ≤ hiddenLoss target :=
  (RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_until_bad configuration bounds first second budget previous
    identityIndex serverKeyId bounded filter guess target winning).trans (audit_bound target)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The APP known/hidden step: A-FA-19's exact appView until-bad bound with the audit replaced by the zero hidden-recovery loss. -/
theorem app_hidden_step
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication))
    (claim : Value × Out → Option (Nat × Pqxdh.Bytes)) (target : Fin budget.accept × Fin budget.capacity) (winning : Bool) :
    ENNReal.ofReal (discreteDistance
      (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning <$>
        ghostReal setup codecD routeD (ghostWork (n := cap) configuration bounds first second budget previous (pure true) identityIndex serverKeyId target))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView setup serverKeyId budget claim target winning <$>
        RegistrationNativeRecordViewCrypto.real setup codecD routeD
          (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second budget previous
            (pure true) identityIndex serverKeyId target))) ≤ hiddenLoss target :=
  (RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.app_known_hidden_until_bad configuration bounds first second budget previous
    identityIndex serverKeyId bounded claim target winning).trans (audit_bound target)

end Endpoints
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.hiddenLoss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.hiddenLoss

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.audit_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.audit_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.lr_hidden_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.lr_hidden_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.app_hidden_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenRecovery.app_hidden_step
