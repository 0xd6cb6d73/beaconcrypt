-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! A tested Server peer reads its session from the same actual Build occurrence recorded with its selected birth. Root equality never chooses a different session or authentication. This is an operational metadata correspondence, not a final forward-secrecy bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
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
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (info)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (scan empty Origin)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Snapshot)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The tested Server session is exactly the Build-slot session in the metadata of that same selected birth occurrence. -/
theorem session_tested (transcript : List PqxdhDeploymentInterface.Entry)
    (snapshot : Snapshot (n := n) configuration created credential)
    (valid : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.Valid configuration created credential snapshot.before)
    (origin : Origin) (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration created credential snapshot =
      some (origin, current))
    (identifier : U64) (peer : snapshot.scope.handle = .peer identifier) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession configuration created credential transcript snapshot =
      (info snapshot.before.1.2 origin).session := by
  simp [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner, peer,
    Option.bind_eq_some_iff, Prod.mk.injEq] at chosen
  obtain ⟨⟨initial, hashed, kind⟩, _associated⟩ := valid.1.2.1 identifier origin chosen.2
  simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession, peer,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected, chosen.1,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.recordOwner, chosen.2, info, kind]

#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveFsWitness.testedSession includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry]
#guard_full_output_values RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordAuthenticationTarget.entry includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.session_tested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsServerView.session_tested
