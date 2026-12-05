-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceHeadIndex
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSource
/-! The original Configuration, actual created identity/credential and same sampled KEM Prepared value define the complete Runtime directly. Its ambient is the literal original baseOther by definition, without a caller field equality, callback equation, source relation or new preparation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {E I R Error : Type} {base : OracleSpec I}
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
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

noncomputable def sourceRuntime : Runtime n source P KemSK E base where
  setup := setup
  checks := checks
  wire := RegistrationNativeConcreteCodec.wire
  route := RegistrationNativePlatformPublicAdapterRouting.route
  representation := configuration.agreement.representation
  created := created
  credential := credential
  view := configuration.keyView
  failure := configuration.sealFailure
  allocation := RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin
  reserveRegistration := configuration.reserveRegistration
  reservePeer := configuration.reservePeer
  reserveFrame := configuration.reserveFrame
  erased := configuration.erased
  helper := RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame
  writer := RegistrationNativePlatformConcreteSource.writer configuration.reservePackets
  selected := target.2.val
  pairs := prepared.pairs
  publicKey := prepared.publicKey
  challenge := prepared.challenge
  selectedAccept := target.1.val

theorem sourceRuntime_ambient :
    ambientB (sourceRuntime (n := n) configuration created credential target prepared) =
      RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential := rfl

theorem sourceRuntime_initialized (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    initializedRuntime (sourceRuntime configuration created credential target prepared) initial =
      sourceRuntime configuration initial.created initial.credential target prepared := rfl

theorem sourceRuntime_tagged (index : Nat) (root : PqxdhSecretInputKdf.RootOutput)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (refused : Option Nat) :
    taggedClientB (sourceRuntime (n := n) configuration created credential target prepared) index target serverKid bounds refused root =
      RegistrationNativePlatformPublicAdapterLiveFsRootSplit.taggedImplB setup checks
        (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
        budget.create target.2 target.1.val created credential
        (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop created credential target)
        setup.source.crypto serverKid bounds refused prepared index root := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime_ambient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime_initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime_initialized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime_tagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime_tagged
