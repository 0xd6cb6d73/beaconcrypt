-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLowSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringReadSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
/-! The original public ledger runs inside the private live FS template client. Low callbacks preserve ordinary replies while retaining private root observations in client state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy scope)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow (clientLow)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringRead (clientRead)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def clientLedger (crypto : Pqxdh.Crypto)
    (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source) (refused : Option Nat)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    QueryImpl (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P)
      (StateT (ClientState n source KemSK)
        (OracleComp (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec (n := n) (source := source) (KemSK := KemSK))))
  | .inl query => fun before => do
      let result ← ((QueryImpl.mapStateTBase (clientLow (scope query before))
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P) query).run before.ledger).run before
      pure (result.1.1, { result.2 with ledger := result.1.2 })
  | .inr request => clientRead created credential policy refused request

#guard_full_output_values clientLedger includes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.scope, clientLow, clientRead]
#guard_full_output_values clientLedger excludes [
  RegistrationNativePlatformPublicAdapterLiveFsWitness.witness,
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLedger.clientLedger
