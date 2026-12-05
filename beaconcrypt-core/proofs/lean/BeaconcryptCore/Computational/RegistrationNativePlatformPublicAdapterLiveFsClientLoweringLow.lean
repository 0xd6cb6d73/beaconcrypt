-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed
/-! The live reduction obtains the actual opening client, forwards one indexed lower callback and privately updates its roots and snapshots. The ordinary callback reply is the only returned value. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
variable {n : Nat} {KemSK : Type} {source : RegistrationNativeMldsa.Source}

noncomputable def getClient : OracleComp (Spec (n := n) (source := source) (KemSK := KemSK))
    (RegistrationNativeKemServerState.State n source) :=
  (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inr (.inl ())))

noncomputable def clientLow (currentScope : Option Scope) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (StateT (ClientState n source KemSK) (OracleComp (Spec (n := n) (source := source) (KemSK := KemSK)))) :=
  fun query before => do
    let opening ← getClient
    let result ← (Spec (n := n) (source := source) (KemSK := KemSK)).query (.inl (.inl (opening.parsedAccepts, query)))
    pure (result.1, afterLow currentScope query result.1 result.2 opening before)

#guard_full_output_values clientLow includes [getClient,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow]
#guard_full_output_values clientLow excludes [
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected,
  RegistrationNativePlatformPublicAdapterLiveFsBeaconViewFrame.rootsOf]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow
