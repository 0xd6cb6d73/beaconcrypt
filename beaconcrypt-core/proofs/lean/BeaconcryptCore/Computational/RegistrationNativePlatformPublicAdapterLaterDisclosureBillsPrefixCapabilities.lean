-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsPrefixExtract
/-! Both actual indexed and ordinary native archival compiler clients derive private-create and no-reveal certificates from the original public budget. Capture metadata, private ordinal and adaptive post syntax add no private key capability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open RegistrationNativePlatformPublicAdapterArchivalCapture (Archive Reveal)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
/-- The exact two original source clients keep their constructor allowance and make no private reveal, including the entire later adaptive post program. -/
def PrefixKemResources (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (past : Archive) (selectedAccept : Nat) : Prop :=
  let firstProgram := RegistrationNativePlatformPublicAdapterArchivalRootKemSelection.firstProgram setup bounds mode first initial
  let indexed := simulateQ (RegistrationNativePlatformPublicAdapterArchivalIndexedEarly.compile (E := E) setup checks selectedAccept)
    (RegistrationNativePlatformPublicAdapterArchivalIndexedTemplate.program initial.created
      (RegistrationNativeKemServerState.project initial.state) past firstProgram (after initial.public))
  let native := RegistrationNativePlatformPublicAdapterArchivalKemExecution.client (E := E) (setup := setup) (checks := checks)
    initial.created (RegistrationNativeKemServerState.project initial.state) past firstProgram (after initial.public)
  (indexed.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
    indexed.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) 0) ∧
  (native.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .create) budget.create ∧
    native.IsQueryBoundP (RegistrationNativePlatformPublicAdapterArchivalKemCaps.predicate (n := n) (source := source) (E := E) (KemSK := KemSK) .reveal) 0)
/-- Both complete actual archival compiler capability certificates follow from the original public program budget alone. -/
theorem prefix_kem_resources (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (first : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (after : RegistrationNativeExperiment.Public → RustM (Value × RegistrationNativeLedger.State) → Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Bool)
    (budget : PqxdhDeploymentInterface.Budget)
    (publicRespects : ∀ observation, RegistrationNativePlatformPublicAdapterInterface.Respects mode budget (first observation))
    (initial : RegistrationNativeExperiment.Initial n KemSK source) (past : Archive) (selectedAccept : Nat) :
    PrefixKemResources (E := E) setup checks bounds mode first after budget initial past selectedAccept := by
  constructor
  · exact RegistrationNativePlatformPublicAdapterArchivalIndexedCaps.public_client_bills setup checks selectedAccept initial.created
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds mode (first initial.public) budget (publicRespects initial.public)
      (RegistrationNativeKemServerState.project initial.state) past (after initial.public)
  · exact RegistrationNativePlatformPublicAdapterArchivalKemSourceCaps.public_client_bills setup checks initial.created
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds mode (first initial.public) budget (publicRespects initial.public)
      (RegistrationNativeKemServerState.project initial.state) past (after initial.public)
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixKemResources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.PrefixKemResources
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_kem_resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prefix_kem_resources
