-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped
/-! The complete corrected higher typed and raw low source expose Beacon Finish's initial/typed cells before sample folding. Old root/KEM/native callbacks are retained literally and will share the viewed ambient table through their source interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
open RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon (embed forget)

noncomputable def handler (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inr (.finish index packet) => RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.beacon
      (RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.finish setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) index packet)
  | query => simulateQ embed (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query)

private theorem embedded_source (setup : Setup base KemSK)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterArchivalRootTyped.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) Value) :
    simulateQ (forget setup) (simulateQ embed work) = work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, embed, forget, ih]

/-- Every actual corrected typed callback retains the exact original free source program after production-cell interpretation, including the complete Beacon Finish failure/success tree. -/
theorem query_source (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    simulateQ (forget setup) (handler (n := n) (source := source) (E := E) setup checks wire query) =
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire query := by
  cases query with
  | inl coin => exact embedded_source setup _
  | inr command =>
    cases command with
    | finish index packet => exact RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedBeacon.finish_free_source setup _ index packet
    | accept packet => exact embedded_source setup _
    | create edPin mlPin keyId => exact embedded_source setup _
    | bundle index => exact embedded_source setup _
    | build handle application => exact embedded_source setup _
    | hmac key message => exact embedded_source setup _
    | hash message => exact embedded_source setup _
    | serverSend key plaintext => exact embedded_source setup _
    | serverRaw raw => exact embedded_source setup _
    | beaconSend owner plaintext => exact embedded_source setup _
    | beaconRaw owner raw => exact embedded_source setup _

/-- Arbitrary complete adaptive typed sequences keep the full original root/native control flow after only cell-view reification is erased. -/
theorem program_source (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) :
    simulateQ (forget setup) (simulateQ (handler (n := n) (source := source) (E := E) setup checks wire) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.handler setup checks wire) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, query_source, ih]

noncomputable def free (setup : Setup base KemSK) (checks : Checks) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query =>
  simulateQ (handler setup checks RegistrationNativeConcreteCodec.wire)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))

/-- Literal original parser/admission paths retain their exact higher source callbacks while exposing reached Finish cell occurrences. -/
theorem low_source (setup : Setup base KemSK) (checks : Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    simulateQ (forget setup) (free (n := n) (source := source) (E := E) setup checks query) =
      RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks query :=
  program_source setup checks RegistrationNativeConcreteCodec.wire _

/-- Complete adaptive raw low work retains all original admitted/refused callbacks and source values under the same internally proved viewed-cell source interpretation. -/
theorem low_program_source (setup : Setup base KemSK) (checks : Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) :
    simulateQ (forget setup) (simulateQ (free (n := n) (source := source) (E := E) setup checks) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootTyped.free setup checks) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp only [simulateQ_bind, simulateQ_spec_query, low_source, ih]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.low_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.low_program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped.low_program_source

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSymmetricCellViewedTyped
