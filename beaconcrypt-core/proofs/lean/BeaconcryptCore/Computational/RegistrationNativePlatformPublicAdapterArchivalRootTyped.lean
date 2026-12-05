-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootBeacon
/-! Every actual corrected typed callback reifies honest root and public HMAC calls into one persistent private Book. Other callbacks remain the same proved ordinary indexed-KEM client. The real interpretation erases exactly, without a supplied complete-source correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK E Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Spec := RegistrationNativePlatformPublicAdapterArchivalRootServer.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

noncomputable def handler (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)))
  | .inr (.accept packet) => RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept checks packet
  | .inr (.finish owner packet) => RegistrationNativePlatformPublicAdapterArchivalRootBeacon.beacon
      (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish setup
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) owner packet)
  | .inr (.hmac key message) => (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).query (.inr (.inr (key, message)))
  | query => simulateQ RegistrationNativePlatformPublicAdapterArchivalRootServer.embed
      (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire query)

/-- Every current typed callback has the identical complete ordinary-KEM source program after real root/HMAC erasure. -/
theorem query_real (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeRawAdapter.TypedSpec.Domain) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (handler (n := n) (source := source) (E := E) setup checks wire query) =
      RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire query := by
  cases query with
  | inl coin => exact RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real setup _
  | inr query =>
    cases query with
    | accept packet => exact RegistrationNativePlatformPublicAdapterArchivalRootServer.typedAccept_real setup checks _
    | finish owner packet => exact RegistrationNativePlatformPublicAdapterArchivalRootBeacon.finish_free_real setup _ _ _
    | hmac key message => rfl
    | create edPin mlPin keyId | bundle owner | build session application | hash bytes
      | serverSend key plaintext | serverRaw raw | beaconSend owner plaintext | beaconRaw owner raw =>
        exact RegistrationNativePlatformPublicAdapterArchivalRootServer.embed_real setup _

/-- All adaptive current typed continuations retain the same exact source results under real private instrumentation. -/
theorem program_real (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (work : OracleComp RegistrationNativeRawAdapter.TypedSpec Value) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (simulateQ (handler (n := n) (source := source) (E := E) setup checks wire) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, query_real, ih]

noncomputable def free (setup : Setup base KemSK) (checks : Checks) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK))) := fun query =>
  simulateQ (handler setup checks RegistrationNativeConcreteCodec.wire)
    (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))

/-- Low-source parsing retains the same internally derived current source callback while reifying every honest root and public HMAC call. -/
theorem low_real (setup : Setup base KemSK) (checks : Checks)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (free (n := n) (source := source) (E := E) setup checks query) =
      RegistrationNativePlatformPublicAdapterArchivalKemSource.free (setup := setup) (checks := checks) query := by
  exact program_real setup checks RegistrationNativeConcreteCodec.wire _

/-- The complete actual admitted low first phase retains the same ordinary KEM client after real root/HMAC instrumentation erasure. -/
theorem low_program_real (setup : Setup base KemSK) (checks : Checks)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value) :
    simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootServer.erase setup)
      (simulateQ (free (n := n) (source := source) (E := E) setup checks) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.free (setup := setup) (checks := checks)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query next ih => simp [simulateQ_bind, low_real, ih]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.query_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.query_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped.low_program_real
