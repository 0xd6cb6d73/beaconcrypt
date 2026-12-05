-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietCreateBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStopQuietRecordWorld
/-! Every actual typed/low callback is internally certified from its concrete controller and full reached-state wrappers. The Word service is quiet only on view/low/KEM requests; policy-checked reads remain separate and may issue protected disclosures. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VQuery)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin
attribute [local irreducible] RegistrationNativeBeaconFrontend.create RegistrationNativePlatformGenericBundle.program
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootReferenceBeaconFinish.client
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)

/-- Every actual typed command retains its original complete controller and source callbacks. -/
theorem typed_quiet (exposed : Bool) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (state : List (Option Handle) × StateH n source P KemSK) :
    ((typedH cfg rootIndex exposed query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | inl coin => exact observed_lift_quiet _ (beacon_coins_quiet coin) state
  | inr query => cases query with
    | create edPin mlPin keyId =>
      exact observed_lift_quiet _
        (create_quiet cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId) state
    | bundle owner =>
      apply observed_lift_quiet
      intro before
      apply state_map_quiet
      exact bundle_quiet cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer owner
    | accept packet =>
      exact accept_observed_quiet cfg.setup cfg.checks cfg.representation cfg.created.seed
        cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration rootIndex packet state
    | build handle application =>
      apply observed_lift_quiet
      intro before
      apply state_map_quiet
      exact build_quiet cfg (RegistrationNativeWire.ledgerCodec
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire)) handle application
    | finish owner packet =>
      exact finish_observed_quiet cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) rootIndex owner packet state
    | hmac key message =>
      exact allQueriesSatisfy_pure _ _
    | hash bytes =>
      exact observed_lift_quiet _ (finish_native_quiet _ (world_quiet _ (effects_quiet (.inr (.hash bytes))))) state
    | serverSend key plaintext =>
      exact observed_lift_quiet _
        (record_quiet cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inl (.inl (plaintext, key)))) state
    | serverRaw raw =>
      exact observed_lift_quiet _
        (record_quiet cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inl (.inr raw))) state
    | beaconSend owner plaintext =>
      exact observed_lift_quiet _
        (record_quiet cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inr (owner, .inl plaintext))) state
    | beaconRaw owner raw =>
      exact observed_lift_quiet _
        (record_quiet cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire) cfg.reserveFrame cfg.route (.inr (owner, .inr raw))) state

/-- The entire literal raw/native-adapter AST inherits actual typed callback quietness internally. -/
theorem low_quiet (parsed : Nat) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (state : StateH n source P KemSK) :
    ((lowH cfg rootIndex parsed query).run state).AllQueriesSatisfy NonReveal := by
  apply observed_run_quiet
  intro before
  exact quiet_simulate_run _ (fun _ => True) (fun request _ => typed_quiet cfg rootIndex _ request)
    _ (all_queries _) before

/-- The actual Word request classes that do not perform a disclosure read. -/
def NonRead : VQuery → Prop
  | .read _ _ => False
  | _ => True

/-- Each actual non-read Word request is quiet without a source or method premise. -/
theorem word_quiet {budget : PqxdhDeploymentInterface.Budget}
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (query : VQuery) (allowed : NonRead query) (state : StateH n source P KemSK) :
    ((wordH cfg rootIndex target query).run state).AllQueriesSatisfy NonReveal := by
  cases query with
  | view => exact allQueriesSatisfy_pure _ _
  | low parsed query => exact low_quiet cfg rootIndex parsed query state
  | read transcript request => exact False.elim allowed
  | kem handle => exact kem_quiet cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge false (.inr (.inl (.reveal handle))) state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.typed_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.typed_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.low_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.NonRead' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.NonRead

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.word_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleStop.word_quiet
