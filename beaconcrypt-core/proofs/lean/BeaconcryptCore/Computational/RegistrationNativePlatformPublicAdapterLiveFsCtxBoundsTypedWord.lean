-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBoundsFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlotComponentTypedWord

/-! Every actual typed command has an internally discharged all-state CTX allowance. Its ordinary observation lift and pure ABI maps retain the original replies and complete reached Word. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxQueryBounds AdaptiveCtxDynamicKnownBounds
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I E A : Type} {base : OracleSpec I}
variable [BeaconcryptCore.Refinement.AdapterSealPrimitive.Operations]

/-- These are literal typed-controller allowances; the later public ledger bill may use larger coordinate-wise allowances. -/
def typedCost (kind : QueryClass) : RegistrationNativeRawAdapter.TypedSpec.Domain → Nat
  | .inl _ => 0
  | .inr (.create ..) | .inr (.hmac ..) => 0
  | .inr (.bundle _) | .inr (.accept _) | .inr (.hash _) => match kind with | .hash => 1 | _ => 0
  | .inr (.build ..) => match kind with | .hash => 3 | .seal => 1 | .raw => 0
  | .inr (.finish ..) => match kind with | .hash => 4 | .seal => 0 | .raw => 1
  | .inr (.serverSend ..) | .inr (.beaconSend ..) => match kind with | .raw => 0 | _ => 1
  | .inr (.serverRaw _) | .inr (.beaconRaw ..) => openingCost kind

attribute [local irreducible] Component.ServerAccept.observed

/-- Every concrete typed branch supplies its own bound at any incoming observations and complete Word state. -/
theorem typed_query_class (kind : QueryClass)
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.Commands.typedQueries cfg rootIndex exposed query).run before).IsQueryBoundP
      (servicePredicate kind) (typedCost kind query) := by
  cases query with
  | inl coin =>
    simpa only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, isQueryBoundP_map_iff, typedCost] using
      finish_coin_class kind coin before.2
  | inr query =>
    cases query with
    | create edPin mlPin keyId =>
      simpa only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, isQueryBoundP_map_iff, typedCost] using
        creation_class kind cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge edPin mlPin keyId before.2
    | bundle owner =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff, StateT.run_map, isQueryBoundP_map_iff]
      exact bundle_class cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
          cfg.publicKey cfg.challenge cfg.writer kind owner before.2
    | accept packet =>
      exact accept_observed_class cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed cfg.reserveRegistration kind rootIndex packet before
    | build handle application =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff, StateT.run_map, isQueryBoundP_map_iff]
      exact build_class kind cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle application before.2
    | finish owner packet =>
      exact finish_observed_class cfg.setup cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed
        kind rootIndex owner packet before
    | hmac key message =>
      exact isQueryBoundP_pure (servicePredicate kind) _ _
    | hash bytes =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff]
      convert (world_class_bound kind (.inr (.hash bytes)) before.2) using 1; rfl
    | serverSend key plaintext =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff]
      convert (record_queries_class kind cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inl (.inl (plaintext, key))) before.2) using 1; rfl
    | serverRaw raw =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff]
      convert (record_queries_class kind cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inl (.inr raw)) before.2) using 1; rfl
    | beaconSend owner plaintext =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff]
      convert (record_queries_class kind cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inr (owner, .inl plaintext)) before.2) using 1; rfl
    | beaconRaw owner raw =>
      dsimp only [Component.Commands.typedQueries, typedCost]
      erw [Component.Commands.lift_observed_run, isQueryBoundP_map_iff]
      convert (record_queries_class kind cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inr (owner, .inr raw)) before.2) using 1; rfl

/-- Original Build and record admission establish the plaintext cap internally; all other typed commands submit no seal plaintext. -/
theorem typed_query_fits
    (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
    (rootIndex : Nat) (exposed : Bool) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option CellService.Handle) × State n source P KemSK) :
    ((Component.Commands.typedQueries cfg rootIndex exposed query).run before).AllQueriesSatisfy
      (fun query => servicePlaintextCost query ≤ Usize.max) := by
  cases query with
  | inl coin =>
    exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inl coin) before)
  | inr query =>
    cases query with
    | build handle application =>
      simpa only [Component.Commands.typedQueries, Component.Commands.lift_observed_run, StateT.run_map,
        AllQueriesSatisfy, isQueryBound_map_iff] using
        build_fits cfg.setup.source RegistrationNativePlatformPublicAdapterLiveFsCtxPayloadEnvelope.decoder
          cfg.allocation cfg.credential cfg.reservePeer cfg.helper cfg.writer handle application before.2
    | serverSend key plaintext =>
      dsimp only [Component.Commands.typedQueries]
      erw [Component.Commands.lift_observed_run]
      rw [AllQueriesSatisfy, isQueryBound_map_iff]
      convert (record_queries_fits cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inl (.inl (plaintext, key))) before.2) using 1; rfl
    | beaconSend owner plaintext =>
      dsimp only [Component.Commands.typedQueries]
      erw [Component.Commands.lift_observed_run]
      rw [AllQueriesSatisfy, isQueryBound_map_iff]
      convert (record_queries_fits cfg.reserveFrame cfg.route (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead
          (.inr (owner, .inl plaintext)) before.2) using 1; rfl
    | create edPin mlPin keyId =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.create edPin mlPin keyId)) before)
    | bundle owner =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.bundle owner)) before)
    | accept packet =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.accept packet)) before)
    | finish owner packet =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.finish owner packet)) before)
    | hmac key message =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.hmac key message)) before)
    | hash bytes =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.hash bytes)) before)
    | serverRaw raw =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.serverRaw raw)) before)
    | beaconRaw owner raw =>
      exact no_seals_plaintext_fits _ _ (typed_query_class .seal cfg rootIndex exposed (.inr (.beaconRaw owner raw)) before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typedCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typedCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_class

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_fits

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typedCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.openingCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_class includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.bundle_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.accept_observed_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.finish_observed_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_class]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_fits includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.typed_query_class,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.build_fits,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.record_queries_fits]
