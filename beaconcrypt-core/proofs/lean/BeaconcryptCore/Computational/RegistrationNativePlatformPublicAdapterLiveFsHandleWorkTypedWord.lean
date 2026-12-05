-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkTypedAccept

/-! Explicit native command costs at the SAME Ready/Prepared source runtime instantiate every original codec and retain complete observed state. Parsing may refuse but introduces no extra callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error : Type}
variable {base : OracleSpec I}
private theorem word_coin_one (query : unifSpec.Domain) (before : StateH n source P KemSK) :
    ((beaconCoinsH query).run before).IsTotalQueryBound 1 := by
  apply finish_native_cost _ 1 _ before
  intro word
  apply world_work_cost _ 1 _ word
  intro state
  change ((sampledH (unifSpec.query query : ProbComp _)).run (chargeKindH _ state)).IsTotalQueryBound 1
  exact sampled_cost _ 1 (by simp [IsTotalQueryBound, isQueryBound_query_iff]) _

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
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

/-- Actual total CellSpec costs in the original twelve native command classes. -/
def coreCost (qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Fin 12 → Nat :=
  fun kind => match kind.val with
  | 0 => 1
  | 1 => createCost qKeygen qEncap
  | 2 => bundleCost qKeygen qEncap caps
  | 3 => acceptCost qKeygen qEncap caps
  | 4 => buildCost qSign caps
  | 5 => finishCost qKeygen qEncap
  | 6 => 0
  | 7 => 64
  | _ => recordOwnerCost caps


variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qSign qKeygen qEncap : Nat)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound

section AcceptLeaf
attribute [local irreducible] cfgAt authenticateH
omit allocation signing peerBound bytesBound packetsBound in
private theorem accept_leaf_budget (exposed : Bool) (index : Nat) (packet : registration.InitPacket)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((typedH cfg index exposed (.inr (.accept packet))).run before).IsTotalQueryBound
      (acceptCost qKeygen qEncap caps) := by
  exact typed_accept_observed_cost configuration target ready prepared caps registrationBound qKeygen qEncap
    keygenBound encapBound functional exposed index packet before
end AcceptLeaf

section TypedBudget
attribute [local irreducible] cfgAt authenticateH

/-- Every original typed command has its public allowance at every entering observed Word state. -/
theorem typed_word_cost (exposed : Bool) (index : Nat) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((typedH cfg index exposed query).run before).IsTotalQueryBound
      (coreCost qSign qKeygen qEncap caps (RegistrationNativeRawAdapter.kind query)) := by
  let cfg := cfgAt configuration target ready prepared
  have frameEq : cfg.reserveFrame = configuration.reserveFrame := by
    unfold cfg cfgAt RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime
    rfl
  have frameBound : ∀ amount previous, ((cfg.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes := by
    rw [frameEq]
    exact bytesBound
  cases query with
  | inl coin => exact lift_observed_cost _ 1 (fun word => word_coin_one coin word) before
  | inr command =>
    cases command with
    | create edPin mlPin keyId =>
      exact lift_observed_cost _ _ (fun word => create_cost configuration target ready prepared
        edPin mlPin keyId word qKeygen qEncap keygenBound encapBound functional) before
    | bundle owner =>
      apply lift_observed_cost _ _ _ before
      intro word
      simpa [coreCost, RegistrationNativeRawAdapter.kind, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
        bundle_cost configuration target ready prepared caps qKeygen qEncap keygenBound encapBound functional packetsBound owner word
    | accept packet =>
      have costAt : coreCost qSign qKeygen qEncap caps
          (RegistrationNativeRawAdapter.kind (.inr (.accept packet))) = acceptCost qKeygen qEncap caps := rfl
      rw [costAt]
      exact accept_leaf_budget configuration target ready prepared caps qKeygen qEncap
        keygenBound encapBound functional registrationBound exposed index packet before
    | build handle application =>
      apply lift_observed_cost _ _ _ before
      intro word
      simpa [coreCost, RegistrationNativeRawAdapter.kind, StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff] using
        build_cost configuration target ready prepared caps
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire cfg.wire))
          allocation qSign signing peerBound bytesBound packetsBound handle application word
    | finish owner packet =>
      exact finish_observed_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional exposed
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) index owner packet before
    | hmac key message => trivial
    | hash bytes =>
      exact lift_observed_cost _ 64 (fun word => finish_native_cost _ 64
        (fun current => world_work_cost _ 64 (fun state => effects_cost (.inr (.hash bytes)) state) current) word) before
    | serverSend key plaintext =>
      exact lift_observed_cost _ _ (fun word => record_cost cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire)
        cfg.reserveFrame caps frameBound cfg.route (.inl (.inl (plaintext, key))) word) before
    | serverRaw raw =>
      exact lift_observed_cost _ _ (fun word => record_cost cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire)
        cfg.reserveFrame caps frameBound cfg.route (.inl (.inr raw)) word) before
    | beaconSend owner plaintext =>
      exact lift_observed_cost _ _ (fun word => record_cost cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire)
        cfg.reserveFrame caps frameBound cfg.route (.inr (owner, .inl plaintext)) word) before
    | beaconRaw owner raw =>
      exact lift_observed_cost _ _ (fun word => record_cost cfg.setup (RegistrationNativeWire.ledgerCodec cfg.wire)
        cfg.reserveFrame caps frameBound cfg.route (.inr (owner, .inr raw)) word) before

/-- The actual raw parser refuses or emits at most the corresponding typed command; full states remain. -/
theorem raw_word_cost (exposed : Bool) (index : Nat) (wire : RegistrationNativeWire.Wire)
    (query : RegistrationNativeInterface.Spec.Domain)
    (before : List (Option RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((simulateQ (typedH cfg index exposed) (RegistrationNativeRawAdapter.adapter wire query)).run before).IsTotalQueryBound
      (coreCost qSign qKeygen qEncap caps (RegistrationNativeLedgerCaps.coreKind query)) := by
  let cfg := cfgAt configuration target ready prepared
  have transferred := FinitePartitionQueryBounds.weighted_bound RegistrationNativeRawAdapter.kind
    (coreCost qSign qKeygen qEncap caps)
    (fun kind => if RegistrationNativeLedgerCaps.coreKind query = kind then 1 else 0)
    (typedH cfg index exposed) (fun _ => True) (RegistrationNativeRawAdapter.adapter wire query)
    (fun kind => RegistrationNativeRawAdapter.query_bound wire query kind)
    (fun request state => by
      simpa only [IsQueryBoundP, IsTotalQueryBound, not_true_eq_false, false_or, ↓reduceIte] using
        typed_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
          registrationBound peerBound bytesBound packetsBound exposed index request state) before
  have costSum : (∑ kind : Fin 12, coreCost qSign qKeygen qEncap caps kind *
      (if RegistrationNativeLedgerCaps.coreKind query = kind then 1 else 0)) =
      coreCost qSign qKeygen qEncap caps (RegistrationNativeLedgerCaps.coreKind query) := by
    simp [mul_ite, eq_comm]
  rw [costSum] at transferred
  simpa only [IsQueryBoundP, IsTotalQueryBound, not_true_eq_false, false_or, ↓reduceIte] using transferred

/-- Every original low call retains the fixed parser, pre-tick exposure, result and per-call ordered observations. -/
theorem low_word_cost (index parsed : Nat)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((lowH cfg index parsed query).run before).IsTotalQueryBound
      (coreCost qSign qKeygen qEncap caps (RegistrationNativeLedgerCaps.coreKind
        (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery query))) := by
  let cfg := cfgAt configuration target ready prepared
  unfold lowH
  apply run_observed_cost _ _ _ before
  intro observed
  let exposed := RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed
    (n := n) (source := source) (KemSK := KemSK) cfg.selectedAccept (.inl (.inl (parsed, query)))
  cases query with
  | inl request =>
    cases request with
    | inl coin =>
      simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
        raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
          registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire (.inl coin) observed
    | inr command =>
      cases command with
      | create edPin mlPin keyId =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.create edPin mlPin keyId)))) observed
      | bundle owner =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.bundle owner)))) observed
      | accept raw =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.accept raw)))) observed
      | build handle application =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.build handle application)))) observed
      | finish owner raw =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.finish owner raw)))) observed
      | hmac key message =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.hmac key message)))) observed
      | hash bytes =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.hash bytes)))) observed
      | serverSend key plaintext =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.serverSend key plaintext)))) observed
      | serverRaw raw =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.serverRaw raw)))) observed
      | beaconSend owner plaintext =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.beaconSend owner plaintext)))) observed
      | beaconRaw owner raw =>
        simpa only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, RegistrationNativePlatformPublicAdapterInterface.nativeCore, simulateQ_spec_query] using
          raw_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
            registrationBound peerBound bytesBound packetsBound exposed index RegistrationNativeConcreteCodec.wire
            (RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery (.inl (.inr (.beaconRaw owner raw)))) observed
  | inr refused =>
    cases refused with
    | serverSend key bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery]
      erw [simulateQ_spec_query]
      exact typed_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
        registrationBound peerBound bytesBound packetsBound exposed index (.inr (.serverSend key bytes)) observed
    | beaconSend owner bytes oversized =>
      simp only [RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter, RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery]
      erw [simulateQ_spec_query]
      exact typed_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
        registrationBound peerBound bytesBound packetsBound exposed index (.inr (.beaconSend owner bytes)) observed

end TypedBudget
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coreCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coreCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_word_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_word_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.raw_word_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.raw_word_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_word_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_word_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.coreCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.createCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundleCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.acceptCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.buildCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finishCost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.recordOwnerCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_word_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.create_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.build_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_accept_observed_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.finish_observed_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.record_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.raw_word_cost includes [
  BeaconcryptCore.Computational.FinitePartitionQueryBounds.weighted_bound,
  BeaconcryptCore.Computational.RegistrationNativeRawAdapter.query_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_word_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_word_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.raw_word_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_word_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.run_observed_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.typed_word_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_word_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
