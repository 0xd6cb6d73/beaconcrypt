-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkLedger

/-! The actual saved ledger is evaluated through lowG and the source-runtime Word at the same complete core/Word. All local weighted premises are supplied by concrete query laws. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VSpec lowG ledgerLowG ledgerG)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error : Type}
variable {base : OracleSpec I}

/-- Weighted full two-state evaluation preserves both changing states and dependent replies. -/
theorem stacked_weighted_total {Kind ι κ ρ A Core Word : Type} [Fintype Kind] [DecidableEq Kind]
    {spec : OracleSpec ι} {middle : OracleSpec κ} {target : OracleSpec ρ}
    (classify : spec.Domain → Kind) (cost budget : Kind → Nat)
    (outer : QueryImpl spec (StateT Core (OracleComp middle)))
    (inner : QueryImpl middle (StateT Word (OracleComp target)))
    (work : OracleComp spec A)
    (bounded : ∀ kind, work.IsQueryBoundP (fun query => classify query = kind) (budget kind))
    (step : ∀ query before, ((stack outer inner query).run before).IsTotalQueryBound (cost (classify query)))
    (core : Core) (word : Word) :
    ((simulateQ inner ((simulateQ outer work).run core)).run word).IsTotalQueryBound
      (∑ kind, cost kind * budget kind) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
    weighted_total classify cost budget (stack outer inner) work bounded step (core, word)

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

/-- The actual one-view/one-low callback has the concrete low command allowance at every state. -/
theorem low_client_cost (index : Nat) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (core : StateG Handle source KemSK) (word : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      ((lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope query).run core)).run word).IsTotalQueryBound
      (coreCost qSign qKeygen qEncap caps (lowKind query)) := by
  change ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
    ((VSpec Handle (List (Option Handle)) source KemSK).query .view >>= fun view =>
      (VSpec Handle (List (Option Handle)) source KemSK).query (.low view.parsed query) >>= fun result =>
        pure (result.1, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope query result.1 result.2 view core))).run word).IsTotalQueryBound _
  erw [OracleComp.run_simulateQ_query_bind]
  rw [← Nat.zero_add (coreCost qSign qKeygen qEncap caps (lowKind query))]
  apply isTotalQueryBound_bind (n₁ := 0) (n₂ := coreCost qSign qKeygen qEncap caps (lowKind query))
  · exact view_query_cost configuration target ready prepared index word
  · intro viewed
    erw [OracleComp.run_simulateQ_query_bind]
    apply isTotalQueryBound_bind (n₁ := coreCost qSign qKeygen qEncap caps (lowKind query)) (n₂ := 0)
    · simpa only [wordH, cfgAt_initialized, lowKind, OracleSpec.Range, VSpec] using
        low_word_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
          registrationBound peerBound bytesBound packetsBound index viewed.1.parsed query viewed.2
    · intro result
      simp only [simulateQ_pure, StateT.run_pure]
      trivial

/-- The flattened low callback keeps the complete private core and Word at the same allowance. -/
theorem flat_low_cost (index : Nat) (scope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : StateG Handle source KemSK × StateH n source P KemSK) :
    ((stack (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last scope)
      (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target) query).run before).IsTotalQueryBound
      (coreCost qSign qKeygen qEncap caps (lowKind query)) := by
  rcases before with ⟨core, word⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using
    low_client_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
      registrationBound peerBound bytesBound packetsBound index scope query core word

/-- The literal saved ledger and its final private commit preserve the public per-class work bound. -/
theorem ledger_client_cost (index : Nat) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (qGenerate : Nat) (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (core : StateG Handle source KemSK) (word : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      ((ledgerLowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
        ready.initial.public.serverKeyId bounds query).run core)).run word).IsTotalQueryBound
      (classCost bounds budget qGenerate qSign qKeygen qEncap caps
        (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query))) := by
  have evaluated := stacked_weighted_total lowKind (coreCost qSign qKeygen qEncap caps)
    (fun kind => PqxdhDeploymentCompileSecrecy.wrapCost bounds kind
      (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery query)))
    (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
      (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query core))
    (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
    (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
      (RegistrationNativeWire.ledgerCodec
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) ready.initial.public.serverKeyId bounds .P) query).run core.ledger)
    (fun kind => original_ledger_classes _ _ _ _ query core.ledger kind)
    (fun request before => flat_low_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing
      keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound index _ request before)
    core word
  change ((simulateQ
    (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
    (((simulateQ
      (lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last
        (RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG query core))
      (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler setup.source.crypto
        (RegistrationNativeWire.ledgerCodec
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        ready.initial.public.serverKeyId bounds .P) query).run core.ledger)).run core) >>= fun result =>
      pure (result.1.1, { result.2 with ledger := result.1.2 }))).run word).IsTotalQueryBound _
  rw [bind_pure_comp, simulateQ_map, StateT.run_map]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff, classCost] using evaluated

/-- Public-query and read costs at the exact source runtime; every complete entering state is covered. -/
theorem query_cost (index : Nat) (bounds : PqxdhDeploymentInterface.FreshBounds) (qGenerate : Nat)
    (query : (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec (source := source) (KemSK := KemSK) .P).Domain)
    (before : StateG Handle source KemSK × StateH n source P KemSK) :
    ((stack (ledgerG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last setup.source.crypto
      ready.initial.public.serverKeyId bounds (some target.2.val))
      (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target) query).run before).IsTotalQueryBound
      (match query with
       | .inl publicQuery => classCost bounds budget qGenerate qSign qKeygen qEncap caps
           (RegistrationNativeInterface.queryClass (RegistrationNativePlatformPublicAdapterInterface.nativeQuery publicQuery))
       | .inr _ => readCost) := by
  cases query with
  | inl publicQuery =>
    rcases before with ⟨core, word⟩
    rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
    simpa only [ledgerG, IsTotalQueryBound, isQueryBound_map_iff] using
      ledger_client_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound encapBound functional
        registrationBound peerBound bytesBound packetsBound index bounds qGenerate publicQuery core word
  | inr request =>
    exact ledger_read_cost configuration target ready prepared index bounds request before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.stacked_weighted_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.stacked_weighted_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_client_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_client_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.flat_low_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.flat_low_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_client_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_client_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.query_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.stacked_weighted_total includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_total,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_client_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.view_query_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_word_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.flat_low_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.low_client_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_client_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.original_ledger_classes,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.stacked_weighted_total,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.flat_low_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.query_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_client_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.ledger_read_cost]
