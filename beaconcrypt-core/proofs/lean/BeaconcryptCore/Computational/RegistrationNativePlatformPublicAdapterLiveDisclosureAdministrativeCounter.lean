-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAcceptControl
/-! Actual administrative source prefixes preserve the allocation counter while retaining all original World, token and platform effects. Only Build commits this counter in the fixed preparation schedule. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter
open BeaconcryptCore.Refinement
open RegistrationNativeExperiment (State)
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
private theorem world_control (work : StateT (PqxdhRecordLiftWorld.State n) ProbComp A)
    (before : State n KemSK source) (result : A × State n KemSK source)
    (supported : result ∈ support ((RegistrationNativeExperiment.world work).run before)) : result.2.server.control = before.server.control := by
  simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server, StateT.run,
    Functor.map_map, support_map] at supported
  obtain ⟨current, _reached, rfl⟩ := supported
  rfl

private theorem trusted_control (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain)
    (before : State n KemSK source) (result : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Range query × State n KemSK source)
    (supported : result ∈ support ((RegistrationNativeExperiment.trusted setup checks representation created source query).run before)) :
    result.2.server.control = before.server.control := by
  cases query with
  | inl effect => exact world_control _ before result supported
  | inr query =>
      simp only [RegistrationNativeExperiment.trusted, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
      obtain ⟨current, _reached, returned⟩ := supported
      cases returned
      rfl

private theorem trusted_program_control (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) A)
    (before : State n KemSK source) (result : A × State n KemSK source)
    (supported : result ∈ support ((simulateQ (RegistrationNativeExperiment.trusted setup checks representation created source) work).run before)) :
    result.2.server.control = before.server.control := by
  apply OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativeExperiment.trusted setup checks representation created source)
    (fun current => current.server.control = before.server.control)
    (fun query current prior next reached => (trusted_control setup checks representation created query current next reached).trans prior)
    work before rfl result supported

private theorem beacon_control (setup : Setup base KemSK) (checks : Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State A)
    (before : State n KemSK source) (result : A × State n KemSK source)
    (supported : result ∈ support ((RegistrationNativeExperiment.beacon setup checks representation created work).run before)) :
    result.2.server.control = before.server.control := by
  simp only [RegistrationNativeExperiment.beacon, StateT.run, mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨current, reached, returned⟩ := supported
  have pin := trusted_program_control setup checks representation created _ before current reached
  cases returned
  exact pin

private def Keeps (work : StateT (RegistrationNativeExperiment.State n KemSK source) (StateT P ProbComp) A) : Prop :=
  ∀ before previous result, result ∈ support ((work.run before).run previous) → result.1.2.server.control = before.server.control

private theorem program_keeps {I : Type} {spec : OracleSpec I}
    (implementation : QueryImpl spec (StateT (RegistrationNativeExperiment.State n KemSK source) (StateT P ProbComp)))
    (law : ∀ query, Keeps (implementation query)) (work : OracleComp spec A) : Keeps (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value =>
      intro before previous result supported
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      cases supported
      rfl
  | query_bind query next ih =>
      intro before previous result supported
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨middle, called, continued⟩ := supported
      exact (ih middle.1.1 middle.1.2 middle.2 result continued).trans (law query before previous middle called)

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

private theorem bundle_query (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain) :
    Keeps (RegistrationNativePlatformExperiment.bundleHandler coins setup checks representation created source writer query) := by
  cases query with
  | inl query =>
      intro before previous result supported
      exact trusted_control setup checks representation created query before result.1
        (RegistrationNativePlatformHashReceipt.native_support coins _ _ previous result.2 supported)
  | inr query =>
      intro before previous result supported
      simp only [RegistrationNativePlatformExperiment.bundleHandler, RegistrationNativePlatformExperiment.writer,
        StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
      obtain ⟨inner, _possible, same⟩ := supported
      cases same
      rfl

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let middle ← work before; next middle.1 middle.2) := rfl
private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem bundle (coins : QueryImpl unifSpec (StateT P ProbComp))
    (setup : Setup base KemSK) (checks : Checks) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)) (index : Nat) :
    Keeps (RegistrationNativePlatformExperiment.bundle (n := n) coins setup checks representation created source writer index) := by
  intro before previous result supported
  simp only [RegistrationNativePlatformExperiment.bundle, StateT.run, bind_apply, mem_support_bind_iff] at supported
  obtain ⟨middle, called, returned⟩ := supported
  simp only [pure_apply, support_pure, Set.mem_singleton_iff] at returned
  cases returned
  exact program_keeps _ (bundle_query coins setup checks representation created writer) _ before previous middle called

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
local notation "wire" => RegistrationNativeConcreteCodec.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "representation" => configuration.agreement.representation
local notation "typed" => RegistrationNativePlatformExtractedExperiment.handler (n := n) setup checks wire route representation
  created source credential configuration.keyView configuration.sealFailure
  (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
  configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
  (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
  (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every actual configured administrative callback preserves the allocation counter on every source outcome. -/
theorem query (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.Allowed query)
    (before : Native) (previous : P) (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    result.1.2.server.control = before.server.control := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at supported
  cases query with
  | inl coin =>
    exact world_control _ before result.1
      (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
  | inr command => cases command with
    | build handle payload | finish owner packet | serverSend handle payload | serverRaw packet | beaconSend owner payload | beaconRaw owner packet => exact allowed.elim
    | create edPin mlPin keyId =>
      exact beacon_control setup checks representation created _ before result.1
        (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
    | bundle owner => exact bundle coins setup checks representation created (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) owner before previous result supported
    | accept packet =>
      dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
      rw [StateT.run_bind, StateT.run_modify, pure_bind] at supported
      rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at supported
      obtain ⟨inner, called, rfl⟩ := supported
      exact RegistrationNativePlatformPublicAdapterLiveDisclosureAcceptControl.accept coins setup
        (RegistrationNativeWire.ledgerCodec canonical) checks configuration.reserveRegistration route source.verify representation created packet before.server previous inner called
    | hmac key message =>
      change result ∈ support (pure ((setup.hmac.eval key message, before), previous)) at supported
      rw [mem_support_pure_iff] at supported
      cases supported
      rfl
    | hash bytes =>
      exact world_control _ before result.1
        (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The complete adaptive source prefix keeps the allocation counter; no source-run or per-callback frame premise is supplied. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (allowed : work.AllQueriesSatisfy RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.Allowed)
    (before : Native) (previous : P) (result : (A × Native) × P)
    (supported : result ∈ support (((simulateQ typed work).run before).run previous)) :
    result.1.2.server.control = before.server.control := by
  induction work using OracleComp.inductionOn generalizing before previous result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    rfl
  | query_bind q next ih =>
    rw [allQueriesSatisfy_query_bind_iff] at allowed
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨middle, called, continued⟩ := supported
    exact (ih middle.1.1 (allowed.2 middle.1.1) middle.1.2 middle.2 result continued).trans
      (query setup configuration created credential q allowed.1 before previous middle called)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeCounter.program
