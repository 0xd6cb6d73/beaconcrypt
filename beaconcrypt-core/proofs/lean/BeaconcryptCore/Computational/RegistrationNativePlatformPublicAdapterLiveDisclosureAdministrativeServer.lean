-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative
/-! Actual source administrative prefixes preserve the entire Server record store, including all absent peer entries. Crypto, source publication, replay/session changes and native/platform poststates remain literal. This excludes record/Build/Finish operations whose intended role is to change installed streams. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld (Inherited)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)

private theorem native_effect (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (quiet : match query with | .inr request => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet request | _ => True)
    (before : Native) (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × Native)
    (supported : result ∈ support ((RegistrationNativeExperiment.world (PqxdhRecordLiftWorld.effects query)).run before)) :
    result.2.server.world.world.1.server = before.server.world.world.1.server := by
  simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server, StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.server.world.world.1 query quiet
    before.server.world.world.1 inner ⟨rfl, fun _ _ _ present => present⟩ called).1

def Allowed : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inl _ | .inr (.create _ _ _) | .inr (.bundle _) | .inr (.accept _) | .inr (.hmac _ _) | .inr (.hash _) => True
  | _ => False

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
/-- Every actual configured administrative callback preserves the complete Server store on every source outcome. -/
theorem query (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (allowed : Allowed query)
    (before : Native) (previous : P) (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    result.1.2.server.world.world.1.server = before.server.world.world.1.server := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at supported
  cases query with
  | inl coin =>
    exact native_effect (.inl coin) trivial before result.1
      (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
  | inr command => cases command with
    | build handle payload | finish owner packet | serverSend handle payload | serverRaw packet | beaconSend owner payload | beaconRaw owner packet => exact allowed.elim
    | create edPin mlPin keyId =>
      have original := RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported
      exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy.create setup checks representation created before.server.world.world.1
        edPin mlPin keyId before result.1 ⟨rfl, fun _ _ _ present => present⟩ original).1
    | bundle owner =>
      exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle.bundle coins setup checks representation created
        (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) before.server.world.world.1 owner before previous result
        ⟨rfl, fun _ _ _ present => present⟩ supported).1
    | accept packet =>
      dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
      rw [StateT.run_bind, StateT.run_modify, pure_bind] at supported
      rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at supported
      obtain ⟨inner, called, rfl⟩ := supported
      exact (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.accept setup
        (RegistrationNativeWire.ledgerCodec canonical) route before.server.world.world.1 coins checks configuration.reserveRegistration
        source.verify representation created packet before.server previous inner ⟨rfl, fun _ _ _ present => present⟩ called).1
    | hmac key message =>
      change result ∈ support (pure ((setup.hmac.eval key message, before), previous)) at supported
      rw [mem_support_pure_iff] at supported
      cases supported
      rfl
    | hash bytes =>
      exact native_effect (.inr (.hash bytes)) trivial before result.1
        (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The complete adaptive source prefix keeps every Server peer entry; no source-run or per-callback frame premise is supplied. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (allowed : work.AllQueriesSatisfy Allowed)
    (before : Native) (previous : P) (result : (A × Native) × P)
    (supported : result ∈ support (((simulateQ typed work).run before).run previous)) :
    result.1.2.server.world.world.1.server = before.server.world.world.1.server := by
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

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureAdministrativeServer.program
