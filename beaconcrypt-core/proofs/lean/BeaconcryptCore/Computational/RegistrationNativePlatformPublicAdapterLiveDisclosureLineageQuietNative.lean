-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterConfiguration
import BeaconcryptCore.Computational.RegistrationNativePlatformExtractedExperiment
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTypedAuditRaw
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterDispatcherCore
/-! Every current typed callback outside Build and Finish preserves actual recorded-root coverage and all root-relative positions. Administrative callbacks inherit exact established slots; ordinary records use their actual dynamic source World. Source correspondence is derived from the configured primitive contracts internally. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageRecorded (RecordedWorld origins)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld (Inherited)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "Shadow" => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.State
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (shadow : Shadow)

/-- Exact established-slot inheritance preserves both real recorded-root coverage and the whole prior positions. -/
theorem inherited (before after : PqxdhRecordLiftWorld.State n)
    (kept : Inherited before after) (invariant : RecordedWorld setup shadow before) :
    RecordedWorld setup shadow after := by
  constructor
  · exact RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.covered _ _ before after kept invariant.1
  · constructor
    · intro server found
      rw [kept.1] at found
      exact invariant.2.1 server found
    · intro owner shell kernel found
      exact invariant.2.2 owner shell kernel (kept.2 owner shell kernel found)

private theorem native_effect (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (quiet : match query with | .inr request => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet request | _ => True)
    (before : Native) (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × Native)
    (invariant : RecordedWorld setup shadow before.server.world.world.1)
    (supported : result ∈ support ((RegistrationNativeExperiment.world (PqxdhRecordLiftWorld.effects query)).run before)) :
    RecordedWorld setup shadow result.2.server.world.world.1 := by
  simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact inherited setup shadow before.server.world.world.1 inner.2
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.server.world.world.1
      query quiet before.server.world.world.1 inner
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) called) invariant

private theorem record (wire : RegistrationNativeWire.Wire)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (before : Native) (previous : P)
    (result : ((PqxdhRecordLiftInterface.RecordSpec .O).Range query × Native) × P)
    (invariant : RecordedWorld setup shadow before.server.world.world.1)
    (supported : result ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route query source).run before).run previous)) :
    RecordedWorld setup shadow result.1.2.server.world.world.1 :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageNative.record setup wire reserve _ _ route query
      before result.1.2 previous result.2 result.1.1 invariant.1 supported,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLineageNative.record setup wire reserve _ _ route query
      before result.1.2 previous result.2 result.1.1 invariant.2 supported⟩

def Quiet : RegistrationNativeRawAdapter.TypedSpec.Domain → Prop
  | .inr (.build _ _) | .inr (.finish _ _) => False
  | _ => True

def RawQuiet : RegistrationNativeInterface.Spec.Domain → Prop
  | .inr (.build _ _) | .inr (.finish _ _) => False
  | _ => True

private theorem form_quiet (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : RawQuiet query) :
    match RegistrationNativePlatformPublicAdapterTypedAuditRaw.form wire query with
    | .pure _ => True
    | .query selected _ => Quiet selected := by
  cases query with
  | inl coin => trivial
  | inr command => cases command with
    | build handle payload | finish owner bytes => exact quiet.elim
    | create edPin mlPin keyId =>
      cases edParsed : PqxdhDeploymentInterface.parsePin edPin <;> cases mlParsed : RegistrationNativeWire.parseMldsaPin mlPin <;>
        simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, edParsed, mlParsed, Quiet]
    | accept bytes =>
      cases parsed : RegistrationNativeWire.readInit wire bytes <;>
        simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, parsed, Quiet]
    | _ => trivial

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
/-- All current actual typed non-install callbacks preserve the same recorded-root inventory and positions on every actual outcome. -/
theorem typed_step (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (quiet : Quiet query)
    (before : Native) (previous : P) (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (invariant : RecordedWorld setup shadow before.server.world.world.1)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    RecordedWorld setup shadow result.1.2.server.world.world.1 := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at supported
  cases query with
  | inl coin =>
    exact native_effect setup shadow (.inl coin) trivial before result.1 invariant
      (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
  | inr command => cases command with
    | build handle payload | finish owner packet => exact quiet.elim
    | create edPin mlPin keyId =>
      have original := RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported
      exact inherited setup shadow before.server.world.world.1 result.1.2.server.world.world.1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy.create setup checks representation created before.server.world.world.1
          edPin mlPin keyId before result.1
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) original) invariant
    | bundle owner =>
      exact inherited setup shadow before.server.world.world.1 result.1.2.server.world.world.1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle.bundle coins setup checks representation created
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) before.server.world.world.1 owner before previous result
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) supported) invariant
    | accept packet =>
      dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
      rw [StateT.run_bind, StateT.run_modify, pure_bind] at supported
      rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at supported
      obtain ⟨inner, called, rfl⟩ := supported
      exact inherited setup shadow before.server.world.world.1 inner.1.2.world.world.1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyAccept.accept setup
          (RegistrationNativeWire.ledgerCodec canonical) route before.server.world.world.1 coins checks
          configuration.reserveRegistration source.verify representation created packet before.server previous inner
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) called) invariant
    | hmac key message =>
      change result ∈ support (pure ((setup.hmac.eval key message, before), previous)) at supported
      rw [mem_support_pure_iff] at supported
      cases supported
      exact invariant
    | hash bytes =>
      exact native_effect setup shadow (.inr (.hash bytes)) trivial before result.1 invariant
        (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
    | serverSend key bytes => exact record setup shadow wire configuration.reserveFrame route (.inl (.inl (bytes, key))) before previous result invariant supported
    | serverRaw bytes => exact record setup shadow wire configuration.reserveFrame route (.inl (.inr bytes)) before previous result invariant supported
    | beaconSend owner bytes => exact record setup shadow wire configuration.reserveFrame route (.inr (owner, .inl bytes)) before previous result invariant supported
    | beaconRaw owner bytes => exact record setup shadow wire configuration.reserveFrame route (.inr (owner, .inr bytes)) before previous result invariant supported

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual raw parse/refusal and typed-result projection preserve recorded roots internally, including malformed constructor pins and rejected Init bytes. -/
theorem raw_step (query : RegistrationNativeInterface.Spec.Domain) (quiet : RawQuiet query)
    (before : Native) (previous : P) (result : (RegistrationNativeInterface.Spec.Range query × Native) × P)
    (invariant : RecordedWorld setup shadow before.server.world.world.1)
    (supported : result ∈ support
      (((RegistrationNativePlatformPublicAdapterDispatcherCore.native configuration created credential query).run before).run previous)) :
    RecordedWorld setup shadow result.1.2.server.world.world.1 := by
  have permitted := form_quiet wire query quiet
  change result ∈ support (((simulateQ typed (RegistrationNativeRawAdapter.adapter wire query)).run before).run previous) at supported
  rw [←RegistrationNativePlatformPublicAdapterTypedAuditRaw.form_source wire query] at supported
  cases chosen : RegistrationNativePlatformPublicAdapterTypedAuditRaw.form wire query with
  | pure value =>
    simp only [chosen, RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.program,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact invariant
  | query selected observe =>
    simp only [chosen] at permitted
    simp only [chosen, RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.program,
      simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
    obtain ⟨inner, called, rfl⟩ := supported
    exact typed_step setup shadow configuration created credential selected permitted before previous inner invariant called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.inherited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.inherited

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.raw_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageQuietNative.raw_step
