-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet
/-! Sending-counter ceilings through every actual native callback other than Build and Finish. Native record callbacks route a Beacon index to its real World owner and then run the guarded World callback (`LiveFsCeilingWorld.record`), so a Server or Beacon send raises the ceiling by at most one and a raw receive keeps it. Administrative and private-KEM callbacks (coin, create, bundle, accept, HMAC, hash) inherit the exact Server and every established World slot (`LineageOccupancy*`), so they keep every ceiling. The raw API parsing layer only refuses or forwards, so the raw cost equals the typed cost. Build and Finish, which install new kernels, are handled through the maintained source Carrier in a separate module. These are operational source facts, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld (WorldCeiling recordCost)
private theorem map_apply {m : Type → Type} [Monad m] [LawfulMonad m] {S X Y : Type}
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before :=
  StateT.run_map f work before
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)

private theorem world (ceiling raised : Nat) (work : RegistrationNativePlatformOrdinaryWorld.M n P A)
    (keeps : ∀ before after previous next reply,
      WorldCeiling ceiling before →
      ((reply, after), next) ∈ support ((work.run before).run previous) →
      WorldCeiling raised after)
    (before after : Native) (previous next : P) (reply : A)
    (invariant : WorldCeiling ceiling before.server.world.world.1)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.world work).run before).run previous)) :
    WorldCeiling raised after.server.world.world.1 := by
  simp only [StateT.run, RegistrationNativePlatformOrdinaryExperiment.world, map_apply] at supported
  change ((reply, after), next) ∈ support
    ((fun result => ((result.1.1, RegistrationNativePlatformOrdinaryExperiment.replaceWorld before result.1.2), result.2)) <$>
      ((work.run before.server.world.world.1).run previous)) at supported
  rw [support_map] at supported
  obtain ⟨performed, actual, same⟩ := supported
  have equal : after = RegistrationNativePlatformOrdinaryExperiment.replaceWorld before performed.1.2 :=
    (congrArg (fun result => result.1.2) same).symm
  rw [equal]
  exact keeps _ _ _ _ _ invariant actual

/-- One actual native record callback raises the World ceiling by at most its cost; an absent Beacon index is a no-op. -/
theorem record (wire : RegistrationNativeWire.Wire) (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery) (ceiling : Nat)
    (before after : Native) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : WorldCeiling ceiling before.server.world.world.1)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryExperiment.record setup wire reserve route query source).run before).run previous)) :
    WorldCeiling (ceiling + recordCost query) after.server.world.world.1 := by
  have actual (selected : PqxdhRecordLiftInterface.RecordQuery) (cost : recordCost selected = recordCost query)
      (value : (PqxdhRecordLiftInterface.RecordSpec .O).Range selected)
      (called : ((value, after), next) ∈ support
        (((RegistrationNativePlatformOrdinaryExperiment.world
          (RegistrationNativePlatformOrdinaryWorld.guarded setup (RegistrationNativeWire.ledgerCodec wire)
            reserve route (.inr (.inr selected)))).run before).run previous)) :
      WorldCeiling (ceiling + recordCost query) after.server.world.world.1 := by
    rw [← cost]
    exact world ceiling _ _
      (fun first last prior later returned held step =>
        RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.record setup
          (RegistrationNativeWire.ledgerCodec wire) reserve route selected ceiling
          first last prior later returned held step) before after previous next value invariant called
  cases query with
  | inl selected => exact actual (.inl selected) rfl reply supported
  | inr selected =>
    rcases selected with ⟨owner, selected⟩
    cases selected with
    | inl plaintext =>
      cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        change ((reply, after), next) ∈ support (pure ((none, before), previous) : ProbComp _) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ (Nat.le_add_right _ _) _ invariant
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        exact actual (.inr (selected.worldOwner, .inl plaintext)) rfl reply supported
    | inr raw =>
      cases found : before.beacons[owner]? with
      | none =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        change ((reply, after), next) ∈ support (pure ((.None, before), previous) : ProbComp _) at supported
        rw [mem_support_pure_iff] at supported
        cases supported
        exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ (Nat.le_add_right _ _) _ invariant
      | some selected =>
        simp only [RegistrationNativePlatformOrdinaryExperiment.record, StateT.run, found] at supported
        exact actual (.inr (selected.worldOwner, .inr raw)) rfl reply supported

private theorem native_effect (ceiling : Nat) (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (quiet : match query with | .inr request => RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.Quiet request | _ => True)
    (before : Native) (result : (PqxdhRecordLiftInterface.EnvEffects n).Range query × Native)
    (invariant : WorldCeiling ceiling before.server.world.world.1)
    (supported : result ∈ support ((RegistrationNativeExperiment.world (PqxdhRecordLiftWorld.effects query)).run before)) :
    WorldCeiling ceiling result.2.server.world.world.1 := by
  simp only [RegistrationNativeExperiment.world, RegistrationNativeExperiment.server,
    StateT.run, Functor.map_map, support_map] at supported
  obtain ⟨inner, called, rfl⟩ := supported
  exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.inherited ceiling before.server.world.world.1 inner.2
    (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyWorld.effects before.server.world.world.1
      query quiet before.server.world.world.1 inner
      (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) called) invariant

/-- The ceiling cost of one typed native callback: one for a Server or Beacon send, zero otherwise. -/
def typedCost : RegistrationNativeRawAdapter.TypedSpec.Domain → Nat
  | .inr (.serverSend _ _) | .inr (.beaconSend _ _) => 1
  | _ => 0

/-- The ceiling cost of one raw native callback: one for a Server or Beacon send, zero otherwise. -/
def rawCost : RegistrationNativeInterface.Spec.Domain → Nat
  | .inr (.serverSend _ _) | .inr (.beaconSend _ _) => 1
  | _ => 0

private theorem form_cost (wire : RegistrationNativeWire.Wire) (query : RegistrationNativeInterface.Spec.Domain) :
    match RegistrationNativePlatformPublicAdapterTypedAuditRaw.form wire query with
    | .pure _ => True
    | .query selected _ => typedCost selected = rawCost query := by
  cases query with
  | inl coin => rfl
  | inr command => cases command with
    | create edPin mlPin keyId =>
      cases edParsed : PqxdhDeploymentInterface.parsePin edPin <;> cases mlParsed : RegistrationNativeWire.parseMldsaPin mlPin <;>
        simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, edParsed, mlParsed, typedCost, rawCost]
    | accept bytes =>
      cases parsed : RegistrationNativeWire.readInit wire bytes <;>
        simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, parsed, typedCost, rawCost]
    | _ => rfl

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
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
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
/-- Every current typed callback other than Build and Finish raises the World ceiling by at most its cost on every actual outcome. -/
theorem typed_step (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.Quiet query) (ceiling : Nat)
    (before : Native) (previous : P) (result : (RegistrationNativeRawAdapter.TypedSpec.Range query × Native) × P)
    (invariant : WorldCeiling ceiling before.server.world.world.1)
    (supported : result ∈ support (((typed query).run before).run previous)) :
    WorldCeiling (ceiling + typedCost query) result.1.2.server.world.world.1 := by
  rw [RegistrationNativePlatformExtractedExperiment.handler_source (n := n) setup checks wire route representation created source credential
    configuration.keyView configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
    configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
    (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
    configuration.sealLength configuration.openLength configuration.converted configuration.edFunctional] at supported
  cases query with
  | inl coin =>
    exact native_effect ceiling (.inl coin) trivial before result.1 invariant
      (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
  | inr command => cases command with
    | build handle payload | finish owner packet => exact quiet.elim
    | create edPin mlPin keyId =>
      have original := RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.inherited ceiling before.server.world.world.1
        result.1.2.server.world.world.1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancy.create setup checks representation created before.server.world.world.1
          edPin mlPin keyId before result.1
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) original) invariant
    | bundle owner =>
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.inherited ceiling before.server.world.world.1
        result.1.2.server.world.world.1
        (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageOccupancyBundle.bundle coins setup checks representation created
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) before.server.world.world.1 owner before previous result
          (RegistrationNativePlatformPublicAdapterLiveDisclosureLineageAdministrativeCoverage.inherited_refl _) supported) invariant
    | accept packet =>
      dsimp only [RegistrationNativePlatformOrdinaryExperiment.handler, RegistrationNativePlatformExperiment.handler] at supported
      rw [StateT.run_bind, StateT.run_modify, pure_bind] at supported
      rw [AdapterPublicServerSourceLens.server_run, StateT.run_map, support_map] at supported
      obtain ⟨inner, called, rfl⟩ := supported
      exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.inherited ceiling before.server.world.world.1
        inner.1.2.world.world.1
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
      exact native_effect ceiling (.inr (.hash bytes)) trivial before result.1 invariant
        (RegistrationNativePlatformHashReceipt.native_support coins _ result.1 previous result.2 supported)
    | serverSend key bytes =>
      exact record setup wire configuration.reserveFrame route (.inl (.inl (bytes, key))) ceiling
        before result.1.2 previous result.2 result.1.1 invariant supported
    | serverRaw bytes =>
      exact record setup wire configuration.reserveFrame route (.inl (.inr bytes)) ceiling
        before result.1.2 previous result.2 result.1.1 invariant supported
    | beaconSend owner bytes =>
      exact record setup wire configuration.reserveFrame route (.inr (owner, .inl bytes)) ceiling
        before result.1.2 previous result.2 result.1.1 invariant supported
    | beaconRaw owner bytes =>
      exact record setup wire configuration.reserveFrame route (.inr (owner, .inr bytes)) ceiling
        before result.1.2 previous result.2 result.1.1 invariant supported

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual raw parsing, refusal and typed-result projection raise the World ceiling by at most the raw cost, including malformed pins and rejected Init bytes. -/
theorem raw_step (query : RegistrationNativeInterface.Spec.Domain)
    (quiet : RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.RawQuiet query) (ceiling : Nat)
    (before : Native) (previous : P) (result : (RegistrationNativeInterface.Spec.Range query × Native) × P)
    (invariant : WorldCeiling ceiling before.server.world.world.1)
    (supported : result ∈ support
      (((RegistrationNativePlatformPublicAdapterDispatcherCore.native configuration created credential query).run before).run previous)) :
    WorldCeiling (ceiling + rawCost query) result.1.2.server.world.world.1 := by
  have costed := form_cost wire query
  change result ∈ support (((simulateQ typed (RegistrationNativeRawAdapter.adapter wire query)).run before).run previous) at supported
  rw [←RegistrationNativePlatformPublicAdapterTypedAuditRaw.form_source wire query] at supported
  cases chosen : RegistrationNativePlatformPublicAdapterTypedAuditRaw.form wire query with
  | pure value =>
    simp only [chosen, RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.program,
      simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
    cases supported
    exact RegistrationNativePlatformPublicAdapterLiveFsCeilingWorld.mono _ _ (Nat.le_add_right _ _) _ invariant
  | query selected observe =>
    have permitted : RegistrationNativePlatformPublicAdapterLiveDisclosureBirthFloorQuiet.Quiet selected := by
      cases query with
      | inl coin => simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.query.injEq] at chosen; obtain ⟨rfl, _⟩ := chosen; trivial
      | inr command => cases command with
        | build handle payload | finish owner bytes => exact quiet.elim
        | create edPin mlPin keyId =>
          cases edParsed : PqxdhDeploymentInterface.parsePin edPin <;> cases mlParsed : RegistrationNativeWire.parseMldsaPin mlPin <;>
            simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, edParsed, mlParsed, reduceCtorEq] at chosen
          simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.query.injEq] at chosen
          obtain ⟨rfl, _⟩ := chosen
          trivial
        | accept bytes =>
          cases parsed : RegistrationNativeWire.readInit wire bytes <;>
            simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, parsed, reduceCtorEq] at chosen
          simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.query.injEq] at chosen
          obtain ⟨rfl, _⟩ := chosen
          trivial
        | _ =>
          simp only [RegistrationNativePlatformPublicAdapterTypedAuditRaw.form, RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.query.injEq] at chosen
          obtain ⟨rfl, _⟩ := chosen
          trivial
    simp only [chosen] at costed
    simp only [chosen, RegistrationNativePlatformPublicAdapterTypedAuditRaw.Form.program,
      simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map] at supported
    obtain ⟨inner, called, rfl⟩ := supported
    rw [← costed]
    exact typed_step setup configuration created credential selected permitted ceiling before previous inner invariant called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.record

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.typedCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.typedCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.rawCost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.rawCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.typed_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.typed_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.raw_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCeilingNative.raw_step
