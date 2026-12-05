-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal
/-! The actual typed audit is an internally valid chronological path from its original native/platform state. Every supported current callback extends that path with its exact source query, reply and both full states; this invariant cannot be supplied by a fake journal entry. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyFrame (Extension introduced)
open RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyAdapter (rawIntroduced)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)





local notation "Native" => RegistrationNativeExperiment.State n KemSK source
local notation "AuditState" => RegistrationNativePlatformPublicAdapterAuditLowModel.State n KemSK P source
local notation "actual" => RegistrationNativePlatformPublicAdapterAuditModel.typed configuration created credential
local notation "failure" => RegistrationNativePlatformPublicAdapterAuditModel.failure credential
attribute [local irreducible] RegistrationNativePlatformPublicAdapterAuditModel.typed

def Invariant (current : AuditState) : Prop :=
  ∃ initial : Native × P, RegistrationNativeStageTrace.Path actual initial current.2.calls current.1

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The actual empty audit is a path on its exact original source native/platform state. -/
theorem initial (before : Native × P) : Invariant configuration created credential (before, RegistrationNativePlatformPublicAdapterTypedAudit.empty) :=
  ⟨before, .nil before⟩

omit [PublicWrapperPlatform.CryptoOperations] in
/-- A literal actual typed audit entry extends its same chronological path and retains the entire supported source reply and poststate. -/
theorem typed_query (query : RegistrationNativeRawAdapter.TypedSpec.Domain) (before : AuditState)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range query × AuditState)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterTypedAudit.handler actual failure query).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterTypedAudit.handler, StateT.run, support_map] at supported
  obtain ⟨actualResult, called, same⟩ := supported
  cases same
  obtain ⟨first, reached⟩ := prior
  exact ⟨first, reached.append (.cons ⟨query, before.1, actualResult.1, actualResult.2⟩ called [] actualResult.2 (.nil actualResult.2))⟩

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every adaptive actual typed program retains its complete original source audit path. -/
theorem typed_program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : AuditState)
    (result : A × AuditState) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterTypedAudit.handler actual failure) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun query current maintained next called => typed_query configuration created credential query current next maintained called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Actual raw parsing forwards only its real typed calls into the same retained source audit path. -/
theorem raw_program (work : OracleComp RegistrationNativeInterface.Spec A) (before : AuditState)
    (result : A × AuditState) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterAuditModel.raw configuration created credential) work).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterAuditModel.raw] at supported
  rw [RegistrationNativeRawAdapter.program_native] at supported
  exact typed_program configuration created credential _ before result prior supported

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every actual original low callback preserves the source audit path, including malformed/refused commands and all native results. -/
theorem low_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : AuditState)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × AuditState)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterAuditLowModel.model configuration created credential query).run before)) :
    Invariant configuration created credential result.2 := by
  unfold RegistrationNativePlatformPublicAdapterAuditLowModel.model at supported
  rw [QueryImpl.apply_compose] at supported
  exact raw_program configuration created credential _ before result prior supported

local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential

/-- The maintained actual SDK/source callback derives its same audit path internally, retaining the original sampled packet, complete public objects and private logs. -/
theorem logged_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (prior : Invariant configuration created credential before.1.1)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) :
    Invariant configuration created credential after.1.1 := by
  have erased := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simp only [simulateQ_spec_query] at erased
  have sdk : (reply, after.1) ∈ support
      ((RegistrationNativePlatformExtractedSdkPublic.handler Private model calls query).run before.1) := by
    rw [← erased, support_map]
    exact ⟨(reply, after), supported, rfl⟩
  have audit : (reply, after.1.1) ∈ support ((model query).run before.1.1) := by
    have law := RegistrationNativePlatformExtractedSdkPublic.query Private model calls query before.1
    simp only [RegistrationNativePlatformExtractedSdkPublic.project] at law
    rw [← law, support_map]
    exact ⟨(reply, after.1), sdk, rfl⟩
  exact low_query configuration created credential query before.1.1 (reply, after.1.1) prior audit

omit [PublicWrapperPlatform.CryptoOperations] in
/-- The internally retained typed path carries every immutable original owner field through all later source callbacks. -/
theorem path_prefix {before after : Native × P}
    {traceCalls : List (RegistrationNativeStageTrace.Call RegistrationNativeRawAdapter.TypedSpec (Native × P))}
    (path : RegistrationNativeStageTrace.Path actual before traceCalls after) :
    RegistrationNativeOwnerRoster.Prefix before.1.beacons after.1.beacons := by
  induction path with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons call called rest last following ih =>
    have first := RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_prefix configuration created credential
      call.query call.before call.reply call.after called
    obtain ⟨leading, earlier⟩ := first
    obtain ⟨trailing, later⟩ := ih
    exact ⟨leading ++ trailing, by rw [later, earlier, List.append_assoc]⟩

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every successful bundle retained in the actual audit names the same current source owner identity/prekey, including matching owners created after an earlier Accept. -/
theorem bundle (current : AuditState) (valid : Invariant configuration created credential current)
    (index : Nat) (bytes : Pqxdh.Bytes) (before after : Native × P)
    (member : (⟨.inr (.bundle index), before, .ok (some bytes), after⟩ :
      RegistrationNativeStageTrace.Call RegistrationNativeRawAdapter.TypedSpec (Native × P)) ∈ current.2.calls) :
    ∃ owner packet, current.1.1.beacons[index]? = some owner ∧
      RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire bytes = some packet ∧
      (PqxdhRefinement.absBytes packet.pre_key).drop 64 = PqxdhEd25519EufCma.prekeyMessage (PqxdhPhase2InputBytes.word owner.prekeyPublic) ∧
      PqxdhEd25519EufCma.parseIdentity (PqxdhRefinement.absBytes packet.identity_key) = some (setup.joint.publicKeys owner.identitySeed).ed25519 := by
  obtain ⟨initial, path⟩ := valid
  obtain ⟨leading, trailing, _split, _earlier, called, later⟩ := path.member _ member
  obtain ⟨old, packet, found, decoded, prekey, identity⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureSourcePublicationLocal.typed_bundle configuration created credential index before after bytes called
  have prefixOwners := path_prefix configuration created credential
    (RegistrationNativeStageTrace.Path.cons _ called trailing current.1 later)
  obtain ⟨owner, ownerAt, same⟩ := RegistrationNativeOwnerRoster.lookup before.1.beacons current.1.1.beacons prefixOwners index old found
  have samePrekey : owner.prekeyPublic = old.prekeyPublic := congrArg (fun owner => owner.prekeyPublic) same
  have sameIdentity : owner.identitySeed = old.identitySeed := congrArg (fun owner => owner.identitySeed) same
  exact ⟨owner, packet, ownerAt, decoded, by simpa only [samePrekey] using prekey, by simpa only [sameIdentity] using identity⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.initial
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.typed_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.typed_query
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.typed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.typed_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.raw_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.raw_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.low_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.low_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.logged_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.logged_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.path_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.path_prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath.bundle
