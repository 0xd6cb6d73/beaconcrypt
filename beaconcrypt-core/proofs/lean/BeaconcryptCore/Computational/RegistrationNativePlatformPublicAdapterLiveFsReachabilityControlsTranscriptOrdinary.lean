-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix
/-! Two frame facts for any ordinary public-adapter client run on the actual tagged control through the complete-ledger frontend of the record reachability fixture, from any ledger and native state. First, the complete ledger only grows: its public transcript is the starting transcript followed by further entries, so every first-occurrence lookup into the starting transcript is unchanged. Second, the Beacon roster keeps the immutable metadata (KEM handle and KEM public key) of every earlier owner at its index. Both facts hold for every adaptive client, including the warm-up sends of the fixture; they are bookkeeping, not freshness or secrecy claims. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativeRawAdapter (TypedSpec)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix (run_query roster_step roster_trans)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "runFrom" => RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.runFrom
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
attribute [local irreducible] RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime.implementation
  RegistrationNativePlatformSourceAccept.accept

/-- Every adaptive typed program on the actual tagged control keeps all earlier Beacon owners' immutable metadata at their indices. -/
theorem roster_typed (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (work : OracleComp TypedSpec A) (before : Native n) (previous : Unit)
    (result : (A × Native n) × Unit)
    (supported : result ∈ support (((simulateQ (implementation sharedTag hmac created owned) work).run before).run previous)) :
    RegistrationNativeOwnerRoster.Prefix before.beacons result.1.2.beacons := by
  induction work using OracleComp.inductionOn generalizing before previous result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      subst supported
      exact ⟨[], (List.append_nil _).symm⟩
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨⟨⟨reply, middle⟩, platform⟩, called, following⟩ := supported
      exact roster_trans _ _ _ (roster_step sharedTag hmac created owned query before middle previous platform reply called)
        (ih reply middle platform result following)

/-- Every ordinary client run through the complete-ledger frontend only appends to the public transcript and keeps all earlier Beacon owners' immutable metadata. -/
theorem ordinary_frame (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (ledger : Ledger) (work : OracleComp (Ordinary .P) A) (before : Native n) (previous : Unit)
    (result : ((A × Ledger) × Native n) × Unit)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds ledger work before previous)) :
    (∃ tail, result.1.1.2.ledger.transcript = ledger.ledger.transcript ++ tail) ∧
      RegistrationNativeOwnerRoster.Prefix before.beacons result.1.2.beacons := by
  induction work using OracleComp.inductionOn generalizing ledger before previous result with
  | pure value =>
      rw [RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptPrefix.run_pure, mem_support_pure_iff] at supported
      subst supported
      exact ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  | query_bind selected next ih =>
      rw [run_query] at supported
      simp only [mem_support_bind_iff] at supported
      obtain ⟨step, called, following⟩ := supported
      obtain ⟨⟨tail, appended⟩, kept⟩ := ih _ _ step.1.2 step.2 result following
      refine ⟨⟨[(⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore selected), step.1.1⟩ :
          RegistrationNativeInterface.Entry).erase] ++ tail, ?_⟩, roster_trans _ _ _ (roster_typed sharedTag hmac created owned _ before previous step called) kept⟩
      rw [appended]
      simp only [RegistrationNativeLedger.record, List.append_assoc]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary.roster_typed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary.roster_typed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary.ordinary_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsReachabilityControlsTranscriptOrdinary.ordinary_frame
