-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
/-! The actual typed Server Accept and Build callbacks preserve the complete local Beacon owner table on every outcome. Their source World, replay/session and platform effects remain literal. This lets the real Bundle InitSent capability survive until Finish without assuming a phase or owner equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion (completion)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveRegistration reservePeer reserveFrame reservePackets erased)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
private theorem server_run {A B : Type} {mlSource : RegistrationNativeMldsa.Source}
    (observe : A → B) (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT Unit ProbComp) A)
    (before : RegistrationNativeExperiment.State n Unit mlSource) (previous : Unit) :
    (((do let value ← RegistrationNativePlatformExperiment.server work; pure (observe value)) :
      StateT (RegistrationNativeExperiment.State n Unit mlSource) (StateT Unit ProbComp) B).run before).run previous =
      (fun value => ((observe value.1.1, {before with server := value.1.2}), value.2)) <$>
        ((work.run before.server).run previous) := by
  simp only [bind_pure_comp, StateT.run, map_apply, RegistrationNativePlatformExperiment.server, Functor.map_map]
  rfl
attribute [local irreducible] RegistrationNativePlatformSourceAccept.accept
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "owned" => RegistrationNativeMldsa.owned source credential

private theorem server_map {A B : Type} (observe : A → B)
    (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT Unit ProbComp) A)
    (before : RegistrationNativeExperiment.State n Unit source) (previous : Unit)
    (result : (B × RegistrationNativeExperiment.State n Unit source) × Unit)
    (supported : result ∈ support ((((do let value ← RegistrationNativePlatformExperiment.server work; pure (observe value)) :
      StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) B).run before).run previous)) :
    result.1.2.beacons = before.beacons := by
  rw [server_run] at supported
  rw [support_map] at supported
  obtain ⟨inner, _called, returned⟩ := supported
  cases returned
  rfl

/-- The full actual Server acceptance callback leaves all local Beacon owners, including their pending capability, unchanged. -/
theorem accept (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (packet : registration.InitPacket) (before : RegistrationNativeExperiment.State n Unit source) (previous : Unit)
    (result : (RustM (Option Nat) × RegistrationNativeExperiment.State n Unit source) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created credential (.inr (.accept packet))).run before).run previous)) :
    result.1.2.beacons = before.beacons := by
  change result ∈ support (do
    let inner ← ((RegistrationNativePlatformSourceAccept.accept coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement.checks reserveRegistration RegistrationNativePlatformPublicAdapterRouting.route source.verify
      (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.representation sharedTag hmac) created packet).run before.server).run previous
    pure ((inner.1.1, {before with parsedAccepts := before.parsedAccepts + 1, server := inner.1.2}), inner.2)) at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, _called, returned⟩ := supported
  cases returned
  rfl

/-- The complete actual Server Build callback preserves the exact same pending Beacon owner table through every response and failure. -/
theorem build (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (handle : Nat) (application : Option (Slice U8)) (before : RegistrationNativeExperiment.State n Unit source) (previous : Unit)
    (result : (RustM (Option (U64 × Pqxdh.Bytes)) × RegistrationNativeExperiment.State n Unit source) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous)) :
    result.1.2.beacons = before.beacons := by
  change result ∈ support ((((do
    let response ← RegistrationNativePlatformExperiment.server
      (RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        keyView () allocation erased reservePeer owned helper writer handle application)
    pure (do let optional ← response
             .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)))) :
      StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) (RustM (Option (U64 × Pqxdh.Bytes)))).run before).run previous) at supported
  exact server_map _ _ before previous result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.accept
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedServerOwners.build
