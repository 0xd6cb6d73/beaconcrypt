-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
/-! The fixed-KEM-tag control's literal complete typed Build executes the same actual postagreement source record and installation controller. The KEM tag changes agreement, not these leaves. Local actual token/pin/cache/vacancy cuts remain explicit until the cold prefix is composed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512 RootOutput)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion (completion)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reservePeer reserveFrame reservePackets erased)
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
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "owned" => RegistrationNativeMldsa.owned source credential

/-- Literal postagreement source Build does not invoke encapsulation or decapsulation and keeps the same complete source tree. -/
theorem source_build (sharedTag : RootOutput) (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (handle : Nat) (application : Option (Slice U8)) :
    RegistrationNativePlatformSourceSeal.build (n := n) coins (setup sharedTag hmac) codec keyView () allocation erased reservePeer owned helper writer handle application =
      RegistrationNativePlatformCompletionSdk.build (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins) (StateT.lift reservePeer)
        (RegistrationNativePlatformCompletionSdk.nativePresent coins) (completion hmac codec) handle application := by
  rfl

attribute [local irreducible] RegistrationNativePlatformSourceSeal.build

/-- The actual corrected typed callback returns its genuinely installed Server response after consuming that very live handle. -/
theorem operation (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (handle : Nat) (token : peer.ConsumedRegistration) (application : Slice U8) (one : application.val.length = 1)
    (before : RegistrationNativeExperiment.State n Unit source)
    (live : before.server.sessions[handle]? = some (some token))
    (identifier : U64) (selected : PqxdhRecordLiftWorld.Server)
    (next : pqxdh.server_next_key_id before.server.control = .ok (.Ok identifier))
    (pin : token.agreement.binding.server_pin = before.server.pin)
    (binding : token.agreement.pending.server_binding = before.server.pin.binding)
    (matching : before.server.pin.public_key = credential.publicKey)
    (found : before.server.world.world.1.server = some selected) (vacant : selected.records.server.peers identifier = none)
    (previous : Unit) (result : (RustM (Option (U64 × Pqxdh.Bytes)) × RegistrationNativeExperiment.State n Unit source) × Unit)
    (supported : result ∈ support (((implementation sharedTag hmac created credential (.inr (.build handle (some application)))).run before).run previous)) :
    ∃ encoded, result.1.1 = .ok (some (identifier, encoded)) ∧ ∃ current peer,
      result.1.2.server.world.world.1.server = some current ∧ current.records.server.peers identifier = some peer := by
  have actualRun : ((implementation sharedTag hmac created credential (.inr (.build handle (some application)))).run before).run previous = (do
    let inner ← ((RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      keyView () allocation erased reservePeer owned helper writer handle (some application)).run before.server).run previous
    pure ((do let optional ← inner.1.1
              .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)),
      {before with server := inner.1.2}), inner.2)) := by
    change (((do
      let response ← RegistrationNativePlatformExperiment.server
        (RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          keyView () allocation erased reservePeer owned helper writer handle (some application))
      pure (do let optional ← response
               .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)))) :
        StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) (RustM (Option (U64 × Pqxdh.Bytes)))).run before).run previous = _
    simpa only [bind_pure_comp] using
      server_run (fun result : RustM (Option (U64 × alloc.vec.Vec U8)) => do
        let optional ← result
        .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)))
        (RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          keyView () allocation erased reservePeer owned helper writer handle (some application)) before previous
  rw [actualRun] at supported
  rw [source_build] at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  obtain ⟨encoded, response, current, peer, currentFound, installed⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild.build hmac _ handle token application one
      before.server live identifier selected next pin binding matching found vacant previous inner called
  refine ⟨TranscriptAuthParts.absSlice encoded, ?_, current, peer, ?_, installed⟩
  · simpa only [response, bind_tc_ok, Option.map_some] using congrArg (fun value => value.1.1) returned
  · exact (congrArg (fun value => value.1.2.server.world.world.1.server) returned).trans currentFound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild.source_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild.source_build
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuild.operation
