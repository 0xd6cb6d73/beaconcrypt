-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime
/-! The actual typed Build public-byte projection is inverted on success, retaining its original source vector and full source/platform poststate. This is a local source-support receipt and assumes no successful initializer, writer or full source-run equation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource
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

/-- Successful public typed Build exposes the same actual source vector and complete source/platform poststate. No encoding or run-correspondence premise is supplied. -/
theorem operation (sharedTag : RootOutput) (hmac : HmacSha512) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (handle : Nat) (application : Option (Slice U8)) (assigned : U64) (raw : Pqxdh.Bytes)
    (before after : RegistrationNativeExperiment.State n Unit source) (previous next : Unit)
    (supported : ((.ok (some (assigned, raw)), after), next) ∈ support
      (((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous)) :
    ∃ vector, raw = TranscriptAuthParts.absSlice vector ∧
      ((.ok (some (assigned, vector)), after.server), next) ∈ support
        (((RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          keyView () allocation erased reservePeer owned helper writer handle application).run before.server).run previous) := by
  have actualRun : ((implementation sharedTag hmac created credential (.inr (.build handle application))).run before).run previous = (do
    let inner ← ((RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      keyView () allocation erased reservePeer owned helper writer handle application).run before.server).run previous
    pure ((do let optional ← inner.1.1
              .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)),
      {before with server := inner.1.2}), inner.2)) := by
    change (((do
      let response ← RegistrationNativePlatformExperiment.server
        (RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          keyView () allocation erased reservePeer owned helper writer handle application)
      pure (do let optional ← response
               .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)))) :
        StateT (RegistrationNativeExperiment.State n Unit source) (StateT Unit ProbComp) (RustM (Option (U64 × Pqxdh.Bytes)))).run before).run previous = _
    simpa only [bind_pure_comp] using
      server_run (fun result : RustM (Option (U64 × alloc.vec.Vec U8)) => do
        let optional ← result
        .ok (optional.map fun value : U64 × alloc.vec.Vec U8 => (value.1, TranscriptAuthParts.absSlice value.2)))
        (RegistrationNativePlatformSourceSeal.build coins (setup sharedTag hmac)
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          keyView () allocation erased reservePeer owned helper writer handle application) before previous
  rw [actualRun] at supported
  simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
  obtain ⟨inner, called, returned⟩ := supported
  have publicReply := congrArg (fun value => value.1.1) returned
  cases reply : inner.1.1 with
  | fail error | div =>
    simp only [reply, bind_tc_fail, bind_tc_div] at publicReply
    cases publicReply
  | ok optional => cases optional with
    | none =>
      simp only [reply, bind_tc_ok, Option.map_none] at publicReply
      cases publicReply
    | some pair =>
      obtain ⟨identifier, vector⟩ := pair
      have pairEq : (assigned, raw) = (identifier, TranscriptAuthParts.absSlice vector) :=
        Option.some.inj (RustM.ok.inj (by simpa only [reply, bind_tc_ok, Option.map_some] using publicReply))
      have sameId : assigned = identifier := congrArg Prod.fst pairEq
      have bytes : raw = TranscriptAuthParts.absSlice vector := congrArg Prod.snd pairEq
      have serverEq : after.server = inner.1.2 := congrArg (fun value => value.1.2.server) returned
      have platformEq : next = inner.2 := congrArg (fun value => value.2) returned
      have actualShape : ((.ok (some (assigned, vector)), after.server), next) = inner := by
        rw [sameId, serverEq, platformEq, ← reply]
      exact ⟨vector, bytes, actualShape.symm ▸ called⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource.operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedBuildSource.operation
