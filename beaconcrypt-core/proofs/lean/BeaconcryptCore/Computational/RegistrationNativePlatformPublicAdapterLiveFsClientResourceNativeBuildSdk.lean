-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects
/-! The actual SDK Build keeps its owned AD continuation and all prefix failures. Source role facts are derived at that same AD resume before using the body fee. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {I KemSK Reader Response P E : Type} {base : OracleSpec I}
private theorem map_apply {S A B : Type} (function : A → B) (work : StateT S ProbComp A) (before : S) :
    (function <$> work) before = Prod.map function id <$> work before := StateT.run_map function work before
private theorem bind_draws {S A B : Type} (work : StateT S (StateT P ProbComp) A)
    (next : A → StateT S (StateT P ProbComp) B) (first later : Nat)
    (bounded : ∀ before previous, ((work.run before).run previous).IsTotalQueryBound first)
    (rest : ∀ value before previous, (((next value).run before).run previous).IsTotalQueryBound later)
    (before : S) (previous : P) :
    (((work >>= next).run before).run previous).IsTotalQueryBound (first + later) := by
  simp only [StateT.run_bind]
  exact isTotalQueryBound_bind (bounded before previous) (fun result => rest result.1.1 result.1.2 result.2)
private theorem commit_draws (result : RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8)))
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformServerSdk.commit (m := StateT P ProbComp) result).run before).run previous).IsTotalQueryBound 0 := by
  cases result with
  | fail error | div => trivial
  | ok value => cases value <;> trivial
private theorem world_draws {A : Type}
    (work : StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp) A) (cap : Nat)
    (bounded : ∀ before previous, ((work.run before).run previous).IsTotalQueryBound cap)
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformServerSdk.world work).run before).run previous).IsTotalQueryBound cap := by
  simpa only [RegistrationNativePlatformServerSdk.world, StateT.run, map_apply,
    IsTotalQueryBound, isQueryBound_map_iff] using bounded before.world previous
private theorem capability_draws (query : (PqxdhRecordLiftInterface.CapabilitySpec n).Domain)
    (before : RegistrationServerRootCompiler.Local n) (previous : P) :
    (((RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins query).run before).run previous).IsTotalQueryBound
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost (.inr query)) := by
  simpa only [RegistrationNativePlatformServerCompletion.capability, RegistrationNativePlatformServerCompletion.liftNative,
    RegistrationWorldServerCompletion.capability, RegistrationNativePlatformMldsaProgram.lift_coins, StateT.run,
    StateT.lift, bind_pure_comp, IsTotalQueryBound, isQueryBound_map_iff] using
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effects_draws (.inr query) before.world.1
private theorem local_ad_draws (pending : registration.ServerAdHash)
    (before : RegistrationServerRootCompiler.Local n) (previous : P) :
    (((RegistrationNativePlatformServerCompletion.adHash RegistrationNativePlatformMldsaProgram.coins pending).run before).run previous).IsTotalQueryBound 64 := by
  simp only [RegistrationNativePlatformServerCompletion.adHash, RegistrationNativePlatformServerCompletion.adHashWith,
    RegistrationServerAdHash.runWith]
  cases pending.request with
  | fail error | div => trivial
  | ok request =>
    simp only [bind_pure_comp]
    simpa only [StateT.run_map, IsTotalQueryBound, isQueryBound_map_iff,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost] using
        capability_draws (.hash (RegistrationInputs.hashBytes request)) before previous
private theorem ad_draws (pending : registration.ServerAdHash)
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformCompletionSdk.nativeAdHash RegistrationNativePlatformMldsaProgram.coins pending).run before).run previous).IsTotalQueryBound 64 := by
  simpa only [RegistrationNativePlatformCompletionSdk.nativeAdHash, RegistrationNativePlatformServerSdk.adHash] using
    world_draws _ _ (local_ad_draws pending) before previous
private theorem present_draws (keyId : U64) (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformCompletionSdk.nativePresent RegistrationNativePlatformMldsaProgram.coins keyId).run before).run previous).IsTotalQueryBound 0 := by
  simpa only [RegistrationNativePlatformCompletionSdk.nativePresent,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost] using
      world_draws _ _ (capability_draws (.peerPresent keyId)) before previous
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (qSign byteCap packetCap : Nat)
    (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (bytesBound : ∀ amount state, ((reserveBytes amount).run state).IsTotalQueryBound byteCap)
    (packetsBound : ∀ amount state, ((reservePackets amount).run state).IsTotalQueryBound packetCap)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins
include signing bytesBound packetsBound
private theorem finish_draws (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState)
    (pending : registration.ServerInitialKdf) (root : PqxdhSecretInputKdf.RootOutput)
    (role : pending.pending = PqxdhInitialRatchetComplementarity.serverPending (PqxdhRootTableInitialization.rootArray root))
    (before : RegistrationServerRootCompiler.Local n) (previous : P) :
    (((RegistrationNativePlatformSourceBuild.finishSource coins setup codec
      (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer control pending).run before).run previous).IsTotalQueryBound
      (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)) := by
  rw [RegistrationNativePlatformPairedServerService.finish_source coins setup codec _ _ sign helper writer control pending root role before]
  simpa only [RegistrationNativePlatformPairedServerService.privateBranch] using
    RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.native_branch_draws
      (view := view) (failure := failure) (reserveBytes := reserveBytes) (reservePackets := reservePackets)
      (sign := sign) (qSign := qSign) (byteCap := byteCap) (packetCap := packetCap)
      (signing := signing) (bytesBound := bytesBound) (packetsBound := packetsBound)
      (setup := setup) (codec := codec) (erased := erased) (control := control)
      (initial := RegistrationBoundKeySchedule.publicInitial pending)
      (choice := .known (PqxdhServerAuthKeySchedule.fromRoot setup.source root))
      (before := RegistrationNativePlatformPrivateKdfState.ratchetState (RegistrationNativePlatformPrivateKdfState.initialState before))
      (previous := previous)
private theorem from_initial_draws (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState)
    (pending : registration.ServerInitialKdf) (root : PqxdhSecretInputKdf.RootOutput)
    (role : pending.pending = PqxdhInitialRatchetComplementarity.serverPending (PqxdhRootTableInitialization.rootArray root))
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformCompletionSdk.fromInitial
      (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer) control pending).run before).run previous).IsTotalQueryBound
      (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)) := by
  simpa only [RegistrationNativePlatformCompletionSdk.fromInitial, Nat.add_zero] using
    bind_draws _ _ (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)) 0
      (world_draws _ _ (finish_draws setup codec view failure reserveBytes reservePackets sign qSign byteCap packetCap
        signing bytesBound packetsBound erased control pending root role)) commit_draws before previous
private theorem after_occupancy_draws (reservePeer : StateT P ProbComp Bool) (peerCap : Nat)
    (peerBound : ∀ state, (reservePeer.run state).IsTotalQueryBound peerCap)
    (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState) (lookup : peer.CompletionLookup) (occupied : Bool)
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformCompletionSdk.afterOccupancy
      (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (StateT.lift reservePeer)
      (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer)
      control lookup occupied).run before).run previous).IsTotalQueryBound
      (64 + (peerCap + (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)))) := by
  simp only [RegistrationNativePlatformCompletionSdk.afterOccupancy]
  cases lookup.resume occupied with
  | fail error | div => trivial
  | ok result => cases result with
    | Err prior => trivial
    | Ok pending =>
      simp only [StateT.run_bind]
      refine isTotalQueryBound_bind_of_mem_support (ad_draws pending before previous) ?_
      rintro ⟨⟨checked, after⟩, next⟩ supported
      cases checked with
      | fail error | div => trivial
      | ok result => cases result with
        | Err prior => trivial
        | Ok initial =>
          obtain ⟨digest, resumed⟩ := RegistrationNativePlatformServerSdk.adHash_resume_receipt
            coins pending before after previous next initial supported
          have role := RegistrationAd.server_ad_resume_pending pending digest initial resumed
          simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left]
          refine isTotalQueryBound_bind (peerBound next) ?_
          rintro ⟨admitted, finalPlatform⟩
          cases admitted with
          | false => trivial
          | true =>
            simpa only [ite_true] using
              from_initial_draws setup codec view failure reserveBytes reservePackets sign qSign byteCap packetCap
                signing bytesBound packetsBound erased control initial (RegistrationBoundSource.rootValue pending.root.bytes)
                (by simpa only [RegistrationBoundSource.root_value_array] using role) after finalPlatform
private theorem after_pin_draws (reservePeer : StateT P ProbComp Bool) (peerCap : Nat)
    (peerBound : ∀ state, (reservePeer.run state).IsTotalQueryBound peerCap)
    (erased : commitment.CommitmentTranscript) (control : pqxdh.ServerState)
    (token : peer.ConsumedRegistration) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformCompletionSdk.afterPin
      (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (StateT.lift reservePeer)
      (RegistrationNativePlatformCompletionSdk.nativePresent coins)
      (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer)
      control token application current).run before).run previous).IsTotalQueryBound
      (64 + (peerCap + (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)))) := by
  simp only [RegistrationNativePlatformCompletionSdk.afterPin]
  cases current with
  | fail error | div => trivial
  | ok current => cases current with
    | none => trivial
    | some pin =>
      dsimp only
      cases peer.begin_completion_lookup control pin token application with
      | fail error | div => trivial
      | ok answer => cases answer with
        | Err prior => trivial
        | Ok lookup =>
          dsimp only
          cases lookup.request with
          | fail error | div => trivial
          | ok keyId =>
            dsimp only
            split
            · simpa only [Nat.zero_add] using
                bind_draws _ _ 0 (64 + (peerCap + (3 * qSign + 320 + (4 * byteCap + 3 * packetCap))))
                  (present_draws keyId)
                  (after_occupancy_draws setup codec view failure reserveBytes reservePackets sign qSign byteCap packetCap
                    signing bytesBound packetsBound reservePeer peerCap peerBound erased control lookup) before previous
            · trivial
private theorem complete_draws (reservePeer : StateT P ProbComp Bool) (peerCap : Nat)
    (peerBound : ∀ state, (reservePeer.run state).IsTotalQueryBound peerCap)
    (erased : commitment.CommitmentTranscript) (token : peer.ConsumedRegistration) (application : Slice U8)
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformCompletionSdk.complete
      (RegistrationNativePlatformCompletionSdk.nativeAdHash coins) (RegistrationNativePlatformSourceBuild.pin coins)
      (StateT.lift reservePeer) (RegistrationNativePlatformCompletionSdk.nativePresent coins)
      (RegistrationNativePlatformSourceBuild.finishSource coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash coins setup codec erased) sign helper writer)
      token application).run before).run previous).IsTotalQueryBound
      (64 + (peerCap + (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)))) := by
  simp only [RegistrationNativePlatformCompletionSdk.complete, StateT.run_bind, StateT.run_get, pure_bind]
  simpa only [Nat.zero_add, StateT.run_bind] using
    bind_draws _ _ 0 (64 + (peerCap + (3 * qSign + 320 + (4 * byteCap + 3 * packetCap))))
      RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws
      (after_pin_draws setup codec view failure reserveBytes reservePackets sign qSign byteCap packetCap
        signing bytesBound packetsBound reservePeer peerCap peerBound erased before.control token application) before previous
/-- The complete actual SDK Build derives its sampler fee from individual primitive/reservation contracts on every one-use and failure path. -/
theorem build_draws (reservePeer : StateT P ProbComp Bool) (peerCap : Nat)
    (peerBound : ∀ state, (reservePeer.run state).IsTotalQueryBound peerCap)
    (erased : commitment.CommitmentTranscript) (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationServerFrontendCompiler.State n) (previous : P) :
    (((RegistrationNativePlatformSourceSeal.build coins setup codec view failure allocation erased reservePeer sign helper writer
      handle application).run before).run previous).IsTotalQueryBound
      (64 + (peerCap + (3 * qSign + 320 + (4 * byteCap + 3 * packetCap)))) := by
  simp only [RegistrationNativePlatformSourceSeal.build, RegistrationNativePlatformSourceBuild.buildSource,
    RegistrationNativePlatformCompletionSdk.build, StateT.run]
  cases RegistrationServerSdkSource.take handle before with
  | mk selected current => cases selected with
    | none => trivial
    | some token =>
      cases application with
      | none => trivial
      | some application =>
        simpa only [StateT.run] using
          complete_draws setup codec view failure reserveBytes reservePackets sign qSign byteCap packetCap
            signing bytesBound packetsBound reservePeer peerCap peerBound erased token application current previous
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.build_draws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.build_draws

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.build_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.complete_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.complete_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeAuthentication.pin_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.after_pin_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.after_pin_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.present_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.after_occupancy_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.after_occupancy_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.ad_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.from_initial_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformServerSdk.adHash_resume_receipt,
  BeaconcryptCore.Refinement.RegistrationAd.server_ad_resume_pending,
  OracleComp.isTotalQueryBound_bind_of_mem_support]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.from_initial_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.finish_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.commit_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.finish_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPairedServerService.finish_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildEffects.native_branch_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.ad_draws includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.local_ad_draws,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeBuildSdk.world_draws]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal.build includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.buildSource]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.buildSource includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.build,
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.nativeAdHash,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.finishSource,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceBuild.pin,
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.nativePresent]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.build includes [
  BeaconcryptCore.Computational.RegistrationServerSdkSource.take,
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.complete]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.complete includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.afterPin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.afterPin includes [
  beaconcrypt_core.peer.begin_completion_lookup,
  BeaconcryptCore.Computational.RegistrationServerSdkSource.preflight,
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.afterOccupancy]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.afterOccupancy includes [
  beaconcrypt_core.peer.CompletionLookup.resume,
  BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.fromInitial]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformCompletionSdk.nativeAdHash includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformServerSdk.adHash]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformServerCompletion.adHash includes [
  BeaconcryptCore.Refinement.RegistrationInputs.hashBytes,
  BeaconcryptCore.Computational.RegistrationServerAdHash.runWith]
