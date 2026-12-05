-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared
/-! The literal SDK completion commits the control and returned identifier obtained from actual source first-record publication and installation. Its real outer Server and platform poststates are retained; no successful source callback is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame reservePackets erased)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
private theorem map_apply {S X Y : Type} (f : X → Y) (work : StateT S ProbComp X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before
private theorem pure_apply {S X : Type} (value : X) (before : S) :
    (pure value : StateT S ProbComp X) before = pure (value, before) := rfl

local notation "Server" => RegistrationServerFrontendCompiler.State n
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "owned" => RegistrationNativeMldsa.owned source credential
noncomputable abbrev completion (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response) :
    RegistrationNativePlatformCompletionSdk.Completion n (StateT Unit ProbComp) (alloc.vec.Vec U8) :=
  RegistrationNativePlatformSourceBuild.finishSource coins (setup hmac) codec
    (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec keyView () allocation)
    (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased) owned helper writer

/-- Actual admission supplies the source allocation equations internally; the SDK then commits the exact successful installed peer. -/
theorem fromInitial (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (control : pqxdh.ServerState) (current : session.ServerAuthenticationPin) (availability : pqxdh.KeyIdAvailability)
    (agreement : agreement.ServerAgreement) (application : Slice U8) (pending : registration.ServerInitialKdf)
    (began : RegistrationAd.ServerAdmission control current availability agreement application pending)
    (one : application.val.length = 1) (matching : agreement.binding.server_pin.public_key = credential.publicKey)
    (before : Server) (selected : PqxdhRecordLiftWorld.Server)
    (found : before.world.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.candidate.key_id = none) (previous : Unit)
    (result : (RustM (Option (U64 × alloc.vec.Vec U8)) × Server) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformCompletionSdk.fromInitial
      (completion hmac codec) control pending).run before).run previous)) :
    ∃ encoded, result.1.1 = .ok (some (pending.candidate.key_id, encoded)) ∧
      result.1.2.control = pending.candidate.next_state ∧ ∃ current peer,
        result.1.2.world.world.1.server = some current ∧ current.records.server.peers pending.candidate.key_id = some peer := by
  obtain ⟨_prepared, sameBinding, sameApplication⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared.prepared control current availability agreement application pending began
  obtain ⟨_previous, nextId, allocated⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlPrepared.allocation control current availability agreement application pending began
  simp only [RegistrationNativePlatformCompletionSdk.fromInitial, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨published, called, continued⟩ := supported
  have worldRun : ((RegistrationNativePlatformServerSdk.world (completion hmac codec control pending)).run before).run previous =
      (fun value => ((value.1.1, {before with world := value.1.2}), value.2)) <$>
        (((completion hmac codec control pending).run before.world).run previous) := by
    simp only [RegistrationNativePlatformServerSdk.world, StateT.run, map_apply]
    rfl
  rw [worldRun, support_map] at called
  obtain ⟨inner, innerSupport, same⟩ := called
  have reply : published.1.1 = inner.1.1 := (congrArg (fun value => value.1.1) same).symm
  have postWorld : published.1.2.world = inner.1.2 := (congrArg (fun value => value.1.2.world) same).symm
  obtain ⟨publication, returned, committed, identifier, established, peer, installed, entry⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion.finish hmac codec control pending
      (by simpa only [sameApplication] using one) (by simpa only [sameBinding] using matching)
      allocated nextId before.world selected found vacant previous inner innerSupport
  rw [reply, returned] at continued
  simp only [RegistrationNativePlatformServerSdk.commit, StateT.run, pure_apply, mem_support_pure_iff] at continued
  refine ⟨publication.encoded, ?_, ?_, established, peer, ?_, ?_⟩
  · exact (congrArg (fun value => value.1.1) continued).trans (by rw [identifier])
  · exact (congrArg (fun value => value.1.2.control) continued).trans committed
  · exact (congrArg (fun value => value.1.2.world.world.1.server) continued).trans
      ((congrArg (fun world => world.world.1.server) postWorld).trans installed)
  · simpa only [identifier] using entry

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion.fromInitial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSdkCompletion.fromInitial
