-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack
/-! Complete literal source first-record, publication and installation liveness for the finite control application. Allocation and vacancy are local source cuts which the initialized prefix must discharge; no primitive success, source-run equality, completed record or static writer is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations (sealing)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (setup)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel (keyView)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRuntime (reserveFrame reservePackets erased)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordSuffix (Local)
open RegistrationNativePlatformPackedState (pack)
attribute [local instance] material platform allocator ed sealing
variable {n : Nat} {Reader Response : Type}
local notation "coins" => RegistrationNativePlatformMldsaProgram.coins (Platform := Unit)
local notation "allocation" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlSourceSeal.allocation
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveFrame
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
local notation "owned" => RegistrationNativeMldsa.owned source credential
local notation "outgoing" => RegistrationNativePlatformServerCompletion.outgoing coins owned
local notation "encode" => RegistrationNativePlatformSourceBuild.encode writer

/-- The complete actual source completion succeeds and installs its own published peer after deriving every record, signing and writer reply internally. -/
theorem finish (hmac : HmacSha512) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (control : pqxdh.ServerState) (pending : registration.ServerInitialKdf)
    (one : pending.application.val.length = 1)
    (matching : pending.binding.server_pin.public_key = credential.publicKey)
    (allocated : pqxdh.server_next_key_id control = .ok (.Ok pending.candidate.key_id))
    (nextId : pending.candidate.next_state.last_key_id = pending.candidate.key_id)
    (before : Local (n := n)) (selected : PqxdhRecordLiftWorld.Server)
    (found : before.world.1.server = some selected)
    (vacant : selected.records.server.peers pending.candidate.key_id = none) (previous : Unit)
    (result : (RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8)) × Local (n := n)) × Unit)
    (supported : result ∈ support (((RegistrationNativePlatformSourceBuild.finishSource coins (setup hmac) codec
      (RegistrationNativePlatformSourceSeal.sealing coins (setup hmac) codec keyView () allocation)
      (RegistrationNativePlatformSourceSeal.hash coins (setup hmac) codec erased)
      owned helper writer control pending).run before).run previous)) :
    ∃ published, result.1.1 = .ok (.Ok published) ∧ published.control = pending.candidate.next_state ∧
      published.key_id = pending.candidate.key_id ∧ ∃ current peer,
        result.1.2.world.1.server = some current ∧ current.records.server.peers published.key_id = some peer := by
  simp only [RegistrationNativePlatformSourceBuild.finishSource,
    RegistrationNativePlatformSourceCompletion.fromInitialSource, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨record, called, continued⟩ := supported
  obtain ⟨completed, returned, candidate, binding, length⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlRecordInitial.from_initial hmac codec pending one before previous record called
  have recordFrame : record.1.2.world.1.server = before.world.1.server :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.record coins (setup hmac) codec keyView () allocation erased helper pending
      before previous record.1 record.2 called
  rw [returned] at continued
  simp only [RegistrationNativePlatformServerCompletion.continueResult, StateT.run_bind, mem_support_bind_iff] at continued
  obtain ⟨publication, publishedSupport, installedSupport⟩ := continued
  obtain ⟨published, publishedReply, _kernel, _control⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlServerPublication.program completed
      (by simpa only [binding] using matching) (by rw [length]; omega) record.1.2 record.2 publication publishedSupport
  have publicationFrame : publication.1.2.world.1.server = record.1.2.world.1.server :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureServerFrame.publication coins owned writer completed
      record.1.2 record.2 publication.1 publication.2 publishedSupport
  have packedSupport : (.ok (.Ok published), (publication.1.2, publication.2)) ∈ support
      ((pack (RegistrationNativePlatformServerPublication.program outgoing encode completed)).run (record.1.2, record.2)) := by
    simp only [pack, StateT.run, support_map]
    exact ⟨publication, publishedSupport, congrArg (fun value => (value, (publication.1.2, publication.2))) publishedReply⟩
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadPublicationPack.program_pack] at packedSupport
  obtain ⟨_kernel, fullBinding, fullControl⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationFields.program_retains
      (fun query => pack (outgoing query)) (fun view => pack (encode view)) completed published
      (record.1.2, record.2) (publication.1.2, publication.2) packedSupport
  have actualId : published.binding.assigned_key_id = pending.candidate.key_id := by
    rw [fullBinding, RegistrationPublication.completedBinding, candidate]
  have actualControl : published.control = pending.candidate.next_state :=
    fullControl.trans (congrArg pqxdh.ServerRegistrationCandidate.next_state candidate)
  obtain ⟨after, inserted, _owners, _seeds, _used, current, currentFound, peer⟩ :=
    RegistrationNativePlatformPublicAdapterLiveDisclosureControlInsert.insert control published
      (by simpa only [actualControl, nextId] using allocated) publication.1.2 selected
      (publicationFrame.trans (recordFrame.trans found)) (by simpa only [actualId] using vacant)
  rw [publishedReply] at installedSupport
  change result ∈ support (((RegistrationNativePlatformServerCompletion.installWith
    (RegistrationNativePlatformServerCompletion.capability coins) control published).run publication.1.2).run publication.2) at installedSupport
  rw [inserted, StateT.run_pure, mem_support_pure_iff] at installedSupport
  refine ⟨⟨published.control, published.binding.assigned_key_id, published.encoded⟩,
    congrArg (fun value => value.1.1) installedSupport, actualControl, actualId, current, _, ?_, peer⟩
  exact (congrArg (fun value => value.1.2.world.1.server) installedSupport).trans currentFound

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlCompletion.finish
