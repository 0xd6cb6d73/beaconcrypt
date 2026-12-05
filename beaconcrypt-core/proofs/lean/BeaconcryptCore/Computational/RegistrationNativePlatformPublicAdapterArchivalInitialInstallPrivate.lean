-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate
import BeaconcryptCore.Computational.RegistrationNativePlatformServerCompletion
/-! The source peer-insertion gate retains an opaque kernel payload. It checks the original current allocation counter and complete published binding before installation; only private restoration creates a concrete kernel. Every refusal and Rust outcome remains literal. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate (Published)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (emptyKernel)
variable {K Encoded : Type}

structure Pending (K Encoded : Type) where
  previous : pqxdh.ServerState
  next : pqxdh.ServerState
  binding : session.SessionBinding
  kernel : K
  encoded : Encoded

def pending (kernel : K) (value : peer.PeerInsert Encoded) : Pending K Encoded :=
  ⟨value.previous, value.next, value.peer.binding, kernel, value.encoded⟩

def native (interpret : K → Kernel) (value : Pending K Encoded) : peer.PeerInsert Encoded :=
  ⟨value.previous, value.next, ⟨value.binding, interpret value.kernel⟩, value.encoded⟩

def begin (control : pqxdh.ServerState) (published : Published K Encoded) :
    RustM (core.result.Result (Pending K Encoded) pqxdh.ServerState) :=
  rust (pending published.kernel) (peer.begin_peer_insert control
    (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native (fun _ => emptyKernel) published))

theorem begin_source (interpret : K → Kernel) (control : pqxdh.ServerState)
    (published : Published K Encoded) :
    peer.begin_peer_insert control (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native interpret published) =
      rust (native interpret) (begin control published) := by
  obtain ⟨next, nextRun⟩ := BeaconcryptCore.PanicFreedom.server_next_key_id_ok control
  cases next
  all_goals simp only [peer.begin_peer_insert, nextRun,
    RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native,
    registration.PublishedServerResponse.into_parts, pqxdh.ServerState.impl.last_key_id,
    peer.Peer.from_trusted_parts, begin, bind_tc_ok]
  all_goals dsimp! only
  all_goals try split
  all_goals rfl

variable {m : Type → Type} [Monad m]

def program (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → m Bool)
    (control : pqxdh.ServerState) (published : Published K Encoded) :
    m (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) :=
  match begin control published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err previous) => pure (.ok (.Err previous))
  | .ok (.Ok reached) => do
      let inserted ← install reached.binding.assigned_key_id
        (PqxdhRecordLiftInterface.PeerBinding.ofSession reached.binding) reached.kernel
      pure ((⟨reached.previous, reached.next, reached.binding.assigned_key_id, reached.encoded⟩ :
        peer.PublicationFinish Encoded).finish inserted)

theorem program_source {n : Nat}
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (interpret : K → Kernel) (control : pqxdh.ServerState) (published : Published K Encoded) :
    RegistrationNativePlatformServerCompletion.installWith capability control
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native interpret published) =
      program (fun keyId binding kernel => capability (.installServer keyId binding (.known (interpret kernel))))
        control published := by
  unfold RegistrationNativePlatformServerCompletion.installWith program
  rw [begin_source]
  cases obtained : begin control published with
  | fail error | div => rfl
  | ok value =>
      cases value with
      | Err previous => rfl
      | Ok reached =>
          simp only [rust, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful,
            RegistrationNativePlatformServerCompletion.continueResult,
            RegistrationNativePlatformServerCompletion.continueWith, native,
            peer.PeerInsert.request, peer.PeerInsert.into_parts, peer.Peer.key_id,
            session.SessionBinding.impl.assigned_key_id, bind_tc_ok]

def after (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → m Bool)
    (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result (Published K Encoded) pqxdh.ServerState)) :
    m (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) :=
  match outcome with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err previous) => pure (.ok (.Err previous))
  | .ok (.Ok published) => program install control published

theorem after_source {n : Nat}
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (interpret : K → Kernel) (control : pqxdh.ServerState)
    (outcome : RustM (core.result.Result (Published K Encoded) pqxdh.ServerState)) :
    RegistrationNativePlatformServerCompletion.continueResult
      (rust (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native interpret) outcome)
      (RegistrationNativePlatformServerCompletion.installWith capability control) =
      after (fun keyId binding kernel => capability (.installServer keyId binding (.known (interpret kernel))))
        control outcome := by
  cases outcome with
  | fail error | div => rfl
  | ok value => cases value with
    | Err previous => rfl
    | Ok published => exact program_source capability interpret control published

variable [LawfulMonad m]

def fromAead
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → m Bool)
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    m (RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState)) := do
  let published ← RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead sealing hash writer sign encode pending
  after install control published

theorem fromAead_source {n : Nat}
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (interpret : K → Kernel) (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    (do
      let published ← (do
        let record ← RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer
          (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native interpret pending)
        RegistrationNativePlatformServerPublication.continueResult record
          (RegistrationNativePlatformServerPublication.program sign encode))
      RegistrationNativePlatformServerCompletion.continueResult published
        (RegistrationNativePlatformServerCompletion.installWith capability control)) =
      fromAead sealing hash writer sign encode
        (fun keyId binding kernel => capability (.installServer keyId binding (.known (interpret kernel))))
        control pending := by
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead_source, bind_map_left]
  unfold fromAead
  apply bind_congr
  intro outcome
  exact after_source capability interpret control outcome

omit [LawfulMonad m] in
theorem program_run {n : Nat} {σ : Type}
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) (StateT σ m))
    (interpret : K → Kernel) (control : pqxdh.ServerState) (published : Published K Encoded) (before : σ) :
    (RegistrationNativePlatformServerCompletion.installWith capability control
      (RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.native interpret published)).run before =
      (program (fun keyId binding kernel => capability (.installServer keyId binding (.known (interpret kernel))))
        control published).run before := by
  rw [program_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.after_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.program_run
