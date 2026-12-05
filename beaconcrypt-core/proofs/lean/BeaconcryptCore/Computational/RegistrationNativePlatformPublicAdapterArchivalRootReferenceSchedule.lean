-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore
/-! A root-reference key-schedule service returns only the first AEAD capability with an arbitrary opaque kernel payload. Its private source interpretation restores the actual root and runs the original two KDF callbacks. The executable suffix never receives the root map or kernel interpretation. This is a source factorization, not independence of an arbitrary source interpreter. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Pending native)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore (Result continueResult)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots)
variable {K Encoded : Type} {m : Type → Type} [Monad m]

abbrev Request := RegistrationNativeSecretWord.Key × RegistrationBoundKeySchedule.PublicInitial
abbrev Spec (K : Type) := Request →ₒ RustM (Result (Pending K))

def project (represent : Kernel → K) (pending : registration.ServerRecordAead) : Pending K :=
  ⟨pending.state, represent pending.pending.seal.advanced, pending.pending.seal.context,
    pending.pending.seal.logical, pending.pending.seal.sequence, pending.pending.seal.material⟩

def source (records : QueryImpl RegistrationRecordPrimitives.Spec m) (roots : Roots) (represent : Kernel → K) :
    QueryImpl (Spec K) m := fun request =>
  rust (project represent) <$>
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.initial records
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots request.1 request.2)

def program (schedule : QueryImpl (Spec K) m)
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (install : U64 → PqxdhRecordLiftInterface.PeerBinding → K → m Bool)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) : m (RustM (Result (peer.PublishedPeer Encoded))) := do
  let prepared ← schedule (reference, initial)
  continueResult prepared
    (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead sealing hash write sign encode install control)

/-- The opaque capability retains every actual first-record field; only its unread advanced kernel is represented privately. -/
theorem native_project (represent : Kernel → K) (interpret : K → Kernel)
    (roundtrip : ∀ kernel, interpret (represent kernel) = kernel) (pending : registration.ServerRecordAead) :
    native interpret (project represent pending) = pending := by
  cases pending with
  | mk state pending =>
    cases pending with
    | mk sealingPending =>
      cases sealingPending
      simp only [project, native, roundtrip]

variable [LawfulMonad m]

/-- The exact dynamic suffix interprets an opaque payload only at installation, retaining every actual source request and Rust outcome. -/
theorem complete_source {n : Nat}
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (interpret : K → Kernel) (control : pqxdh.ServerState) (pending : Pending K) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
      sealing hash write sign capability encode control (native interpret pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead sealing hash write sign encode
        (fun keyId binding kernel => capability (.installServer keyId binding (.known (interpret kernel)))) control pending := by
  rw [← RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead_source]
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
  simp only [bind_assoc]
  apply bind_congr
  intro recorded
  cases recorded with
  | fail error | div => simp only [RegistrationNativePlatformServerPublication.continueResult, pure_bind,
      RegistrationNativePlatformServerCompletion.continueResult]
  | ok result => cases result with
    | Err previous => simp only [RegistrationNativePlatformServerPublication.continueResult, pure_bind,
        RegistrationNativePlatformServerCompletion.continueResult]
    | Ok response => rfl

/-- The original source completion is the private interpretation of a reference query followed by the opaque dynamic suffix; the root map never enters that suffix. -/
theorem program_source {n : Nat}
    (records : QueryImpl RegistrationRecordPrimitives.Spec m)
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (roots : Roots) (represent : Kernel → K) (interpret : K → Kernel)
    (roundtrip : ∀ kernel, interpret (represent kernel) = kernel)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    RegistrationNativePlatformSourceCompletion.fromInitialSource records sealing hash write sign capability encode control
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial) =
      program (source records roots represent) sealing hash write sign encode
        (fun keyId binding kernel => capability (.installServer keyId binding (.known (interpret kernel))))
        control reference initial := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.completion_source]
  unfold program source
  rw [bind_map_left]
  apply bind_congr
  intro prepared
  cases prepared with
  | fail error | div => rfl
  | ok result => cases result with
    | Err previous => rfl
    | Ok pending =>
      change RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
        sealing hash write sign capability encode control pending = _
      conv_lhs => rw [← native_project represent interpret roundtrip pending]
      exact complete_source sealing hash write sign capability encode interpret control (project represent pending)

/-- The concrete opaque-chain representation discharges its reconstruction law internally; the literal source root is confined to the schedule interpreter. -/
theorem selected_source {n : Nat}
    (records : QueryImpl RegistrationRecordPrimitives.Spec m)
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (write : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (capability : QueryImpl (PqxdhRecordLiftInterface.CapabilitySpec n) m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (roots : Roots) (target : ratchet.RatchetChain)
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial) :
    RegistrationNativePlatformSourceCompletion.fromInitialSource records sealing hash write sign capability encode control
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial) =
      program (source records roots (RawCtxSelectedChain.rebase target)) sealing hash write sign encode
        (fun keyId binding kernel => capability (.installServer keyId binding (.known (RawCtxSelectedChain.nativeKernel target kernel))))
        control reference initial :=
  program_source records sealing hash write sign capability encode roots (RawCtxSelectedChain.rebase target)
    (RawCtxSelectedChain.nativeKernel target) (RawCtxSelectedChain.native_rebase target) control reference initial

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.native_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.native_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.complete_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.complete_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.selected_source
