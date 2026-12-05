-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram
/-! Full native response hashing, ML signing and the actual effectful encoder carry an opaque kernel payload. The executable has fixed unused source chains; only private reconstruction restores a successful published kernel. All rejected, failed and diverging paths and the complete shared poststate remain exact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate (Response emptyKernel nativeResponse)
variable {K Encoded : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

structure Published (K Encoded : Type) where
  control : pqxdh.ServerState
  binding : session.SessionBinding
  kernel : K
  encoded : Encoded

def published (kernel : K) (value : registration.PublishedServerResponse Encoded) : Published K Encoded :=
  ⟨value.control, value.binding, kernel, value.encoded⟩

def native (interpret : K → Kernel) (value : Published K Encoded) : registration.PublishedServerResponse Encoded :=
  ⟨value.control, value.binding, interpret value.kernel, value.encoded⟩

def program (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (pending : Response K) : m (RustM (core.result.Result (Published K Encoded) pqxdh.ServerState)) :=
  rust (published pending.kernel) <$>
    RegistrationNativePlatformServerPublication.program sign encode (nativeResponse (fun _ => emptyKernel) pending)

theorem program_source (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (interpret : K → Kernel) (pending : Response K) :
    RegistrationNativePlatformServerPublication.program sign encode (nativeResponse interpret pending) =
      rust (native interpret) <$> program sign encode pending := by
  have template : nativeResponse interpret pending =
      ({nativeResponse (fun _ => emptyKernel) pending with kernel := interpret pending.kernel} : registration.ServerResponseHash) := rfl
  rw [template, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernelProgram.program,
    program, Functor.map_map]
  apply congrArg (fun f => f <$> RegistrationNativePlatformServerPublication.program sign encode
    (nativeResponse (fun _ => emptyKernel) pending))
  funext outcome
  cases outcome with
  | fail error | div => rfl
  | ok value => cases value <;> rfl

theorem program_run {σ : Type} (sign : QueryImpl RegistrationSigningShared.Spec (StateT σ m))
    (encode : registration.SignedResponseView → StateT σ m (RustM (core.option.Option Encoded)))
    (interpret : K → Kernel) (pending : Response K) (before : σ) :
    (RegistrationNativePlatformServerPublication.program sign encode (nativeResponse interpret pending)).run before =
      Prod.map (rust (native interpret)) id <$> (program sign encode pending).run before := by
  rw [program_source, StateT.run_map]
  rfl

def continueResult (outcome : RustM (core.result.Result (Response K) pqxdh.ServerState))
    (next : Response K → m (RustM (core.result.Result (Published K Encoded) pqxdh.ServerState))) :
    m (RustM (core.result.Result (Published K Encoded) pqxdh.ServerState)) :=
  match outcome with
  | .ok (.Ok value) => next value
  | .ok (.Err previous) => pure (.ok (.Err previous))
  | .fail error => pure (.fail error)
  | .div => pure .div

def fromAead
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    m (RustM (core.result.Result (Published K Encoded) pqxdh.ServerState)) := do
  let record ← RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program sealing hash writer pending
  continueResult record (program sign encode)

theorem fromAead_source
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (sign : QueryImpl RegistrationSigningShared.Spec m)
    (encode : registration.SignedResponseView → m (RustM (core.option.Option Encoded)))
    (interpret : K → Kernel) (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending K) :
    (do
      let record ← RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native interpret pending)
      RegistrationNativePlatformServerPublication.continueResult record
        (RegistrationNativePlatformServerPublication.program sign encode)) =
      rust (native interpret) <$> fromAead sealing hash writer sign encode pending := by
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program_source,
    bind_map_left, fromAead, map_bind]
  apply bind_congr
  intro outcome
  cases outcome with
  | fail error | div =>
      simp only [continueResult, RegistrationNativePlatformServerPublication.continueResult, rust, map_pure]
  | ok value =>
      cases value with
      | Err previous =>
          simp only [continueResult, RegistrationNativePlatformServerPublication.continueResult,
            rust, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful, map_pure]
      | Ok response => exact program_source sign encode interpret response

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.program_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialPublicationPrivate.fromAead_source
