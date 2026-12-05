-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate
/-! This private-payload suffix uses the actual source callback interfaces, including allocator, mutable hash and writer RustM failures. The executable uses fixed unused chains; interpretation changes only a successful final response and preserves the entire shared poststate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate
  (Pending Response emptyKernel native response nativeResponse)
variable {K : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

def program
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (pending : Pending K) : m (RustM (core.result.Result (Response K) pqxdh.ServerState)) :=
  rust (response pending.kernel) <$>
    RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer
      (native (fun _ => emptyKernel) pending)

theorem program_source
    (sealing : record_effects.AeadSealRequest → m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → m (RustM (core.option.Option (Slice U8))))
    (interpret : K → Kernel) (pending : Pending K) :
    RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer (native interpret pending) =
      rust (nativeResponse interpret) <$> program sealing hash writer pending := by
  rw [RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native_template,
    RegistrationNativePlatformPublicAdapterArchivalInitialSealSourceProgram.fromAeadWithHash,
    program, Functor.map_map]
  exact congrArg (fun f => f <$> RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer
    (native (fun _ => emptyKernel) pending))
    (funext (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.result_source interpret pending.kernel)).symm

theorem program_run {σ : Type}
    (sealing : record_effects.AeadSealRequest → StateT σ m (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT σ m RegistrationNativePlatformCommitment.HashReply)
    (writer : record_effects.RecordWriteRequest → StateT σ m (RustM (core.option.Option (Slice U8))))
    (interpret : K → Kernel) (pending : Pending K) (before : σ) :
    (RegistrationNativePlatformSourceRecord.fromAeadWithHash sealing hash writer (native interpret pending)).run before =
      Prod.map (rust (nativeResponse interpret)) id <$> (program sealing hash writer pending).run before := by
  rw [program_source, StateT.run_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealSourcePrivate.program_run
