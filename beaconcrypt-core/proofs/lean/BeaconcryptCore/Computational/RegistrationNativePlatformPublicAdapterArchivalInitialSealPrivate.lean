-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram
/-! A type-changing first-record suffix carries an arbitrary private kernel payload. Its executable source template contains fixed zero chains and empty slots. The interpreter is used only to reconstruct the successful source result; no private chain bytes enter an AEAD, commitment or writer request. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (Kernel rust)
open RegistrationRecordPrimitives (Spec)
variable {K : Type}

def emptyChain : ratchet.RatchetChain := ⟨⟨List.replicate 32 0#u8, by simp⟩⟩

def emptyKernel : Kernel :=
  ⟨⟨⟨0#u64, 0#u64, ⟨Std.Array.repeat 50#usize 0#u64, 0#u8⟩⟩,
    emptyChain, emptyChain, Std.Array.repeat 50#usize core.option.Option.None⟩⟩

structure Pending (K : Type) where
  state : registration.ServerRecordState
  kernel : K
  context : record_effects.SealFrameContext
  logical : ratchet.control.SendKey
  sequence : U64
  material : ratchet.RatchetMaterial

structure Response (K : Type) where
  candidate : pqxdh.ServerRegistrationCandidate
  binding : session.CompletedRegistrationBinding
  kernel : K
  ciphertext : Slice U8
  «prefix» : Std.Array U8 1293#usize
  assigned_id : Std.Array U8 8#usize

def native (interpret : K → Kernel) (pending : Pending K) : registration.ServerRecordAead :=
  ⟨pending.state, ⟨⟨interpret pending.kernel, pending.context, pending.logical, pending.sequence, pending.material⟩⟩⟩

def response (kernel : K) (value : registration.ServerResponseHash) : Response K :=
  ⟨value.candidate, value.binding, kernel, value.ciphertext, value.prefix, value.assigned_id⟩

def nativeResponse (interpret : K → Kernel) (value : Response K) : registration.ServerResponseHash :=
  ⟨value.candidate, value.binding, interpret value.kernel, value.ciphertext, value.prefix, value.assigned_id⟩

def program (pending : Pending K) : OracleComp Spec (RustM (core.result.Result (Response K) pqxdh.ServerState)) :=
  rust (response pending.kernel) <$>
    RegistrationServerRecordExecutor.fromAead (native (fun _ => emptyKernel) pending)

/-- The target-free template differs from the actual source pending only in its unread advanced kernel. -/
theorem native_template (interpret : K → Kernel) (pending : Pending K) :
    native interpret pending = RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.aead
      (native (fun _ => emptyKernel) pending) (interpret pending.kernel) := rfl

/-- Interpreting the private successful payload reconstructs the entire source result while preserving every other outcome. -/
theorem result_source (interpret : K → Kernel) (kernel : K) (outcome : RustM RegistrationServerRecordExecutor.Result) :
    rust (nativeResponse interpret) (rust (response kernel) outcome) =
      RegistrationNativePlatformPublicAdapterArchivalInitialSealKernel.result (interpret kernel) outcome := by
  cases outcome with
  | fail | div => rfl
  | ok value => cases value <;> rfl

/-- The complete original first-record suffix is exactly this executable private-payload program, before any effectful interpretation. -/
theorem program_source (interpret : K → Kernel) (pending : Pending K) :
    RegistrationServerRecordExecutor.fromAead (native interpret pending) =
      rust (nativeResponse interpret) <$> program pending := by
  rw [native_template, RegistrationNativePlatformPublicAdapterArchivalInitialSealProgram.fromAead,
    program, Functor.map_map]
  exact congrArg (fun f => f <$> RegistrationServerRecordExecutor.fromAead
    (native (fun _ => emptyKernel) pending)) (funext (result_source interpret pending.kernel)).symm

/-- The full native callback and writer poststate are retained under an arbitrary lawful stateful implementation. -/
theorem interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Spec m) (interpret : K → Kernel) (pending : Pending K) :
    simulateQ impl (RegistrationServerRecordExecutor.fromAead (native interpret pending)) =
      rust (nativeResponse interpret) <$> simulateQ impl (program pending) := by
  rw [program_source, simulateQ_map]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native_template' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native_template
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.result_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.result_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.interpreted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.interpreted
