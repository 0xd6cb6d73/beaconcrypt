-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceSendProgress

/-! The actual total send normalizer keeps the original entering kernel/context and derives from that kernel's send chain. The existing exact normalBegin law supplies the origin internally; no caller must assume that a requested branch was produced. Actual whole-send progress is composed from its exhausted/requested cases. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- The actual start records the same entering kernel/context and its original send chain. -/
def SendStartOrigin {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context) :
    RawCtxChainSend.Start Send Receive Material Context → Prop
  | .exhausted original saved => original = entry ∧ saved = context
  | .requested pending => pending.entry = entry ∧ pending.context = context ∧ pending.request = entry.send_chain

private theorem begin_send_start_origin {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context)
    (start : RawCtxChainSend.Start Send Receive Material Context)
    (began : RawCtxChainSend.beginSend entry context = ok start) : SendStartOrigin entry context start := by
  unfold RawCtxChainSend.beginSend at began
  simp only [Bind.bind, Aeneas.Std.bind] at began
  repeat' split at began
  all_goals simp_all [SendStartOrigin]
  all_goals subst start
  all_goals simp

/-- The existing exact total normalizer internally supplies the original-kernel and context association. -/
theorem normal_send_start_origin {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context) :
    SendStartOrigin entry context (RawCtxChainSend.normalBegin entry context) :=
  begin_send_start_origin entry context (RawCtxChainSend.normalBegin entry context)
    (RawCtxChainSend.normalBegin_exact entry context)

/-- The actual requested normalizer branch supplies its original kernel/context/chain fields internally. -/
theorem normal_send_requested_origin {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context)
    (pending : RawCtxChainSend.Kdf Send Receive Material Context)
    (chosen : RawCtxChainSend.normalBegin entry context = .requested pending) :
    pending.entry = entry ∧ pending.context = context ∧ pending.request = entry.send_chain := by
  have origin := normal_send_start_origin entry context
  rw [chosen] at origin
  exact origin

/-- The actual exhausted normalizer branch retains the original kernel/context. -/
theorem normal_send_exhausted_origin {Send Receive Material Context : Type}
    (entry : RefinedRatchet Send Receive Material) (context : Context)
    (original : RefinedRatchet Send Receive Material) (saved : Context)
    (chosen : RawCtxChainSend.normalBegin entry context = .exhausted original saved) :
    original = entry ∧ saved = context := by
  have origin := normal_send_start_origin entry context
  rw [chosen] at origin
  exact origin

open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The WHOLE actual send either keeps its original lineage on exhaustion or commits exactly the next ordinal. -/
theorem record_send_lineage_progress (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (direction : Direction) (index : Nat) (lineage : entry.send_chain = (direction, .lineage index))
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    result.1.1.1.send_chain = entry.send_chain ∨
      result.1.1.1.send_chain = (direction, .lineage (index + 1)) := by
  change result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
    (RawCtxChainSend.program (RawCtxChainSend.normalBegin entry context))).run past).run before) at supported
  cases chosen : RawCtxChainSend.normalBegin entry context with
  | exhausted original saved =>
    have origin := normal_send_exhausted_origin entry context original saved chosen
    rw [chosen, record_exhausted_send_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Or.inl (congrArg (fun kernel => kernel.send_chain) origin.1)
  | requested pending =>
    have origin := normal_send_requested_origin entry context pending chosen
    rw [chosen] at supported
    exact Or.inr (record_requested_send_lineage decode reserve pending direction index
      (origin.2.2.trans lineage) past before result supported).1

/-- The WHOLE actual send keeps a known chain known, including every refused or exhausted result. -/
theorem record_send_known_next (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (direction : Direction) (chain : ratchet.RatchetChain) (known : entry.send_chain = (direction, .known chain))
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    ∃ next, result.1.1.1.send_chain = (direction, .known next) := by
  change result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
    (RawCtxChainSend.program (RawCtxChainSend.normalBegin entry context))).run past).run before) at supported
  cases chosen : RawCtxChainSend.normalBegin entry context with
  | exhausted original saved =>
    have origin := normal_send_exhausted_origin entry context original saved chosen
    rw [chosen, record_exhausted_send_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact ⟨chain, (congrArg (fun kernel => kernel.send_chain) origin.1).trans known⟩
  | requested pending =>
    have origin := normal_send_requested_origin entry context pending chosen
    rw [chosen] at supported
    obtain ⟨next, reached, _⟩ := record_requested_send_known_next decode reserve pending direction chain
      (origin.2.2.trans known) past before result supported
    exact ⟨next, reached⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.SendStartOrigin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.SendStartOrigin
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_start_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_start_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_exhausted_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_exhausted_origin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_lineage_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_lineage_progress

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_known_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_known_next

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.SendStartOrigin excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_start_origin includes [BeaconcryptCore.Computational.RawCtxChainSend.normalBegin_exact]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_start_origin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_exhausted_origin includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_start_origin]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_lineage_progress includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_lineage, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_exhausted_send_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_known_next includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_known_next, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_exhausted_send_run]
