-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceBirthOrigin

/-! A proof-only allowance records whether an actual sender lineage has not yet passed the selected position. The original send normalizer and returned kernel will supply its amortized step law, retaining exhaustion, refusal and full reached state. This local arithmetic is an internal composition tool, not a caller budget or a change to the runtime or nonce event. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (ChainH)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open CtxRomAuth AdaptiveCtxReceive
open RawCtxSelectedMessageKey (Slot)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- One unit remains only for the matching lineage at or before the selected ordinal. -/
def sendPotential (direction : Direction) (ordinal : Nat) : ChainH → Nat
  | (_, .known _) => 0
  | (lineage, .lineage index) => if lineage = direction ∧ index ≤ ordinal then 1 else 0

/-- The original start incurs the selected step only in its actual requested branch at that position. -/
def sendCharge (direction : Direction) (ordinal : Nat) :
    RawCtxChainSend.Start ChainH ChainH Slot RawCtxSourceSend.SealContext → Nat
  | .exhausted _ _ => 0
  | .requested pending => match pending.request with
    | (_, .known _) => 0
    | (lineage, .lineage index) => if lineage = direction ∧ index = ordinal then 1 else 0

/-- Advancing the actual lineage pays for its selected step and never restores a spent allowance. -/
theorem send_lineage_amortized (direction lineage : Direction) (ordinal index : Nat) :
    (if lineage = direction ∧ index = ordinal then 1 else 0) +
      sendPotential direction ordinal (lineage, .lineage (index + 1)) ≤
      sendPotential direction ordinal (lineage, .lineage index) := by
  simp only [sendPotential]
  split_ifs <;> simp_all
  omega

/-- The actual requested BOTH-chain send pays for its selected step from the SAME returned sender chain. -/
theorem record_requested_send_amortized (direction : Direction) (ordinal : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (pending : RawCtxChainSend.Kdf ChainH ChainH Slot RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
      (RawCtxChainSend.program (.requested pending))).run past).run before)) :
    sendCharge direction ordinal (.requested pending) +
      sendPotential direction ordinal result.1.1.1.send_chain ≤
      sendPotential direction ordinal pending.request := by
  cases requested : pending.request with
  | mk lineage handle =>
    cases handle with
    | known chain =>
      obtain ⟨next, advanced, _⟩ :=
        record_requested_send_known_next decode reserve pending lineage chain requested past before result supported
      rw [advanced]
      simp [sendCharge, requested, sendPotential]
    | lineage index =>
      have advanced :=
        (record_requested_send_lineage decode reserve pending lineage index requested past before result supported).1
      rw [advanced]
      simpa only [sendCharge, requested] using send_lineage_amortized direction lineage ordinal index

/-- The original total normalizer internally supplies the WHOLE actual send's amortized bound, including exhaustion. -/
theorem record_send_amortized (direction : Direction) (ordinal : Nat) (decode : RawDecoder)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
    (entry : Kernel) (context : RawCtxSourceSend.SealContext)
    (past : Frames) (before : State n source P KemSK)
    (result : ((Kernel × Option RawCtxSourceSend.Encrypted) × Frames) × State n source P KemSK)
    (supported : result ∈ support (((Component.Records.send decode reserve entry context).run past).run before)) :
    sendCharge direction ordinal (RawCtxChainSend.normalBegin entry context) +
      sendPotential direction ordinal result.1.1.1.send_chain ≤
      sendPotential direction ordinal entry.send_chain := by
  change result ∈ support (((simulateQ (Component.Records.sendLabels decode reserve)
    (RawCtxChainSend.program (RawCtxChainSend.normalBegin entry context))).run past).run before) at supported
  cases chosen : RawCtxChainSend.normalBegin entry context with
  | exhausted original saved =>
    have origin := normal_send_exhausted_origin entry context original saved chosen
    rw [chosen, record_exhausted_send_run] at supported
    simp only [support_pure, Set.mem_singleton_iff] at supported
    subst result
    simp [sendCharge, origin.1]
  | requested pending =>
    have origin := normal_send_requested_origin entry context pending chosen
    rw [chosen] at supported
    have loss := record_requested_send_amortized direction ordinal decode reserve pending past before result supported
    simpa only [chosen, origin.2.2] using loss

/-- The literal first S2B material and the two role sender chains share one selected-position allowance. -/
theorem root_lineage_credit_split (direction : Direction) (ordinal : Nat) :
    (if direction = .serverToBeacon ∧ ordinal = 0 then 1 else 0) +
      sendPotential direction ordinal (.serverToBeacon, .lineage 1) +
      sendPotential direction ordinal (.beaconToServer, .lineage 0) = 1 := by
  cases direction <;> cases ordinal <;> simp [sendPotential]

/-- The actual successful birth kernels internally supply that role-specific allowance split. -/
theorem birth_sender_credit_split (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (direction : Direction) (ordinal : Nat) (serverKernel beaconKernel : Kernel)
    (serverMaterial beaconMaterial : Slot)
    (serverSupported : some (RustM.ok serverKernel, serverMaterial) ∈ support
      (simulateQ cellQueries (prepareBirth crypto false .root)))
    (beaconSupported : some (RustM.ok beaconKernel, beaconMaterial) ∈ support
      (simulateQ cellQueries (prepareBirth crypto true .root))) :
    (if direction = .serverToBeacon ∧ ordinal = 0 then 1 else 0) +
      sendPotential direction ordinal serverKernel.send_chain +
      sendPotential direction ordinal beaconKernel.send_chain = 1 := by
  have server := birth_root_kernel_fields crypto false serverKernel serverMaterial serverSupported
  have beacon := birth_root_kernel_fields crypto true beaconKernel beaconMaterial beaconSupported
  rw [server.1, beacon.1]
  exact root_lineage_credit_split direction ordinal

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendPotential
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendCharge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendCharge
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_lineage_amortized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_lineage_amortized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_amortized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_amortized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_amortized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_amortized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_lineage_credit_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_lineage_credit_split

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_sender_credit_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_sender_credit_split

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendPotential excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.sendCharge excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_lineage_amortized excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_amortized includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.send_lineage_amortized, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_lineage, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_known_next]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_send_amortized includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_requested_send_amortized, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_requested_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.normal_send_exhausted_origin, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.record_exhausted_send_run]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_lineage_credit_split excludes [simulateQ]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_sender_credit_split includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.birth_root_kernel_fields, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_lineage_credit_split]
