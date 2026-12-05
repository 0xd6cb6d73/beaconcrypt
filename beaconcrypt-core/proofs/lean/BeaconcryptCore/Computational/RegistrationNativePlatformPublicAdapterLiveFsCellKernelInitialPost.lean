-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialActual
import BeaconcryptCore.Computational.PqxdhRecordLiftSeed
/-! Opaque post-first-record kernels for both actual initial directions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle Kernel nativeKernel)

/-- When the first initial half is protected, only its advanced opaque coordinate and the retained opposite half are stored. -/
def first (beacon : Bool) (other : RootOutput) : RustM Kernel :=
  if beacon then RefinedRatchet.from_counters RatchetMaterial 0#u64 1#u64 (.known (RawCtxFreshChainCut.concreteChain other)) (.lineage 1)
  else RefinedRatchet.from_counters RatchetMaterial 1#u64 0#u64 (.lineage 1) (.known (RawCtxFreshChainCut.concreteChain other))

/-- When the second initial half is protected, the first half's separately obtained next chain is known and the protected other direction stays opaque. -/
def second (beacon : Bool) (knownNext : RootOutput) : RustM Kernel :=
  if beacon then RefinedRatchet.from_counters RatchetMaterial 0#u64 1#u64 (.lineage 0) (.known (RawCtxFreshChainCut.concreteChain knownNext))
  else RefinedRatchet.from_counters RatchetMaterial 1#u64 0#u64 (.known (RawCtxFreshChainCut.concreteChain knownNext)) (.lineage 0)

/-- A retained first cell interprets to exactly the source post-record seed without revealing its advanced chain to the client. -/
theorem first_source (source : FixedHkdfSha512NoSaltSource) (beacon : Bool) (target other : RootOutput) (output : FullOutput) :
    nativeKernel source target [output] <$> first beacon other =
      (if beacon then PqxdhRecordLiftSeed.beaconKernel (nextChain output, other)
       else PqxdhRecordLiftSeed.serverKernel (nextChain output, other)) := by
  cases beacon <;> simp [first, PqxdhRecordLiftSeed.beaconKernel, PqxdhRecordLiftSeed.serverKernel,
    ConcreteRatchetKernel.from_counters, RefinedRatchet.from_counters]
  all_goals intro _ _ _ _
  all_goals rfl

/-- If the protected half is the second, actual first-direction advancement leaves that protected half opaque. -/
theorem second_source (source : FixedHkdfSha512NoSaltSource) (beacon : Bool) (target knownNext : RootOutput) :
    nativeKernel source target [] <$> second beacon knownNext =
      (if beacon then PqxdhRecordLiftSeed.beaconKernel (knownNext, target)
       else PqxdhRecordLiftSeed.serverKernel (knownNext, target)) := by
  cases beacon <;> simp [second, PqxdhRecordLiftSeed.beaconKernel, PqxdhRecordLiftSeed.serverKernel,
    ConcreteRatchetKernel.from_counters, RefinedRatchet.from_counters]
  all_goals intro _ _ _ _
  all_goals rfl

/-- The extracted first Server send retains exactly the first-half-protected post-record kernel, including an absent seal reply. -/
theorem server_first {Context Output : Type} (source : FixedHkdfSha512NoSaltSource)
    (target other : RootOutput) (output : FullOutput) (context : Context) (sealed : core.option.Option Output) :
    (do let entry ← PqxdhInitialReplyErasure.kernelOf false (RawCtxSelectedInitialConstructor.response64 (target ++ other))
        PqxdhRecordLiftSeed.sendOne entry (RawCtxKdfRequestTable.fullResponse output) context sealed) =
      (fun kernel => some (kernel, sealed)) <$> (nativeKernel source target [output] <$> first false other) := by
  rw [first_source]
  exact PqxdhRecordLiftSeed.server_source target other output context sealed

/-- The extracted first Beacon receive retains the matching first-half-protected kernel on an actual successful opening. -/
theorem beacon_first {Context Plaintext : Type} (source : FixedHkdfSha512NoSaltSource)
    (target other : RootOutput) (output : FullOutput) (context : Context) (plaintext : Plaintext) :
    (do let entry ← PqxdhInitialReplyErasure.kernelOf true (RawCtxSelectedInitialConstructor.response64 (target ++ other))
        PqxdhRecordLiftSeed.receiveOne entry (RawCtxKdfRequestTable.fullResponse output) context plaintext) =
      (fun kernel => some (kernel, core.option.Option.Some plaintext)) <$> (nativeKernel source target [output] <$> first true other) := by
  rw [first_source]
  exact PqxdhRecordLiftSeed.beacon_source target other output context plaintext

/-- Protecting the second half keeps it opaque while the first known direction advances in the actual Server source step. -/
theorem server_second {Context Output : Type} (source : FixedHkdfSha512NoSaltSource)
    (other target : RootOutput) (output : FullOutput) (context : Context) (sealed : core.option.Option Output) :
    (do let entry ← PqxdhInitialReplyErasure.kernelOf false (RawCtxSelectedInitialConstructor.response64 (other ++ target))
        PqxdhRecordLiftSeed.sendOne entry (RawCtxKdfRequestTable.fullResponse output) context sealed) =
      (fun kernel => some (kernel, sealed)) <$> (nativeKernel source target [] <$> second false (nextChain output)) := by
  rw [second_source]
  exact PqxdhRecordLiftSeed.server_source other target output context sealed

/-- The actual successful Beacon opening preserves the same opaque second half. -/
theorem beacon_second {Context Plaintext : Type} (source : FixedHkdfSha512NoSaltSource)
    (other target : RootOutput) (output : FullOutput) (context : Context) (plaintext : Plaintext) :
    (do let entry ← PqxdhInitialReplyErasure.kernelOf true (RawCtxSelectedInitialConstructor.response64 (other ++ target))
        PqxdhRecordLiftSeed.receiveOne entry (RawCtxKdfRequestTable.fullResponse output) context plaintext) =
      (fun kernel => some (kernel, core.option.Option.Some plaintext)) <$> (nativeKernel source target [] <$> second true (nextChain output)) := by
  rw [second_source]
  exact PqxdhRecordLiftSeed.beacon_source other target output context plaintext

#guard_full_output_values server_first includes [first_source, PqxdhRecordLiftSeed.server_source]
#guard_full_output_values beacon_first includes [first_source, PqxdhRecordLiftSeed.beacon_source]
#guard_full_output_values server_second includes [second_source, PqxdhRecordLiftSeed.server_source]
#guard_full_output_values beacon_second includes [second_source, PqxdhRecordLiftSeed.beacon_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.server_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.server_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.beacon_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.beacon_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.server_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.server_second

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.beacon_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.beacon_second
