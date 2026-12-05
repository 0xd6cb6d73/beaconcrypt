-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationBeaconSeed
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion
/-! The actual first Beacon opening can return its public completion and an opaque post-record kernel. This is a local source equation; it does not establish a whole-client hybrid or independence of message material. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen
open PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Kernel nativeKernel)
open RegistrationNativePlatformPublicAdapterArchivalInitialOpenCompletion (Completed outcome nativeCompleted)

/-- Replace only the successful native kernel with the supplied opaque kernel, preserving every public field and failure. -/
def conceal (kernel : Kernel) (result : RustM RegistrationBeaconRecordExecutor.Result) :
    RustM (core.result.Result (Completed Kernel) pqxdh.BeaconAborted) :=
  match result with
  | .ok (.Ok completed) => .ok (.Ok ⟨completed.control, completed.binding, kernel, completed.application⟩)
  | .ok (.Err aborted) => .ok (.Err aborted)
  | .fail error => .fail error
  | .div => .div

/-- The real record-opening program uses the actual public agreement and message material; no selected chain value enters the returned completion. -/
noncomputable def program (source : FixedHkdfSha512NoSaltSource)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (material : PqxdhDeploymentHiddenLayout.Material) (kernel : Kernel) :=
  conceal kernel <$> RegistrationBeaconSeed.publicProgram source descriptor material

private theorem restore_conceal (interpret : Kernel → ConcreteRatchetKernel) (kernel : Kernel)
    (result : RustM RegistrationBeaconRecordExecutor.Result) :
    outcome (nativeCompleted interpret) (conceal kernel result) =
      RegistrationBeaconSeed.replace (interpret kernel) result := by
  cases result with
  | fail error => rfl
  | div => rfl
  | ok value => cases value <;> rfl

/-- For any actual seed represented by the handle, all opening queries, refusals, errors and results are the literal source program after private restoration. -/
theorem program_source (source : FixedHkdfSha512NoSaltSource)
    (target : RootOutput) (cells : List FullOutput) (kernel : Kernel)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement)
    (material : PqxdhDeploymentHiddenLayout.Material) (seed : PqxdhRecordLiftSeed.Seed)
    (represented : PqxdhRecordLiftWorld.kernel .beacon seed = nativeKernel source target cells kernel) :
    RegistrationBeaconSeed.program source descriptor (PqxdhDeploymentHiddenLayout.joinOutput material seed) =
      outcome (nativeCompleted (nativeKernel source target cells)) <$> program source descriptor material kernel := by
  rw [RegistrationBeaconSeed.program_split, represented]
  simp only [program, Functor.map_map]
  apply map_congr
  intro result
  exact (restore_conceal _ _ result).symm

private theorem first_total (other : RootOutput) : ∃ kernel, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first true other = .ok kernel := ⟨_, rfl⟩
private theorem second_total (next : RootOutput) : ∃ kernel, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second true next = .ok kernel := ⟨_, rfl⟩

/-- The selected first initial half remains a lineage handle after the actual sequence-one opening. -/
noncomputable def firstKernel (other : RootOutput) : Kernel := (first_total other).choose
/-- The selected second initial half remains a lineage handle after the actual sequence-one opening. -/
noncomputable def secondKernel (next : RootOutput) : Kernel := (second_total next).choose

/-- The first selected direction needs only the real material and opposite initializer half; the advanced selected chain is retained as a handle. -/
theorem first_source (source : FixedHkdfSha512NoSaltSource) (target other : RootOutput)
    (output : FullOutput) (descriptor : RegistrationBeaconBoundSource.PublicAgreement) :
    RegistrationBeaconSeed.program source descriptor
      (PqxdhDeploymentHiddenLayout.joinOutput (material output) (nextChain output, other)) =
    outcome (nativeCompleted (nativeKernel source target [output])) <$>
      program source descriptor (material output) (firstKernel other) := by
  apply program_source
  have h := RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first_source source true target other output
  rw [(first_total other).choose_spec] at h
  simp only [Functor.map, bind_tc_ok, ite_true] at h
  have exactKernel := PqxdhRecordLiftWorld.kernel_exact .beacon (nextChain output, other)
  change PqxdhRecordLiftSeed.beaconKernel _ = _ at exactKernel
  exact RustM.ok.inj (exactKernel.symm.trans h.symm)

/-- The second selected direction remains opaque while the first direction advances using the real first message. -/
theorem second_source (source : FixedHkdfSha512NoSaltSource) (target next : RootOutput)
    (material : PqxdhDeploymentHiddenLayout.Material) (descriptor : RegistrationBeaconBoundSource.PublicAgreement) :
    RegistrationBeaconSeed.program source descriptor (PqxdhDeploymentHiddenLayout.joinOutput material (next, target)) =
    outcome (nativeCompleted (nativeKernel source target [])) <$>
      program source descriptor material (secondKernel next) := by
  apply program_source
  have h := RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second_source source true target next
  rw [(second_total next).choose_spec] at h
  simp only [Functor.map, bind_tc_ok, ite_true] at h
  have exactKernel := PqxdhRecordLiftWorld.kernel_exact .beacon (next, target)
  change PqxdhRecordLiftSeed.beaconKernel _ = _ at exactKernel
  exact RustM.ok.inj (exactKernel.symm.trans h.symm)

/-- The actual first-record controller, including its initial callback and shared mutable primitive state, factors through the first-half opaque opening program. -/
theorem actual_first {Auxiliary : Type} (source : FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (erased : Std.Array U8 227#usize)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (root : RootOutput) :
    RegistrationBeaconRecordExecutor.execute (Auxiliary := Auxiliary) source writer (RegistrationBeaconBoundSource.atRoot descriptor root) =
      simulateQ (RegistrationBeaconBoundSource.primitive source writer)
        (outcome (nativeCompleted (nativeKernel source (PqxdhServerAuthSendFactor.target source root)
          [(PqxdhServerAuthKeySchedule.fromRoot source root).1])) <$>
          program source descriptor (material (PqxdhServerAuthKeySchedule.fromRoot source root).1)
            (firstKernel (PqxdhServerAuthKeySchedule.fromRoot source root).2)) := by
  rw [RegistrationBeaconBoundSource.source_factor source writer erased,
    RegistrationBeaconSeed.program_source]
  congr 1
  have joined : PqxdhDeploymentHiddenLayout.joinOutput
      (material (PqxdhServerAuthKeySchedule.fromRoot source root).1)
      (nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1, (PqxdhServerAuthKeySchedule.fromRoot source root).2) =
      PqxdhServerAuthKeySchedule.fromRoot source root := by
    apply Prod.ext
    · change RawCtxKdfRequestTable.assemble (PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv (PqxdhServerAuthKeySchedule.fromRoot source root).1) = _
      exact RawCtxKdfRequestTable.assemble_parts _
    · rfl
  have localEq := first_source source (PqxdhServerAuthSendFactor.target source root)
    (PqxdhServerAuthKeySchedule.fromRoot source root).2 (PqxdhServerAuthKeySchedule.fromRoot source root).1 descriptor
  rw [joined] at localEq
  exact localEq

/-- The same actual initialized Beacon controller can instead protect its second initial direction without changing its opening callback or outcomes. -/
theorem actual_second {Auxiliary : Type} (source : FixedHkdfSha512NoSaltSource)
    (writer : RawCtxMixedShared.Writer) (erased : Std.Array U8 227#usize)
    (descriptor : RegistrationBeaconBoundSource.PublicAgreement) (root : RootOutput) :
    RegistrationBeaconRecordExecutor.execute (Auxiliary := Auxiliary) source writer (RegistrationBeaconBoundSource.atRoot descriptor root) =
      simulateQ (RegistrationBeaconBoundSource.primitive source writer)
        (outcome (nativeCompleted (nativeKernel source (PqxdhServerAuthKeySchedule.fromRoot source root).2 [])) <$>
          program source descriptor (material (PqxdhServerAuthKeySchedule.fromRoot source root).1)
            (secondKernel (nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1))) := by
  rw [RegistrationBeaconBoundSource.source_factor source writer erased,
    RegistrationBeaconSeed.program_source]
  congr 1
  have joined : PqxdhDeploymentHiddenLayout.joinOutput
      (material (PqxdhServerAuthKeySchedule.fromRoot source root).1)
      (nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1, (PqxdhServerAuthKeySchedule.fromRoot source root).2) =
      PqxdhServerAuthKeySchedule.fromRoot source root := by
    apply Prod.ext
    · change RawCtxKdfRequestTable.assemble (PqxdhProjectionCollisions.jointKdfStreamProjectionEquiv (PqxdhServerAuthKeySchedule.fromRoot source root).1) = _
      exact RawCtxKdfRequestTable.assemble_parts _
    · rfl
  have localEq := second_source source (PqxdhServerAuthKeySchedule.fromRoot source root).2
    (nextChain (PqxdhServerAuthKeySchedule.fromRoot source root).1)
    (material (PqxdhServerAuthKeySchedule.fromRoot source root).1) descriptor
  rw [joined] at localEq
  exact localEq

#guard_full_output_values actual_second includes [RegistrationBeaconBoundSource.source_factor, RegistrationBeaconSeed.program_source, second_source]
#guard_full_output_values actual_first includes [RegistrationBeaconBoundSource.source_factor, RegistrationBeaconSeed.program_source, first_source]
#guard_full_output_values first_source includes [program_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.first_source]
#guard_full_output_values second_source includes [program_source, RegistrationNativePlatformPublicAdapterLiveFsCellKernelInitialPost.second_source]
#guard_full_output_values program_source includes [RegistrationBeaconSeed.program_split, restore_conceal]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.conceal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.conceal
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.program
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.firstKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.firstKernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.secondKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.secondKernel
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.first_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.first_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.second_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.second_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.actual_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.actual_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.actual_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelBeaconOpen.actual_second
