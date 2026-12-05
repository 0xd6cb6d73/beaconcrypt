-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation

/-! The complete original Server service derives pending-kernel positivity from its actual schedule and supplies every initial-record, publication and insertion floor internally. None and every Rust failure/divergence/control reply remain present; no caller pending or lineage certificate is required. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService
open CtxRomAuth AdaptiveCtxReceive
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E : Type}

/-- The actual complete Server service supplies the reached positive pending kernel internally from its original schedule. -/
theorem service_floor (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (decode : RawDecoder)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (recordWriter : record_effects.RecordWriteRequest → StateT P ProbComp (RustM (core.option.Option (Slice U8))))
    (credential : RegistrationNativeMldsa.Credential source)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (control : pqxdh.ServerState) (reference : RegistrationNativeSecretWord.Key)
    (initial : RegistrationBoundKeySchedule.PublicInitial)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : Option (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) × State n source P KemSK)
    (reached : result ∈ support ((Build.service crypto decode allocation recordWriter credential writer control reference initial).run before)) :
    ServerFloorH result.2.1.1 := by
  simp only [Build.service, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨scheduled, called, continued⟩ := reached
  have actual := RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.schedule
    crypto (reference, initial) before held scheduled called
  cases outcome : scheduled.1 with
  | fail error =>
      rw [outcome] at continued
      change result ∈ support (pure (some (.fail error), scheduled.2) : OracleComp ServiceSpec _) at continued
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact actual.1
  | div =>
      rw [outcome] at continued
      change result ∈ support (pure (some .div, scheduled.2) : OracleComp ServiceSpec _) at continued
      simp only [support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact actual.1
  | ok outcomeValue =>
      rw [outcome] at continued
      cases outcomeValue with
      | Err previous =>
          change result ∈ support (pure (some (.ok (.Err previous)), scheduled.2) : OracleComp ServiceSpec _) at continued
          simp only [support_pure, Set.mem_singleton_iff] at continued
          subst result
          exact actual.1
      | Ok pending =>
          change result ∈ support ((Completion.fromInitial decode allocation recordWriter credential writer control pending).run scheduled.2) at continued
          exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.from_initial
            decode allocation recordWriter credential writer control pending (actual.2 pending outcome)
            scheduled.2 actual.1 result continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService.service_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService.service_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorService.service_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBirth.schedule,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInstallation.from_initial]
