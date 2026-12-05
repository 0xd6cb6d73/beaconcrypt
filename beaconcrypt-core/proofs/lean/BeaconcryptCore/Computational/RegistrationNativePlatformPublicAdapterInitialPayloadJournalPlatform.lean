-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSealJournal
/-! Retaining a private operational journal commutes with the literal fallible fixed-two byte join, including length overflow and every reservation result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
variable {P E A B S : Type}

/-- Retain a private source journal across original platform probability and all native outcomes. -/
def lift (work : StateT P ProbComp A) : StateT (P × S) ProbComp A := fun before =>
  (fun result => (result.1, result.2, before.2)) <$> work.run before.1

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m]
    (value : X) (before : S) : (pure value : StateT S m X) before = pure (value, before) := rfl

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (before : S) :
    (work >>= next) before = (do let result ← work before; next result.1 result.2) := rfl

private def retain (work : RustT (StateT P ProbComp) A) : RustT (StateT (P × S) ProbComp) A :=
  ⟨lift work.run⟩

private theorem retain_pure (value : A) : retain (S := S) (pure value : RustT (StateT P ProbComp) A) = pure value := by
  apply RustT.ext
  funext before
  simp only [retain, RustT.run_pure, lift, StateT.run_pure, map_pure]
  rfl

private theorem retain_lift (value : RustM A) :
    retain (S := S) (AdapterRecordRequestMonad.liftRust value : RustT (StateT P ProbComp) A) = AdapterRecordRequestMonad.liftRust value := by
  apply RustT.ext
  funext before
  simp only [retain, RustT.run_liftRust, lift, StateT.run_pure, map_pure]
  rfl

private theorem retain_bind (work : RustT (StateT P ProbComp) A) (next : A → RustT (StateT P ProbComp) B) :
    retain (S := S) (work >>= next) = (retain work >>= fun value => retain (S := S) (next value)) := by
  apply RustT.ext
  funext before
  simp only [retain, RustT.run_bind, bind_apply, lift, StateT.run, map_bind, bind_map_left]
  apply bind_congr
  rintro ⟨result, after⟩
  cases result <;> simp only [lift, pure_apply, StateT.run, map_pure]

private theorem retain_reserve
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (bytes : alloc.vec.Vec U8) (size : Usize) :
    retain (S := S) ((AdapterSealJoinBytes.operations allocation).reserve bytes size) =
      (AdapterSealJoinBytes.operations (fun vector capacity => lift (S := S) (allocation vector capacity))).reserve bytes size := by
  apply RustT.ext
  funext before
  simp only [retain, AdapterSealJoinRequestMonad.Operations.reserve,
    lift, StateT.run_map, map_apply, Functor.map_map]

/-- The exact native joining computation retains the same private source journal, without a successful-allocation or no-overflow premise. -/
theorem join
    (allocation : alloc.vec.Vec U8 → Usize → StateT P ProbComp (RustM (core.result.Result Unit E)))
    (first second : Slice U8) :
    (AdapterSealJoinBytes.join (fun bytes size => lift (S := S) (allocation bytes size)) first second).run =
      lift (S := S) (AdapterSealJoinBytes.join allocation first second).run := by
  suffices same : AdapterSealJoinBytes.join (fun bytes size => lift (S := S) (allocation bytes size)) first second =
      retain (S := S) (AdapterSealJoinBytes.join allocation first second) by
    exact congrArg RustT.run same
  unfold AdapterSealJoinBytes.join AdapterSealJoinRequestExtraction.join
  simp only [AdapterSealJoinRequestMonad.Lifted.index, AdapterSealJoinRequestMonad.Lifted.len,
    AdapterSealJoinRequestMonad.Lifted.checkedAdd, AdapterSealJoinRequestMonad.Lifted.branch,
    AdapterSealJoinRequestMonad.Lifted.new, AdapterSealJoinRequestMonad.Lifted.resultOk,
    AdapterSealJoinRequestMonad.Lifted.extend, AdapterSealJoinRequestMonad.Lifted.fromResidual]
  simp only [retain_bind, retain_lift]
  iterate 4 (apply bind_congr; intro value)
  cases value with
  | Break residual => exact (retain_lift _).symm
  | Continue val =>
    simp only [retain_bind, retain_lift]
    iterate 4 (apply bind_congr; intro value)
    cases value with
    | Break residual => exact (retain_lift _).symm
    | Continue capacity =>
      simp only [retain_bind, retain_lift, retain_reserve]
      iterate 2 (apply bind_congr; intro value)
      rcases value with ⟨result, vector⟩
      iterate 2 (apply bind_congr; intro value)
      cases value with
      | Break residual => exact (retain_lift _).symm
      | Continue accepted => simp only [retain_bind, retain_lift, retain_pure]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform.join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadJournalPlatform.join
