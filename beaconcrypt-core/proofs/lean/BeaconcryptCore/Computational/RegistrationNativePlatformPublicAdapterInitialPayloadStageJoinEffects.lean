-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageRecordEffects
/-! The actual fixed-two source byte join commutes with a lawful free-effect interpretation through overflow, failed reservation, Rust failure and divergence. The allocator is preserved, so its original external random draws remain explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageJoinEffects
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
variable {left right : Type → Type} [Monad left] [Monad right]
variable {F : {X : Type} → left X → right X} (hom : Cslib.IsMonadHom left right F)
variable {E A B : Type}
include hom

private def retain (work : RustT left A) : RustT right A := ⟨F work.run⟩

private theorem retain_pure (value : A) : retain (F := F) (pure value : RustT left A) = pure value := by
  apply RustT.ext
  exact hom.map_pure _

private theorem retain_lift (value : RustM A) :
    retain (F := F) (AdapterRecordRequestMonad.liftRust value : RustT left A) = AdapterRecordRequestMonad.liftRust value := by
  apply RustT.ext
  exact hom.map_pure _

private theorem retain_bind (work : RustT left A) (next : A → RustT left B) :
    retain (F := F) (work >>= next) = (retain (F := F) work >>= fun value => retain (F := F) (next value)) := by
  apply RustT.ext
  simp only [retain, RustT.run_bind, hom.map_bind]
  apply bind_congr
  intro result
  cases result with
  | ok value => rfl
  | fail error | div => exact hom.map_pure _

private theorem retain_reserve
    (allocation : alloc.vec.Vec U8 → Usize → left (RustM (core.result.Result Unit E)))
    (bytes : alloc.vec.Vec U8) (size : Usize) :
    retain (F := F) ((AdapterSealJoinBytes.operations allocation).reserve bytes size) =
      (AdapterSealJoinBytes.operations (fun vector capacity => F (allocation vector capacity))).reserve bytes size := by
  apply RustT.ext
  simp only [retain, AdapterSealJoinRequestMonad.Operations.reserve, hom.map_map]

/-- The complete actual source byte join retains every reservation, overflow and failure path under a lawful interpreter. -/
theorem join_map
    (allocation : alloc.vec.Vec U8 → Usize → left (RustM (core.result.Result Unit E)))
    (first second : Slice U8) :
    F (AdapterSealJoinBytes.join allocation first second).run =
      (AdapterSealJoinBytes.join (fun bytes size => F (allocation bytes size)) first second).run := by
  suffices same : AdapterSealJoinBytes.join (m := right) (fun bytes size => F (allocation bytes size)) first second =
      retain (left := left) (right := right) (F := F) (AdapterSealJoinBytes.join (m := left) allocation first second) by
    exact (congrArg RustT.run same).symm
  unfold AdapterSealJoinBytes.join AdapterSealJoinRequestExtraction.join
  simp only [AdapterSealJoinRequestMonad.Lifted.index, AdapterSealJoinRequestMonad.Lifted.len,
    AdapterSealJoinRequestMonad.Lifted.checkedAdd, AdapterSealJoinRequestMonad.Lifted.branch,
    AdapterSealJoinRequestMonad.Lifted.new, AdapterSealJoinRequestMonad.Lifted.resultOk,
    AdapterSealJoinRequestMonad.Lifted.extend, AdapterSealJoinRequestMonad.Lifted.fromResidual]
  simp only [retain_bind hom, retain_lift hom]
  iterate 4 (apply bind_congr; intro value)
  cases value with
  | Break residual => exact (retain_lift hom _).symm
  | Continue val =>
    simp only [retain_bind hom, retain_lift hom]
    iterate 4 (apply bind_congr; intro value)
    cases value with
    | Break residual => exact (retain_lift hom _).symm
    | Continue capacity =>
      simp only [retain_bind hom, retain_lift hom, retain_reserve hom]
      iterate 2 (apply bind_congr; intro value)
      rcases value with ⟨result, vector⟩
      iterate 2 (apply bind_congr; intro value)
      cases value with
      | Break residual => exact (retain_lift hom _).symm
      | Continue accepted => simp only [retain_bind hom, retain_lift hom, retain_pure hom]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageJoinEffects

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageJoinEffects.join_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadStageJoinEffects.join_map
