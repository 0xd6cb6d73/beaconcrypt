-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Refinement.AdapterSealJoinBytes
/-! Equal-length alternatives use the same literal prefix-allocation request before either byte slice is copied. Their complete allocator state and Rust failure/divergence agree under the success-bit observation, without a new allocation-independence assumption. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAllocation
open BeaconcryptCore.Refinement
variable {m :Type→Type} [Monad m] [LawfulMonad m] {E :Type}

def publicResult (reply :RustM (Option (alloc.vec.Vec U8))) :RustM Bool :=Option.isSome <$>reply

/-- Actual source allocation failure, divergence and poststates coincide for equal-length inputs, before cryptographic sealing. -/
theorem equal_length
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (first left right :Slice U8) (capacity :Usize)
    (length :first.val.length+left.val.length=capacity.val) (same :left.val.length=right.val.length) :
    publicResult <$> (AdapterSealJoinBytes.join allocation first left).run=
      publicResult <$> (AdapterSealJoinBytes.join allocation first right).run :=by
  rw [AdapterSealJoinBytes.join_run allocation first left capacity length,
    AdapterSealJoinBytes.join_run allocation first right capacity (same ▸length)]
  simp only [map_bind,map_pure]
  apply bind_congr
  intro reply
  cases reply with
  | fail error | div=>rfl
  | ok result=>
    cases result <;>rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAllocation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAllocation.equal_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadAllocation.equal_length
