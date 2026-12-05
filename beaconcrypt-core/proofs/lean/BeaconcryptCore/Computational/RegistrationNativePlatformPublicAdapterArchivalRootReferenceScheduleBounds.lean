-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore
/-! The actual reference preparation performs at most the original initial KDF and one typed ratchet KDF. The bounds cover every optional reply, rejected result, panic and divergence; they are source query counts, not a bound on internal ideal-table sampling bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleBounds
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore (initial ratchet continueWith continueResult)

def records : QueryImpl RegistrationRecordPrimitives.Spec (OracleComp RegistrationRecordPrimitives.Spec) :=
  fun query => RegistrationRecordPrimitives.Spec.query query

/-- The literal typed ratchet preparation asks at most one record primitive on every reply path. -/
theorem ratchet_bound (pending : registration.ServerInitialSeal) :
    (ratchet records pending).IsTotalQueryBound 1 := by
  unfold ratchet
  cases requested : pending.request with
  | fail error | div => trivial
  | ok request =>
    change (records (.ratchetKdf request) >>= fun reply => pure (pending.resume reply)).IsTotalQueryBound 1
    simp only [records]
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨by decide, fun _ => trivial⟩

/-- The complete actual pre-AEAD schedule asks at most two record primitives, including unsuccessful initial or ratchet replies. -/
theorem initial_bound (pending : registration.ServerInitialKdf) :
    (initial records pending).IsTotalQueryBound 2 := by
  unfold initial
  cases requested : pending.request with
  | fail error | div => trivial
  | ok request =>
    change (records (.initialKdf request) >>= fun reply =>
      continueResult (pending.resume reply) (ratchet records)).IsTotalQueryBound 2
    simp only [records]
    rw [isTotalQueryBound_query_bind_iff]
    refine ⟨by decide, fun reply => ?_⟩
    cases outcome : pending.resume reply with
    | fail error | div => trivial
    | ok returned => cases returned with
      | Err previous => trivial
      | Ok next => exact ratchet_bound next

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleBounds

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleBounds.ratchet_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleBounds.ratchet_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleBounds.initial_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleBounds.initial_bound
