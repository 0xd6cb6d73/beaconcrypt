-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsLazyLineage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCore

/-! Read-candidate alias terms of the live forward-secrecy proof inside the hop losses.

A read reply of the client whose bytes equal a hidden chain is the one statistical alias of the lineage and initializer hops. It is already paid by the proved hop bounds: the finite-image term `2^-352` of the real child (preimage tester) and the delayed-guess term `qCand/2^256` of the hidden coordinate are summands of the lineage hop loss `LiveFsLazyLineage.hopLoss` (`lineLoss_read_alias`, the `lineLoss` of the lineage hop) and of the initializer core loss `LiveFsInitialCore.initCoreLoss` (`initialLoss_read_alias`, part of `initialLoss`). No further alias term is charged to these hops. -/

open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)

/-- The read-candidate alias terms (finite image `2^-352`, delayed guess `qCand/2^256`) are summands of the lineage hop loss. -/
theorem lineLoss_read_alias {ι : Type} {Other : OracleSpec ι} {Result : Type} (source : FixedHkdfSha512NoSaltSource)
    (hmac : HmacSha512) (start : RootOutput) (other : QueryImpl Other ProbComp)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.CellSpec + Other) Result)
    (ok : Result → Bool) (span : Result → Nat) (cands : Result → List RootOutput) (j stop qCand : Nat) :
    (2 ^ 352 : ℝ)⁻¹ + (qCand : ℝ) / (2 ^ 256 : ℝ) ≤
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hopLoss source hmac start other work ok span cands j stop
        qCand := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.hopLoss
  rw [add_assoc _ (2 ^ 352 : ℝ)⁻¹]
  refine le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) <;> exact abs_nonneg _

/-- The same read-candidate alias terms are summands of the initializer core loss. -/
theorem initialLoss_read_alias {ι : Type} {Other : OracleSpec ι} {Result : Type} (source : FixedHkdfSha512NoSaltSource)
    (hmac : HmacSha512) (other : QueryImpl Other ProbComp)
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveFsInitialCore.CellService.Spec + Other) Result)
    (stop : Direction → Nat) (ok : Result → Bool) (span : Direction → Result → Nat) (cands : Result → List RootOutput)
    (qCand : Nat) :
    ENNReal.ofReal ((2 ^ 352 : ℝ)⁻¹ + (qCand : ℝ) / (2 ^ 256 : ℝ)) ≤
      RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss source hmac other work stop ok span cands
        qCand := by
  unfold RegistrationNativePlatformPublicAdapterLiveFsInitialCore.initCoreLoss
    RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.coreLoss
  apply ENNReal.ofReal_le_ofReal
  rw [add_assoc _ (2 ^ 352 : ℝ)⁻¹]
  exact le_add_of_nonneg_left (add_nonneg
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initLoss_nonneg hmac _)
    (RegistrationNativePlatformPublicAdapterLiveFsInitialCoreGeneric.initLoss_nonneg hmac _))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.lineLoss_read_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.lineLoss_read_alias

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.initialLoss_read_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAliasClosure.initialLoss_read_alias
