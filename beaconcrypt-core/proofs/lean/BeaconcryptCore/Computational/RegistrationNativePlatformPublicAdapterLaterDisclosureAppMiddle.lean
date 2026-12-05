-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditFinalObservers
/-! APP middle hop of the archival later-disclosure skeleton (A-FA-21b).

The skeleton's `LaterDisclosureSkeleton.AppMiddleHyp` asks for a two-sided Boolean distance between the APP intermediate game and the APP record view of the World client under real record keys. The available ingredients give the false (selector) bit in both directions but the true (winning) bit only in one direction: `LaterDisclosureAppKnown.app_known_world_true` is an inequality, because the APP winning view does not check the decision's `Pinned` conjunct. This module therefore adds the one-sided variant `AppMiddleHyp'` of the skeleton: for the winning bit the intermediate game is at most the record view plus the loss, and for the selector bit the record view is at most the intermediate game plus the loss. These are exactly the two directions that the APP endpoint, an upper bound, consumes.

`app_of_hops'` is `LaterDisclosureSkeleton.app_of_hops` with `AppMiddleHyp'` in place of `AppMiddleHyp`: same premises otherwise and literally the same conclusion, through `HybridArithmetic.app_of_cover` and a one-sided per-target sandwich.

`app_middle_hyp'` discharges `AppMiddleHyp'` at the concrete instantiation: codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)`, route `RegistrationNativePlatformPublicAdapterRouting.route`, World client `LaterDisclosureWorldInterpreter.work` (the hidden run of A-FA-19), intermediate game `LaterDisclosurePrefix.appMid` and loss `LaterDisclosureKeyStage.appLoss`. It chains the APP key hop `LaterDisclosureKeyStage.app_key_hop` (intermediate game to APP entry game), the known-World facts `app_known_world_true` and `app_known_world_false` (entry game to the APP view of the ghost run) and the exact known/hidden equality `LaterDisclosureHiddenAudit.known_hidden_app_eq` (ghost run to the actual hidden run), so the hidden step costs nothing and no hidden-recovery term appears in the loss. The only premises are the existing source key-schedule correctness `SourceFullCorrect` and the original public budget `bounded`. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open PqxdhRecordLiftInterface (WorldSpec)
open RegistrationNativeRecordPackage (View client ctx)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEvents (appBroad appShare)
open RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton (appView RecordHyp AppCoverHyp AppMassHyp AppPrefixHyp
  AppFreshHyp appRecordLoss app_record_hop)

/-! ### One-sided APP middle hop and the composition (skeleton context) -/

/-- Per-target APP sandwich with a one-sided middle hop: the true bit needs only `mid ≤ world + loss`, the false bit only `world ≤ mid + loss`. -/
private theorem app_target_of_hops' (real mid world ideal : Bool → ProbComp Bool)
    (prefixLoss middleLoss recordLoss : Bool → ℝ≥0∞) (base : ℝ≥0∞)
    (prefixHop : ∀ w, ENNReal.ofReal ((real w).boolDistance (mid w)) ≤ prefixLoss w)
    (middleTrue : 𝒟[mid true] {true} ≤ 𝒟[world true] {true} + middleLoss true)
    (middleFalse : 𝒟[world false] {true} ≤ 𝒟[mid false] {true} + middleLoss false)
    (recordHop : ∀ w, ENNReal.ofReal ((world w).boolDistance (ideal w)) ≤ recordLoss w)
    (fresh : 𝒟[ideal true] {true} ≤ base * 𝒟[ideal false] {true}) :
    𝒟[real true] {true} ≤ base * 𝒟[real false] {true} + (prefixLoss true + middleLoss true + recordLoss true) +
      base * (prefixLoss false + middleLoss false + recordLoss false) := by
  have prefixTrue := (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ (prefixHop true)).1
  have prefixFalse := (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ (prefixHop false)).2
  have recordTrue := (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ (recordHop true)).1
  have recordFalse := (RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _ (recordHop false)).2
  have idealFalse : 𝒟[ideal false] {true} ≤
      𝒟[real false] {true} + (prefixLoss false + middleLoss false + recordLoss false) :=
    calc
      𝒟[ideal false] {true} ≤ 𝒟[world false] {true} + recordLoss false := recordFalse
      _ ≤ 𝒟[mid false] {true} + middleLoss false + recordLoss false := add_le_add middleFalse le_rfl
      _ ≤ 𝒟[real false] {true} + prefixLoss false + middleLoss false + recordLoss false :=
        add_le_add (add_le_add prefixFalse le_rfl) le_rfl
      _ = _ := by ring
  calc
    𝒟[real true] {true} ≤ 𝒟[mid true] {true} + prefixLoss true := prefixTrue
    _ ≤ 𝒟[world true] {true} + middleLoss true + prefixLoss true := add_le_add middleTrue le_rfl
    _ ≤ 𝒟[ideal true] {true} + recordLoss true + middleLoss true + prefixLoss true :=
      add_le_add (add_le_add recordTrue le_rfl) le_rfl
    _ ≤ base * (𝒟[real false] {true} + (prefixLoss false + middleLoss false + recordLoss false)) + recordLoss true +
        middleLoss true + prefixLoss true :=
      add_le_add (add_le_add (add_le_add (fresh.trans (mul_le_mul' le_rfl idealFalse)) le_rfl) le_rfl) le_rfl
    _ = _ := by ring

section Skeleton
variable {I KemSK P E R Error Value Out Reader Response EA : Type} {base : OracleSpec I}
variable {source : RegistrationNativeMldsa.Source} {size : Nat}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (budget : PqxdhDeploymentInterface.Budget)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
variable (fallback : CtxNonceAeadIntCtxt.ModifiedNonceAeadForgery)
variable (work : Target budget → OracleComp (WorldSpec size) (RegistrationNativeEntropyRun.Outcome EA (Value × Out)))
variable (bill : Target budget → PqxdhRecordLiftCtxProtocolBounds.BudgetKind → Nat)
local notation "base256" => ((256 ^ bounds.min : Nat) : ℝ≥0∞)⁻¹

section AppRecord
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
variable (appMid : Target budget → Bool → ProbComp Bool) (appMiddleLoss : Target budget → Bool → ℝ≥0∞)

/-- One-sided APP middle hop: for the winning bit the intermediate game is at most the APP record view of the World client under real record keys plus `appMiddleLoss`, and for the selector bit the record view is at most the intermediate game plus `appMiddleLoss`. These are the two directions the APP upper bound uses. -/
def AppMiddleHyp' : Prop := ∀ target : Target budget,
  𝒟[appMid target true] {true} ≤
      𝒟[appView setup serverKeyId budget claim target true <$>
        RegistrationNativeRecordViewCrypto.real setup codec route (work target)] {true} + appMiddleLoss target true ∧
    𝒟[appView setup serverKeyId budget claim target false <$>
        RegistrationNativeRecordViewCrypto.real setup codec route (work target)] {true} ≤
      𝒟[appMid target false] {true} + appMiddleLoss target false
end AppRecord

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable [AdapterServerConstructorPrimitive.Standard]
variable {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (rng : R)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (previous : P)
variable (edFallback : PqxdhDynamicIdentityRouting.DynamicForgery) (ordinaryFallback : PqxdhJointIdentity.Forgery)
local notation "originTerm" => RegistrationNativePlatformPublicAdapterFullOutputSecurity.originLoss configuration identityIndex
  serverKeyId bounds first budget previous edFallback ordinaryFallback

section App
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
variable (appMid : Target budget → Bool → ProbComp Bool) (appPrefixLoss appMiddleLoss : Target budget → Bool → ℝ≥0∞)
local notation "appBroadOf" => appBroad configuration identityIndex serverKeyId rng bounds first second budget previous claim

/-- `LaterDisclosureSkeleton.app_of_hops` with the one-sided middle hop `AppMiddleHyp'`: the same premises otherwise and the same conclusion (origin loss once, one fresh-byte baseline `256^-min`, per-target losses at weight 1 and `256^-min`). -/
theorem app_of_hops' (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (cover : AppCoverHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous
      edFallback ordinaryFallback claim)
    (mass : AppMassHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous claim)
    (prefixHop : AppPrefixHyp setup serverKeyId bounds budget configuration identityIndex rng first second previous
      claim appMid appPrefixLoss)
    (middleHop : AppMiddleHyp' setup serverKeyId budget codec route work claim appMid appMiddleLoss)
    (records : RecordHyp budget codec route work bill)
    (fresh : AppFreshHyp setup serverKeyId bounds budget codec route work claim) :
    𝒟[appBroadOf] {true} ≤ originTerm + base256 +
      (∑ target : Target budget, (appPrefixLoss target true + appMiddleLoss target true +
        appRecordLoss setup serverKeyId budget codec route fallback work bill claim target true)) +
      base256 * ∑ target : Target budget, (appPrefixLoss target false + appMiddleLoss target false +
        appRecordLoss setup serverKeyId budget codec route fallback work bill claim target false) :=
  RegistrationNativePlatformPublicAdapterHybridArithmetic.app_of_cover
    (𝒟[appBroadOf] {true}) (fun target winning => 𝒟[appShare configuration identityIndex serverKeyId rng bounds first second
      budget previous claim target winning] {true}) originTerm base256
    (fun target winning => appPrefixLoss target winning + appMiddleLoss target winning +
      appRecordLoss setup serverKeyId budget codec route fallback work bill claim target winning)
    cover mass fun target =>
      app_target_of_hops' (appShare configuration identityIndex serverKeyId rng bounds first second budget previous claim target)
        (appMid target)
        (fun winning => appView setup serverKeyId budget claim target winning <$>
          RegistrationNativeRecordViewCrypto.real setup codec route (work target))
        (fun winning => appView setup serverKeyId budget claim target winning <$>
          ctx (fun _ => .random) setup codec route (work target))
        (appPrefixLoss target) (appMiddleLoss target)
        (appRecordLoss setup serverKeyId budget codec route fallback work bill claim target) base256
        (prefixHop target) (middleHop target).1 (middleHop target).2
        (app_record_hop setup serverKeyId budget codec route fallback work bill claim correct records target) (fresh target)
end App
end Skeleton

/-! ### The instantiation -/

section Instance
variable {I KemSK P E R Error Value Out : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
local notation "cap" => budget.cap 4 + budget.cap 5
local notation "codecD" => CborRawCanonicalBuild.canonical
  (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)
local notation "routeD" => RegistrationNativePlatformPublicAdapterRouting.route

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The one-sided APP middle hop at the concrete codec, route, hidden World client, intermediate game `LaterDisclosurePrefix.appMid` and key-stage loss `LaterDisclosureKeyStage.appLoss`, from the APP key hop, the known-World APP facts and the exact known/hidden APP equality. -/
theorem app_middle_hyp' (correct : PqxdhFullSecretInputKdf.SourceFullCorrect setup.source setup.hmac)
    (bounded : ∀ publication,
      RegistrationNativePlatformPublicAdapterInterface.Respects PqxdhDeploymentInterface.Mode.P budget (first publication)) :
    AppMiddleHyp' setup serverKeyId budget codecD routeD
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := cap) configuration bounds first second
        budget previous (pure true) identityIndex serverKeyId)
      claim
      (RegistrationNativePlatformPublicAdapterLaterDisclosurePrefix.appMid configuration identityIndex serverKeyId bounds first
        second budget previous claim)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.appLoss configuration identityIndex serverKeyId bounds
        first second budget previous claim) := by
  intro target
  have keyTrue := RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _
    (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.app_key_hop configuration identityIndex serverKeyId bounds
      first second budget previous claim correct bounded target true)
  have keyFalse := RegistrationNativePlatformPublicAdapterHybridArithmetic.close_of_boolDistance _ _ _
    (RegistrationNativePlatformPublicAdapterLaterDisclosureKeyStage.app_key_hop configuration identityIndex serverKeyId bounds
      first second budget previous claim correct bounded target false)
  have worldTrue := RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.app_known_world_true configuration bounds
    first second budget previous identityIndex serverKeyId claim bounded target
  have worldFalse := (RegistrationNativePlatformPublicAdapterLaterDisclosureAppKnown.app_known_world_false configuration bounds
    first second budget previous identityIndex serverKeyId claim target).evalDist_eq
  have hiddenTrue := (RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_app_eq configuration
    bounds first second budget previous identityIndex serverKeyId bounded claim target true).evalDist_eq
  have hiddenFalse := (RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.known_hidden_app_eq configuration
    bounds first second budget previous identityIndex serverKeyId bounded claim target false).evalDist_eq
  rw [hiddenTrue] at worldTrue
  rw [hiddenFalse] at worldFalse
  constructor
  · exact keyTrue.1.trans (add_le_add worldTrue le_rfl)
  · rw [← worldFalse]
    exact keyFalse.2
end Instance

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.AppMiddleHyp'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.AppMiddleHyp'

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_of_hops'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_of_hops'

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_middle_hyp'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureAppMiddle.app_middle_hyp'
