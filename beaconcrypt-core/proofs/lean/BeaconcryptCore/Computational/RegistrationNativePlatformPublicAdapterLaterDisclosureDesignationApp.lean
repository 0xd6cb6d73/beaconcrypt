-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation
/-! APP fresh-byte baseline of the archival World client (A-FA-24, absorbed into A-FA-23).

This module discharges the Skeleton's `AppFreshHyp` for the hidden World client `LaterDisclosureWorldInterpreter.work` at the concrete codec `CborRawCanonicalBuild.canonical (ledgerCodec RegistrationNativeConcreteCodec.wire)`, for every route, every bound `n`, every runtime initializer and every target. Under random record keys the APP winning view (claimed fresh bytes on the selected target) has at most `256^-min` times the probability of the APP selector view.

* `app_fresh_hyp`: the proof follows `LaterDisclosureDesignation.fair_hyp`. The weighted bound passes through the startup bind and the KEM challenge preparation bind (`RegistrationNativeWeightedStartup.bind_weighted`); a failed startup gives false on both views, and every successful one runs the gated program at the configured Server key identifier (`LaterDisclosureDesignation.started_sender`), where `LaterDisclosureGatedFresh.native_fresh_bytes` gives the bound at any reached cache, cursor and private state. The record views are matched to the native events by `RegistrationNativeWeightedRecordView.native_winning` and `native_selection`.

No statement of this module has a premise. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp
open RegistrationNativePlatformPublicAdapterLaterDisclosureDesignation (codecD_eq wire_source started_sender)

section Clients
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {n : Nat} {KemSK P : Type} {ι : Type} {base : OracleSpec ι}
variable {R Error Value Out E : Type} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
variable (route : RawCtxServerRouting.SenderDecoder)
variable (claim : Value × Out → Option (Nat × Pqxdh.Bytes))
local notation "codecD" => CborRawCanonicalBuild.canonical
  (RegistrationNativeWire.ledgerCodec RegistrationNativeConcreteCodec.wire)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The APP fresh-byte baseline of the random-record view of the archival World client: exactly the Skeleton's `AppFreshHyp` as consumed by `app_of_hops`. No premise. -/
theorem app_fresh_hyp :
    RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.AppFreshHyp setup serverKeyId bounds budget codecD route
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.work (n := n) (KemSK := KemSK) configuration
        bounds first second budget previous ensureInit identityIndex serverKeyId)
      claim := by
  intro target
  rw [codecD_eq]
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureSkeleton.appView]
  rw [wire_source]
  simp only [ite_true, Bool.false_eq_true, ite_false, RegistrationNativeRecordPackage.ctx_source, work_unfold, workWith_unfold, Functor.map_map,
    ← prEvent_eq_evalDist_singleton _ true, CborRawRecordOriginFlatten.interpret_bind]
  apply RegistrationNativeWeightedStartup.bind_weighted
  rintro ⟨⟨⟨started, shell⟩, control⟩, secret⟩ reached
  cases started with
  | none =>
    simp [CborRawRecordOriginFlatten.interpret_pure, RegistrationNativeWeightedRecordView.winning,
      RegistrationNativeWeightedRecordView.selection, RegistrationNativeSelectedRecordTrace.viewSelected,
      RegistrationNativeSelectedRecordTrace.outcomeSelected, RegistrationNativeRecordPackage.nativeView]
  | some initial =>
    have sender := started_sender setup source ensureInit identityIndex serverKeyId _ _ route _ _ _ _ initial reached rfl
    simp only [CborRawRecordOriginFlatten.interpret_bind]
    rw [sender]
    apply RegistrationNativeWeightedStartup.bind_weighted
    rintro ⟨⟨⟨prepared, shell'⟩, control'⟩, secret'⟩ -
    have bound := RegistrationNativePlatformPublicAdapterLaterDisclosureGatedFresh.native_fresh_bytes setup
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) route
      (envOf configuration true initial target.1.val target.2.val prepared)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
      serverKeyId bounds budget
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public))
      claim target initial.created
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) shell' control' secret'
    simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.run, Functor.map_map,
      Function.comp_def, ← RegistrationNativeWeightedRecordView.native_winning,
      ← RegistrationNativeWeightedRecordView.native_selection, ← prEvent_eq_evalDist_singleton _ true] using bound

end Clients

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp.app_fresh_hyp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureDesignationApp.app_fresh_hyp
