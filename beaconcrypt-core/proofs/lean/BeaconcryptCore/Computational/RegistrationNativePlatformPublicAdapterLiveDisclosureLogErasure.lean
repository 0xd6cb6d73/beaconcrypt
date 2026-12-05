-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
/-! Erasing the private source-operation log retains every adaptive live disclosure reply and chronological history, actual objects, Rust outcome, shared primitive backend and external platform. The source log occupies the middle backend component, so this erasure also records the exact association of the two instrumentation layers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

abbrev Logged := RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Platform n KemSK R P source
abbrev Plain := P × History source KemSK

def eraseStore (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
    (Logged (n := n) (KemSK := KemSK) (R := R) (P := P) (source := source))) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Plain (KemSK := KemSK) (P := P) (source := source)) :=
  { before with backend := (before.backend.1, before.backend.2.1.1, before.backend.2.2) }

def eraseOutcome (output : RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Outcome n KemSK R P A source) :
    RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK × Plain (KemSK := KemSK) (P := P) (source := source)) :=
  (output.1, output.2.1, output.2.2.1.1, output.2.2.2)

/-- Original callbacks and selected reads preserve their literal replies when only the private source log is erased. -/
theorem query (selected : (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Spec
    (source := source) (KemSK := KemSK)).Domain)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (Logged (n := n) (KemSK := KemSK) (R := R) (P := P) (source := source))) :
    eraseOutcome <$> run (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter
      configuration.view configuration.views
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) selected) before =
    run (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
      (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) selected) (eraseStore before) := by
  cases selected with
  | inl selected =>
    simp only [RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.ordinary,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift, Functor.map_map]
    have original := RegistrationNativePlatformPublicAdapterLoggedDispatcher.query_erase
      configuration created selected (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)
    have observed := congrArg (fun computation =>
      (fun result => (result.1, result.2.1, result.2.2, tick before.backend.2.2)) <$> computation) original
    simp only [Functor.map_map] at observed
    exact observed
  | inr selected =>
    rfl

/-- Erasure composes through arbitrary adaptive clients; fail and divergence preserve the terminal source backend and history. -/
theorem program
    (work : OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.Spec
      (source := source) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (Logged (n := n) (KemSK := KemSK) (R := R) (P := P) (source := source))) :
    eraseOutcome <$> run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter
      configuration.view configuration.views
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created)) work) before =
    run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
      (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created)) work) (eraseStore before) := by
  induction work using OracleComp.inductionOn generalizing before with
  | pure value =>
    simp only [simulateQ_pure, RegistrationNativePlatformPublicAdapterSourceRuntime.run_pure, map_pure]
    rfl
  | query_bind selected next ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind,
      RegistrationNativePlatformPublicAdapterSourceRuntime.run_bind, map_bind]
    rw [← query configuration created selected before, bind_map_left]
    apply bind_congr
    rintro ⟨reply, after⟩
    cases reply with
    | fail error | div => rfl
    | ok pair => exact ih pair.1 (RegistrationNativePlatformPublicAdapterSourceRuntime.join pair.2 after)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLogErasure.program
