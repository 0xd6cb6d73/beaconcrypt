-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterDispatcher
/-! The actual SDK common-packet execution is extended by current-field reads and chronological history. Original callbacks keep their actual source/private carrier; read replies are internally derived from that same carrier. This module supplies operational transport, not a secrecy assumption or a security theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel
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

abbrev Base := RegistrationNativePlatformExtractedSdkPublic.State
  (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)

abbrev State := Base (n := n) configuration created credential × History source KemSK

noncomputable def basePhysical (before : Base (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R P :=
  RegistrationNativePlatformPublicAdapterAuditLowModel.physical (n := n) configuration created credential before.1 before.2

noncomputable def physical (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (P × History source KemSK) :=
  let stored := basePhysical (n := n) configuration created credential before.1
  { stored with backend := (stored.backend.1, (stored.backend.2, before.2)) }

abbrev Spec := RegistrationNativePlatformPublicAdapterLowSpec.Spec +
  RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

noncomputable def handler : QueryImpl (Spec (source := source) (KemSK := KemSK))
    (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl query => fun before => (fun result => (result.1, (result.2, tick before.2))) <$>
      (RegistrationNativePlatformExtractedSdkPublic.handler
        (RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential)
        (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential)
        (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential) query).run before.1
  | .inr request => fun before =>
      let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1
      pure (reply, (before.1, note request reply before.2))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The native selected read is the literal field of the actual currently returned source objects. -/
theorem read_reply (request : Request) (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views request
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (physical (n := n) configuration created credential before)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1 := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source
    configuration.view configuration.views setup.joint created credential before.1.1.1 before.1.2.base request

/-- Each original callback or selected read has its literal source reply and complete physical poststate. -/
theorem query (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical (n := n) configuration created credential result.2)) <$>
      (handler (n := n) configuration created credential selected).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) selected)
        (physical (n := n) configuration created credential before) := by
  cases selected with
  | inl selected =>
    simp only [handler, StateT.run, Functor.map_map]
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.ordinary,
      RegistrationNativePlatformPublicAdapterTraceLift.run_annotate_lift]
    change _ = (fun result => (result.1, result.2.1, result.2.2, tick before.2)) <$>
      run (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created selected)
        (RegistrationNativePlatformPublicAdapterAuditLowModel.physical (n := n) configuration created credential before.1.1 before.1.2)
    rw [← RegistrationNativePlatformPublicAdapterDispatcher.query configuration created credential selected before.1,
      Functor.map_map]
    rfl
  | inr selected =>
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter,
      RegistrationNativePlatformPublicAdapterLiveDisclosure.read_step]
    simp only [handler, StateT.run, map_pure]
    rw [read_reply configuration created credential]
    rfl

/-- The maintained source carrier supplies the correspondence internally for every adaptive disclosure client. -/
theorem program (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical (n := n) configuration created credential result.2)) <$>
      (simulateQ (handler (n := n) configuration created credential) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created)) work)
        (physical (n := n) configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program
    (handler (n := n) configuration created credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
      (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created))
    (physical (n := n) configuration created credential) (query configuration created credential) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.read_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.read_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceModel.program
