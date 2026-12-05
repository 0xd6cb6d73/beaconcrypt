-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedDispatcher
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNativeFields
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedOrdinary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedBundle
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedAccept
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAcceptActualSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedEffects
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditedRefused
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterSourceExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterAuditLowModel
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error S A :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations] [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

open RegistrationNativePlatformPublicAdapterSourceEvents (Log State Outcome store outcome)
open RegistrationNativePlatformPublicAdapterSourceRuntime (embed run)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "PublicState" => RegistrationNativePlatformExtractedSdkPublic.State Private
local notation "physical" => RegistrationNativePlatformPublicAdapterAuditLowModel.physical (n := n) configuration created credential
local notation "handler" => RegistrationNativePlatformExtractedSdkPublic.handler Private
  (RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential)
  (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential)

/-- The exact current configuration derives each reached normal reply from its existing local totality contract. -/
theorem local_normal (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : PublicState)
    (packet : {value // value ∈ support
      (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential query before.1 before.2).step.sample}) :
    (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential query before.1 before.2).step.sourceReply packet.val =
      .ok (RegistrationNativePlatformExtractedSdkPublic.returned
        (RegistrationNativePlatformPublicAdapterDispatcher.calls configuration created credential query before.1 before.2) packet) :=
  RegistrationNativePlatformExtractedSdkPublic.returned_exact _ packet

/-- Every supported actual source outcome comes from the same common-packet execution and retains its maintained private carrier. This derives normality rather than assuming it for the run. -/
theorem terminal {A : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : PublicState)
    (result : RustM (A × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects R) ×
      (RegistrationNativePlatformSdkReification.Backend n KemSK × P))
    (supported : result ∈ support (run
      (simulateQ (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) work)
      (physical before.1 before.2))) :
    ∃ native : A × PublicState,
      native ∈ support ((simulateQ handler work).run before) ∧
      embed (native.1, physical native.2.1 native.2.2) = result := by
  rw [← RegistrationNativePlatformPublicAdapterDispatcher.program configuration created credential work before] at supported
  simpa only [support_map, Set.mem_image] using supported

/-- The initial source state and its private log share all actual object and backend coordinates. -/
noncomputable def initial (before : PublicState) (log : Log n KemSK R P) : State n KemSK R P :=
  {physical before.1 before.2 with backend := ((physical before.1 before.2).backend.1,
    ((physical before.1 before.2).backend.2, log))}

/-- Even with actual operation stages retained, every reached source terminal result reconstructs the same internally normal SDK execution. -/
theorem logged_terminal {A : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : PublicState) (log : Log n KemSK R P) (result : Outcome n KemSK R P A)
    (supported : result ∈ support (run
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
      (initial configuration created credential before log))) :
    ∃ native : A × PublicState,
      native ∈ support ((simulateQ handler work).run before) ∧
      embed (native.1, physical native.2.1 native.2.2) = outcome result := by
  apply terminal configuration created credential work before (outcome result)
  change outcome result ∈ support (run
    (simulateQ (RegistrationNativePlatformPublicAdapterDispatcher.interpreter configuration created) work)
    (store (initial configuration created credential before log)))
  rw [← RegistrationNativePlatformPublicAdapterLoggedDispatcher.program_erase configuration created work
    (initial configuration created credential before log)]
  rw [support_map]
  exact ⟨result, supported, rfl⟩

/-- Normality of the whole reached logged source run is a consequence of internally constructed local TotalStep receipts. -/
theorem logged_normal {A : Type} (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : PublicState) (log : Log n KemSK R P) (result : Outcome n KemSK R P A)
    (supported : result ∈ support (run
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
      (initial configuration created credential before log))) :
    ∃ returned, result.1 = .ok returned := by
  obtain ⟨native, _, same⟩ := logged_terminal configuration created credential work before log result supported
  exact ⟨_, (congrArg Prod.fst same).symm⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Exact classical source fields remain tied to owned native values even after the existing physical KEM-transcript normalization. -/
theorem physical_fields (before : PublicState) :
    RegistrationNativePlatformPublicAdapterArchivalCapture.fields configuration.view
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (physical before.1 before.2)) =
    RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields created before.1.1.1 := by
  exact RegistrationNativePlatformPublicAdapterArchivalNativeFields.fields_source configuration.view configuration.views
    setup.joint created credential before.1.1 before.2.base

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Physical normalization removes only the analysis KEM transcript; it retains the actual accept-generator archival scalar. -/
theorem physical_ephemeral (before : PublicState) :
    RegistrationNativePlatformPublicAdapterArchivalCapture.ephemeral (physical before.1 before.2).backend.1 =
      RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral before.1.1.1 := by
  exact RegistrationNativePlatformPublicAdapterArchivalNativeFields.ephemeral_source configuration.view configuration.views
    setup.joint created credential before.1.1 before.2.base

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.local_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.local_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.terminal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.logged_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.logged_terminal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.logged_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.logged_normal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.physical_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.physical_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.physical_ephemeral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalNormal.physical_ephemeral
