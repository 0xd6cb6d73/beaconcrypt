-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureRecordLift
import BeaconcryptCore.Computational.RegistrationNativeSelectiveRecordStartup
/-! The full actual archival World client keeps the original send/raw budget. Construction, ML generation, KEM preparation and the post phase add no record request; both known and hidden installation modes use the same record budget. Startup failures remain in the same program. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open PqxdhRecordLiftBudget (RecordKind WorldRecord recordBudget)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (startW workWith)
variable {n : Nat} {I KemSK P E : Type} {base : OracleSpec I}

/-- The exact World startup emits installation and coin requests only, even on every failure branch. -/
theorem startup_records (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) (kind : RecordKind) :
    (startW (n := n) setup source ensureInit identityIndex serverKeyId).IsQueryBoundP (WorldRecord kind) 0 := by
  unfold startW
  apply isQueryBoundP_bind (n := 0) (m := 0) (RegistrationNativeSelectiveRecordStartup.coins_record kind _)
  rintro ⟨_ | created, _⟩ _
  · trivial
  · apply isQueryBoundP_bind (n := 0) (m := 0) (RegistrationNativeSelectiveRecordStartup.coins_record kind _)
    rintro (_ | credential) _
    · trivial
    · apply isQueryBoundP_bind (n := 0) (m := 0)
      · simp [WorldRecord]
      · intro _ _
        apply isQueryBoundP_bind (n := 0) (m := 0) (RegistrationNativeSelectiveRecordStartup.coins_record kind _)
        intro initialized _
        split <;> trivial

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
variable {R Error Value Out : Type} {source : RegistrationNativeMldsa.Source}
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


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The full actual hidden or known archival World client uses only the original public record allowances. -/
theorem records_with
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInterface.Respects .P budget (first publication))
    (hidden : Bool) (target : Fin budget.accept × Fin budget.capacity) :
    PqxdhRecordLiftLaterWorlds.RecordBounded budget (RegistrationNativeRecordPackage.client
      (workWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId hidden target)) := by
  intro kind
  apply CborRecordWorldClient.client_bound
  rw [isQueryBoundP_map_iff]
  unfold workWith
  have cap : 0 + recordBudget budget kind = recordBudget budget kind := Nat.zero_add _
  rw [← cap]
  apply isQueryBoundP_bind (startup_records setup source ensureInit identityIndex serverKeyId kind)
  intro started _
  cases started with
  | none => trivial
  | some initial =>
    rw [← cap]
    apply isQueryBoundP_bind (RegistrationNativeSelectiveRecordStartup.coins_record kind _)
    intro prepared _
    unfold RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.program
    rw [← Nat.add_zero (recordBudget budget kind)]
    apply isQueryBoundP_bind
    · exact RegistrationNativePlatformGatedNativeRecordBounds.program
        (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.envOf configuration hidden initial target.1.val target.2.val prepared)
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.reserveA configuration.reserveFrame)
        setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        initial.public.serverKeyId bounds .P budget
        (RegistrationNativePlatformPublicAdapterInterface.compile .P (first initial.public))
        (RegistrationNativePlatformPublicAdapterInterface.compile_bound .P budget (first initial.public) (bounded initial.public))
        initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial) kind
    · intro outcome _
      exact RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep_record_bound setup.hmac
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.continuationA (second initial.public)) kind outcome

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_records

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.records_with' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.records_with
