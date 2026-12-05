-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedDispatcher
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
/-! The literal combined production-command experiment executes private-application initial challenges and current-source live reads in the same initialized mandatory-ML runtime. Exact source-prefix ordinal receipts are private. The complete ordinary test/fresh compiler is an additional high interface, not an assumption of this production base. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (Private)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects M)
variable [material :PublicWrapperPlatform.Material] [platform :PublicWrapperPlatform.Platform]
variable [ed :AdapterInitEdPrimitive.Operations]
variable {n :Nat} {KemSK P R A :Type}
section Configured
variable {I E Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
variable [primitives :AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators :AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto :CryptoOperations (RustT ProbComp)]
variable [originalLocal :LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers :ContainerOperations (RustT (StateT P ProbComp))]
variable {setup :PqxdhServerAuthExperiment.Setup base KemSK} {checks :PqxdhServerAuthExperiment.Checks}
variable (configuration :RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P:=P) (E:=E) (R:=R) (Error:=Error) (source:=source) setup checks)

abbrev Spec := RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec +
  RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK
abbrev SourceLog := RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev InitialPlatform := RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Platform R (P × SourceLog (n := n) (KemSK := KemSK) (R := R) (P := P))
abbrev ReadPlatform := RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Platform source KemSK
  (InitialPlatform (n := n) (KemSK := KemSK) (R := R) (P := P))

abbrev Platform := ReadPlatform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P) ×
  Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock

def sourceLog (before : InitialPlatform (n := n) (KemSK := KemSK) (R := R) (P := P)) : SourceLog (n := n) (KemSK := KemSK) (R := R) (P := P) := before.1.2

noncomputable def readInterpreter (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (M n KemSK R (ReadPlatform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.interpreter configuration.view configuration.views sourceLog
    (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit)

def initialPrivate (before : ReadPlatform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) : Private R := before.1.1.2
def apiHistory (before : ReadPlatform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK := before.1.2
def sourcePrefix (before : ReadPlatform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) :
    SourceLog (n := n) (KemSK := KemSK) (R := R) (P := P) := before.1.1.1.2
def attempt : (Spec (source := source) (KemSK := KemSK)).Domain →
    Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Attempt
  | .inl (.inr (.build session left right)) => some ⟨session, left, right⟩
  | _ => none
noncomputable def interpreter (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (M n KemSK R (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.interpreter initialPrivate apiHistory sourcePrefix attempt
    (readInterpreter configuration created bit)

variable [AdapterServerConstructorPrimitive.Standard]

noncomputable def initial (world : PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (previous : P) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) :=
  let stored := RegistrationNativePlatformPublicAdapterInitialPayloadExecution.initial world ready previous
  {stored with backend := (stored.backend.1, (((stored.backend.2, ⟨0, []⟩), []), none))}

noncomputable def productionProfile (identityIndex : Nat) (identifier : U64) (rng : R) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public →
      (RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK ×
        Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) → Bool) :
    StateT P ProbComp Bool := fun previous => do
  let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
    setup configuration.generator configuration.view previous identityIndex identifier rng
  match packet.val.1.ready with
  | none => pure (false, previous)
  | some ready =>
    (fun output => (decision ready.initial.public output, output.2.2.1.1.1.1.1)) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (interpreter configuration ready.initial.created bit) (adversary ready.initial.public))
        (initial packet.val.2 ready previous)

noncomputable def sampledProductionProfile (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public → Bool →
      (RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK ×
        Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) → Bool) :
    StateT P ProbComp Bool := fun previous => do
  let bit ←$ᵗ Bool
  productionProfile configuration identityIndex identifier rng bit adversary (fun publication output => decision publication bit output) previous

omit [AdapterServerConstructorPrimitive.Standard] in
/-- Removing only pre-dispatch clocks retains every actual read receipt, initial private trace, source event and terminal outcome. -/
theorem erase_dispatch (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) :
    RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run (simulateQ (interpreter configuration created bit) work) before =
    RegistrationNativePlatformPublicAdapterSourceRuntime.run (simulateQ (readInterpreter configuration created bit) work)
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.program_erase initialPrivate apiHistory sourcePrefix attempt
    (readInterpreter configuration created bit) work before

omit [AdapterServerConstructorPrimitive.Standard] in
/-- Erasing only the private dispatch and read-clock receipts recovers the same private-application/live-read source program, including the full source tape and all terminal outcomes. -/
theorem erase_chronology (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) :
    (fun result => RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome result)) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run (simulateQ (interpreter configuration created bit) work) before =
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
        (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
          (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit)) work)
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before)) := by
  have law := congrArg (fun action => RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome <$> action)
    (erase_dispatch configuration created bit work before)
  simp only [Functor.map_map] at law
  exact law.trans (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.program_erase configuration.view configuration.views sourceLog
    (RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.interpreter
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit) work
      (RegistrationNativePlatformPublicAdapterTraceLift.eraseStore before))

end Configured
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.erase_dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.erase_dispatch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.erase_chronology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.erase_chronology
