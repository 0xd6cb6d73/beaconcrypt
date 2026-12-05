-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterExecution
/-! A named analysis-only live-disclosure extension of the actual current initialized source execution. It retains mandatory ML authentication, returned source objects, caller RNG, shared primitive caches and persistent platform. No-disclosure embeddings of canonical ledger clients recover the original canonical profile exactly. The extended client may adapt to selected live-field replies; deleting replies from a disclosure-dependent client is not asserted to produce an original client. This module proves operational compatibility, not forward secrecy. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (Objects)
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
variable [AdapterServerConstructorPrimitive.Standard]

abbrev Spec := RegistrationNativePlatformPublicAdapterLowSpec.Spec +
  RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

abbrev Platform (n : Nat) (KemSK R P : Type) (source : RegistrationNativeMldsa.Source) :=
  (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) ×
    RegistrationNativePlatformPublicAdapterLiveDisclosure.History source KemSK

abbrev Outcome (n : Nat) (KemSK R P A : Type) (source : RegistrationNativeMldsa.Source) :=
  RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK × Platform n KemSK R P source)

noncomputable def initial (world : PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (previous : P) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R (Platform n KemSK R P source) :=
  let stored := RegistrationNativePlatformPublicAdapterExecution.initial world ready previous
  { stored with backend := (stored.backend.1, (stored.backend.2, ⟨0, []⟩)) }

/-- The network client receives only its ordinary result and selected live-read replies; final private state is reserved for the mathematical observer. -/
noncomputable def profile (identityIndex : Nat) (identifier : U64) (rng : R)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public → Outcome n KemSK R P A source → Bool) : StateT P ProbComp Bool :=
  fun previous => do
    let packet ← RegistrationNativePlatformPublicAdapterInitializationPhysical.sample (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng
    match packet.val.1.ready with
    | none => pure (false, previous)
    | some ready =>
      (fun output => (decision ready.initial.public output, output.2.2.1.1)) <$>
        RegistrationNativePlatformPublicAdapterSourceRuntime.run
          (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.interpreter configuration.view configuration.views
            (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created))
            (adversary ready.initial.public))
          (initial packet.val.2 ready previous)

/-- Embedding an original canonical client makes no disclosure calls and recovers the exact canonical initialized profile and original observation. -/
theorem profile_no_disclosure {Value : Type}
    (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (decision : RegistrationNativeExperiment.Public → (Value × RegistrationNativeLedger.State) →
      RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P → Bool) :
    profile (n := n) configuration identityIndex identifier rng
      (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosure.embed
        RegistrationNativePlatformPublicAdapterLowSpec.Spec)
        (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode adversary publication))
      (fun publication output =>
        (RegistrationNativePlatformPublicAdapterExecution.observe decision publication
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1) =
      RegistrationNativePlatformPublicAdapterExecution.profile (n := n) configuration
        identityIndex identifier rng bounds mode adversary decision := by
  funext previous
  unfold profile RegistrationNativePlatformPublicAdapterExecution.profile
  apply bind_congr
  rintro ⟨⟨⟨constructor, choice⟩, world⟩, supported⟩
  cases choice with
  | none => rfl
  | some ready =>
    dsimp only
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosure.embedded_program]
    have erased := RegistrationNativePlatformPublicAdapterLiveDisclosure.program_no_disclosure
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration ready.initial.created)
      (RegistrationNativePlatformPublicAdapterLedgerExecution.work (setup := setup) bounds mode adversary ready.initial.public)
      (initial world ready previous)
    have observed := congrArg (fun computation =>
      RegistrationNativePlatformPublicAdapterExecution.observe decision ready.initial.public <$> computation) erased
    simp only [Functor.map_map] at observed
    exact observed

/-- The high interface preserves the original mode, ordinary test/fresh callbacks, and ledger while admitting live reads between adaptive public queries. -/
noncomputable def modeProfile (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode) A)
    (decision : RegistrationNativeExperiment.Public → Outcome n KemSK R P (A × RegistrationNativeLedger.State) source → Bool) :
    StateT P ProbComp Bool :=
  profile (n := n) configuration identityIndex identifier rng
    (fun publication => RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program
      setup.source.crypto
      (RegistrationNativeWire.ledgerCodec
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      publication.serverKeyId bounds mode (adversary publication)) decision

/-- The named high live-disclosure profile recovers the exact original canonical profile on no-disclosure embeddings. -/
theorem modeProfile_no_disclosure {Value : Type}
    (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode) Value)
    (decision : RegistrationNativeExperiment.Public → (Value × RegistrationNativeLedger.State) →
      RegistrationNativePlatformPublicAdapterSourceEvents.State n KemSK R P → Bool) :
    modeProfile (n := n) configuration identityIndex identifier rng bounds mode
      (fun publication => simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.embed
        (source := source) (KemSK := KemSK) mode) (adversary publication))
      (fun publication output =>
        (RegistrationNativePlatformPublicAdapterExecution.observe decision publication
          (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1) =
      RegistrationNativePlatformPublicAdapterExecution.profile (n := n) configuration
        identityIndex identifier rng bounds mode adversary decision := by
  unfold modeProfile
  simp_rw [RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.program_no_disclosure]
  exact profile_no_disclosure configuration identityIndex identifier rng bounds mode adversary decision

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.profile_no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.profile_no_disclosure
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure
