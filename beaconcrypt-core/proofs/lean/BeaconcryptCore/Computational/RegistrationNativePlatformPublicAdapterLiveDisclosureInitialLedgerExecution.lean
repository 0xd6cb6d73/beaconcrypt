-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedDispatcher
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitializationPhysical
/-! The actual initialized complete private-application experiment combines every production command, original test/fresh services, the adaptive initial Build challenge, and selected current-field reads. The legacy ledger, complete source Event tape, initial private snapshots and exact read/dispatch chronology are private physical instrumentation. The experiment supplies its own hidden initial bit and forwards all original test/fresh draws to the same canonical source runtime. No cryptographic bound is asserted here. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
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

abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Spec (source := source) (KemSK := KemSK)
abbrev SourceLog := RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P
abbrev Platform := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Platform source KemSK R
  (P × SourceLog (n := n) (KemSK := KemSK) (R := R) (P := P))

noncomputable def interpreter (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (M n KemSK R (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.interpreter (fun before => before.2)
    (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created)
    configuration.view configuration.views setup.source.crypto
    (RegistrationNativeWire.ledgerCodec
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)) serverKid bounds bit

variable [AdapterServerConstructorPrimitive.Standard]

noncomputable def initial (world : PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source) (previous : P) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P)) :=
  let stored := RegistrationNativePlatformPublicAdapterInitializationPhysical.initialStore world ready previous
  { stored with backend := (stored.backend.1, (stored.backend.2, []), {}) }

noncomputable def profile (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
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
    (fun output => (decision ready.initial.public output, output.2.2.1.1)) <$>
      RegistrationNativePlatformPublicAdapterSourceRuntime.run
        (simulateQ (interpreter configuration ready.initial.created ready.initial.public.serverKeyId bounds bit)
          (adversary ready.initial.public)) (initial packet.val.2 ready previous)

noncomputable def sampledProfile (identityIndex : Nat) (identifier : U64) (rng : R)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (adversary : RegistrationNativeExperiment.Public → OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (decision : RegistrationNativeExperiment.Public → Bool →
      (RustM (A × Objects R) × (RegistrationNativePlatformSdkReification.Backend n KemSK ×
        Platform (n := n) (source := source) (KemSK := KemSK) (R := R) (P := P))) → Bool) :
    StateT P ProbComp Bool := fun previous => do
  let bit ←$ᵗ Bool
  profile configuration identityIndex identifier rng bounds bit adversary
    (fun publication output => decision publication bit output) previous

end Configured
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerExecution
