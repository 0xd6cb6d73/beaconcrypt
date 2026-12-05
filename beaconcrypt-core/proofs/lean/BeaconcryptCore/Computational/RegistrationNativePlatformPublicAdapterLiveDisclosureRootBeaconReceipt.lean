-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource
/-! The literal nested Beacon agreement supplies its original pre-clear root request, actual private source Book read and functional reached root. These receipts are proof metadata, excluded from live getter replies. No source-birth or final forward-secrecy theorem is inferred from this local cut. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n :Nat} {I KemSK P E R Error :Type} {base :OracleSpec I} {source :RegistrationNativeMldsa.Source}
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



variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
variable {A : Type}
local notation "NativeState" => RegistrationNativeExperiment.State n KemSK source
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Book" => RegistrationNativePlatformPublicAdapterArchivalRootService.State
local notation "RootState" => Backend × Book
local notation "Trace" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Trace RootState
local notation "Low" => RegistrationNativePlatformPublicAdapterLowSpec.Spec
local notation "rootImplementation" => RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation (n := n) configuration created credential (PqxdhJointDhExtractFamily.actualExtract setup.hmac)



attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation

/-- Private exact demand provenance for the root of a literally reached Beacon agreement. This analysis receipt is not part of a disclosure reply. -/
structure Receipt (hkdf : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (completed : agreement.BeaconAgreement) (trace : Trace) where
  root : RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root RootState
  present : root ∈ trace.roots
  pending : agreement.RootKdfPending
  requested : pending.request = .ok root.request
  replied : root.reply = .Some completed.root.bytes
  resumed : pending.resume root.reply = .ok (.BeaconComplete completed)
  cleared : completed.candidate.root_key_input.bytes = Std.Array.repeat 192#usize 0#u8
  ordinal : root.sourceOrdinal = trace.position
  command : root.callback = trace.active
  opening : root.callbackStart = trace.opening
  read : RegistrationNativePlatformPublicAdapterArchivalRootService.Read
  afterBook : Book
  reached : (root.reply, afterBook) ∈ support
    ((RegistrationNativePlatformPublicAdapterArchivalRootService.interpreter hkdf hmac
      (PqxdhJointDhExtractFamily.actualExtract hmac) root.request).run root.before.2)
  appended : afterBook.2 = root.before.2.2 ++ [read]
  source : RegistrationNativePlatformPublicAdapterArchivalRootService.SourceReceipt hkdf root.request read
  installed : PqxdhRootTableInitialization.rootArray read.root = completed.root.bytes

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The recorded completion derives its actual private demand Book entry and the reached Beacon root internally from that same supported root leaf. -/
theorem of_witness (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (completed : agreement.BeaconAgreement) (trace : Trace)
    (witnessed : RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.Witness rootImplementation completed trace) :
    Nonempty (Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac completed trace) := by
  obtain ⟨root, present, pending, requested, replied, resumed, cleared, ordinal, command, opening, after, supported⟩ := witnessed
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootSource.implementation,
    RegistrationNativePlatformPublicAdapterArchivalRootServer.implementation,
    StateT.run, support_map] at supported
  obtain ⟨⟨answer, afterBook⟩, called, same⟩ := supported
  have replyEq : answer = root.reply := congrArg Prod.fst same
  rw [replyEq] at called
  obtain ⟨read, appended, sourceReceipt, actualRoot⟩ :=
    RegistrationNativePlatformPublicAdapterArchivalRootService.pending_reached setup.source setup.hmac correct pending
      root.request requested root.before.2 (root.reply, afterBook) called
  have installed := sourceReceipt.2.trans (Option.some.inj (actualRoot.symm.trans replied))
  exact ⟨⟨root, present, pending, requested, replied, resumed, cleared, ordinal, command, opening,
    read, afterBook, called, appended, sourceReceipt, installed⟩⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual nested Beacon agreement derives its original private root request and functional source Book receipt internally before first-record installation. -/
theorem nested (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    {Auxiliary : Type} (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse)
    (owners nextOwners : RegistrationNativeBeaconFrontend.State source)
    (environment nextEnvironment : RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (before after : RootState × Trace) (completed : agreement.BeaconAgreement)
    (supported : (((.ok (.BeaconComplete completed), nextOwners), nextEnvironment), after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.handler rootImplementation)
        (((simulateQ (RegistrationNativePlatformPublicAdapterArchivalRootBeacon.agreement (n := n) (E := E) setup owner oneTime)
          (RegistrationAgreementExecutor.beacon authenticated)).run owners).run environment)).run before)) :
    Nonempty (Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac completed after.2) :=
  of_witness configuration created credential correct completed after.2
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAgreementCut.nested setup rootImplementation
      owner oneTime authenticated owners nextOwners environment nextEnvironment before after completed supported)

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
  originalGenerators originalCrypto originalLocal originalContainers in
/-- The original request produces this exact reached Beacon root without inverting any root bytes or post-completion kernel. -/
theorem root_value (completed : agreement.BeaconAgreement) (trace : Trace)
    (receipt : Receipt (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac completed trace) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue setup.source.crypto ⟨receipt.root.request.input⟩ = completed.root := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource.root_value setup.source
    receipt.pending receipt.root.request receipt.requested receipt.read receipt.source
  rw [receipt.source.1] at actual
  exact actual.trans (congrArg ratchet.RatchetChain.mk receipt.installed)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.of_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.of_witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.nested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.nested

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.root_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconReceipt.root_value
