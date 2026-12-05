-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The unchanged honest public Create, Bundle, Accept and Build prefix decomposes into its actual original native query supports and exact four appended complete-ledger receipts. Every reached source/native/platform cut is retained; successful support is only a local cut supplied internally by S6 protocol reachability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core handler embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendIteration (actual serverLoop beaconLoop publicServerLoop publicBeaconLoop)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (objects ensureInit serverEd)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native (n : Nat) := RegistrationNativeExperiment.State n Unit control
variable {n : Nat} {A B : Type}
attribute [local instance] RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.material
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.platform
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.allocator
  RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlModel.fallback
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard
attribute [local irreducible] RegistrationNativeExperiment.start RegistrationNativePlatformOrdinaryExperiment.run
  RegistrationNativePlatformSourceAccept.accept
local notation "Tagged" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup



private abbrev Base (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) (Tagged sharedTag hmac) created owned






private abbrev Packet (sharedTag : RootOutput) (hmac : HmacSha512) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
    (taggedSetup sharedTag hmac) (Tagged sharedTag hmac).generator (Tagged sharedTag hmac).view () 0 0#u64 ())}
private abbrev Ready := AdapterServerConstructorInitialized.Ready n Unit Unit control


private abbrev History := RegistrationNativePlatformPublicAdapterLiveDisclosure.History control Unit
private abbrev Value := Option RawCtxSourceSend.Encrypted
private abbrev HighResult (sharedTag : RootOutput) (hmac : HmacSha512) (initial : RegistrationNativeExperiment.Initial n Unit control) :=
  (Value × Ledger) × (Base (n := n) sharedTag hmac initial.created initial.credential × History)
private abbrev Output := RustM ((Value × Ledger) × RegistrationNativePlatformPublicAdapterSourceRuntime.Objects Unit) ×
  (RegistrationNativePlatformSdkReification.Backend n Unit ×
    ((Unit × RegistrationNativePlatformPublicAdapterSourceEvents.Log n Unit Unit Unit) × History))

private abbrev Request := RegistrationNativePlatformPublicAdapterLiveDisclosure.Request

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (rawRun ordinary_step)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend (runFrom run_bind run_pure)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore)
private abbrev Response := PqxdhServerRegistrationPublication.Response
private abbrev NatResult (n : Nat) := (Option Nat × Native n) × Unit
private abbrev BytesResult (n : Nat) := (Option Pqxdh.Bytes × Native n) × Unit
private abbrev ResponseResult (n : Nat) := (Option Response × Native n) × Unit
private abbrev PrefixResult (n : Nat) := ((Option Response × Ledger) × Native n) × Unit

private def recorded (ledger : Ledger) (query : RegistrationNativeInterface.Spec.Domain)
    (reply : RegistrationNativeInterface.Spec.Range query) : Ledger :=
  RegistrationNativeLedger.record ledger ⟨.inl query, reply⟩

/-- The actual four honest callbacks retain each full native reply, its same-run source poststates and the exact complete ledger. -/
def PrefixTrace (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (edPin : Std.Array U8 32#usize)
    (mlPin : Std.Array U8 1952#usize) (serverKid : U64) (before : Native n) (previous : Unit)
    (response : Response) (result : PrefixResult n) : Prop :=
  ∃ (owner : Nat) (raw : Pqxdh.Bytes) (fits : raw.length ≤ Usize.max) (session : Nat)
    (createdReply : NatResult n) (bundled : BytesResult n) (accepted : NatResult n) (built : ResponseResult n),
    createdReply ∈ support (rawRun sharedTag hmac created owned (nativeCore (.inr (.create edPin.to_slice mlPin.to_slice serverKid))) before previous) ∧
    createdReply.1.1 = some owner ∧
    bundled ∈ support (rawRun sharedTag hmac created owned (nativeCore (.inr (.bundle owner))) createdReply.1.2 createdReply.2) ∧
    bundled.1.1 = some raw ∧
    accepted ∈ support (rawRun sharedTag hmac created owned (nativeCore (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) bundled.1.2 bundled.2) ∧
    accepted.1.1 = some session ∧
    built ∈ support (rawRun sharedTag hmac created owned (nativeCore (.inr (.build session none))) accepted.1.2 accepted.2) ∧
    built.1.1 = some response ∧
    result = (((some response,
      recorded (recorded (recorded (recorded RegistrationNativeLedger.empty
        (nativeCore (.inr (.create edPin.to_slice mlPin.to_slice serverKid))) (some owner))
        (nativeCore (.inr (.bundle owner))) (some raw))
        (nativeCore (.inr (.accept (RegistrationNativePlatformOrdinarySourceRouting.plaintext raw fits)))) (some session))
        (nativeCore (.inr (.build session none))) (some response)), built.1.2), built.2)

/-- Successful support of the unchanged honest public prefix supplies its same-run four-call/full-ledger receipt. -/
theorem prefix_trace (sharedTag : RootOutput) (hmac : HmacSha512) (created : Created)
    (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (serverKid : U64)
    (before : Native n) (previous : Unit) (response : Response) (result : PrefixResult n)
    (returned : result.1.1.1 = some response)
    (supported : result ∈ support (runFrom sharedTag hmac created owned bounds RegistrationNativeLedger.empty
      (prefixClient edPin mlPin serverKid) before previous)) :
    PrefixTrace sharedTag hmac created owned edPin mlPin serverKid before previous response result := by
  unfold prefixClient at supported
  rw [run_bind] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨createOut, createCall, following⟩ := supported
  rw [ordinary_step, support_map] at createCall
  obtain ⟨createdReply, createCall, equal⟩ := createCall
  cases equal
  dsimp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
    RegistrationNativeInterface.project, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.project] at following
  cases createReply : createdReply.1.1 with
  | none =>
      rw [createReply, run_pure] at following
      simp only [mem_support_pure_iff] at following
      cases following
      cases returned
  | some owner =>
      rw [createReply, run_bind] at following
      simp only [mem_support_bind_iff] at following
      obtain ⟨bundleOut, bundleCall, following⟩ := following
      rw [ordinary_step, support_map] at bundleCall
      obtain ⟨bundled, bundleCall, equal⟩ := bundleCall
      cases equal
      dsimp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
        RegistrationNativeInterface.project, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.project] at following
      cases bundleReply : bundled.1.1 with
      | none =>
          rw [bundleReply, run_pure] at following
          simp only [mem_support_pure_iff] at following
          cases following
          cases returned
      | some raw =>
          simp only [bundleReply] at following
          by_cases fits : raw.length ≤ Usize.max
          · rw [dite_eq_left fits, run_bind] at following
            simp only [mem_support_bind_iff] at following
            obtain ⟨acceptOut, acceptCall, following⟩ := following
            rw [ordinary_step, support_map] at acceptCall
            obtain ⟨accepted, acceptCall, equal⟩ := acceptCall
            cases equal
            dsimp only [nativeCore, RegistrationNativePlatformPublicAdapterInterface.nativeCommand,
              RegistrationNativeInterface.project, RegistrationNativeInterface.eraseCommand, PqxdhDeploymentInterface.project] at following
            cases acceptReply : accepted.1.1 with
            | none =>
                rw [acceptReply, run_pure] at following
                simp only [mem_support_pure_iff] at following
                cases following
                cases returned
            | some session =>
                rw [acceptReply, ordinary_step, support_map] at following
                obtain ⟨built, buildCall, equal⟩ := following
                have buildReply : built.1.1 = some response := by
                  rw [← equal] at returned
                  exact returned
                refine ⟨owner, raw, fits, session, createdReply, bundled, accepted, built,
                  createCall, createReply, bundleCall, bundleReply, acceptCall, acceptReply, buildCall, buildReply, ?_⟩
                rw [← equal]
                simp only [recorded, buildReply]
                rfl
          · rw [dite_eq_right fits, run_pure] at following
            simp only [mem_support_pure_iff] at following
            cases following
            cases returned

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix.PrefixTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix.PrefixTrace

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix.prefix_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlPrefix.prefix_trace
