-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The archival PC5 positive control runs the actual honest public-adapter registration, successful Finish, one ordinary send and original non-first Test in either traffic direction. The unchanged broad LOR eligibility event has positive probability on the final archival source game after the real classical archive reveal and adaptive post client. A concrete post client returns that archive and makes one real shared-cache hash query. This is non-vacuity evidence for the deliberately insecure control primitives, not a secrecy claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl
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

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlStep (rawRun)
open RegistrationNativePlatformPublicAdapterInterface (nativeCore nativeCommand)

open RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlDesignation (position budget)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (Reached controlAdversary source_reached)

private noncomputable def decision (sharedTag : RootOutput) (hmac : HmacSha512)
    (publication : RegistrationNativeExperiment.Public) (output : Output (n := n)) : Bool :=
  (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ =>
    RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire 0#u64 budget
      (fun _ => true) value) publication (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1

private theorem profile_true (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) (position : U64)
    (valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction position)
    (decision : RegistrationNativeExperiment.Public → Output (n := n) → Bool)
    (observes : ∀ publication output, Reached sharedTag hmac bounds direction position publication output → decision publication output = true) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    ∀ outcome ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n)
      (Tagged sharedTag hmac) 0 0#u64 () bounds .P (controlAdversary direction position) decision).run' ()), outcome = true := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  intro outcome supported
  rw [StateT.run'_eq, ← RegistrationNativePlatformPublicAdapterRecordReachabilityTestLogged.logged_source
    sharedTag hmac bounds (controlAdversary direction position) decision] at supported
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.commonModeProfile,
    RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution.commonProfile, StateT.run, support_map] at supported
  obtain ⟨profileResult, execution, outputEq⟩ := supported
  simp only [mem_support_bind_iff] at execution
  obtain ⟨packet, sampled, following⟩ := execution
  rcases packet with ⟨⟨⟨constructor, choice⟩, world⟩, present⟩
  cases choice with
  | none =>
      obtain ⟨ready, returned, _started⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityTestStartup.packet_started
        sharedTag hmac ⟨(⟨constructor, none⟩, world), present⟩ sampled
      cases returned
  | some ready =>
      let packet : Packet (n := n) sharedTag hmac := ⟨(⟨constructor, some ready⟩, world), present⟩
      have returned : packet.val.1.ready = some ready := rfl
      rw [support_map] at following
      obtain ⟨result, actual, returnedEq⟩ := following
      have reached := source_reached sharedTag hmac bounds direction position valid packet sampled ready returned result actual
      have accepted := observes ready.initial.public _ reached
      have equal := (congrArg Prod.fst returnedEq).trans outputEq
      exact equal.symm.trans accepted

/-- The actual ordinary public-adapter execution has positive probability for the unchanged broad LOR eligibility event, at a non-first position in either direction. -/
theorem first_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (direction : Direction) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterExecution.profile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction (position direction))
      (fun _ value _ => RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire 0#u64 budget
        (fun _ => true) value)).run' ()] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  have valid : RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid direction (position direction) := by
    cases direction <;> unfold RegistrationNativePlatformPublicAdapterRecordReachabilitySendFrontend.Valid position <;> decide
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P (controlAdversary direction (position direction)) (decision (n := n) sharedTag hmac)).run' ())
  have truth := profile_true (n := n) sharedTag hmac bounds direction (position direction) valid (decision (n := n) sharedTag hmac)
    (fun publication output reached => RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness.eligible (n := n)
      sharedTag hmac bounds direction publication output reached) _ supported
  rw [truth] at supported
  have positive := (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp supported
  have same := RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile_no_disclosure (n := n)
    (Tagged sharedTag hmac) 0 0#u64 () bounds .P
    (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction (position direction))
    (fun _ value _ => RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire 0#u64 budget
      (fun _ => true) value)
  change RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
    0 0#u64 () bounds .P (controlAdversary direction (position direction)) (decision (n := n) sharedTag hmac) = _ at same
  rw [same] at positive
  exact positive

/-- A concrete adaptive archival post client returns the real classical reveal and performs one shared-cache hash query. -/
noncomputable def post (_publication : RegistrationNativeExperiment.Public) (_value : RustM Value)
    (reveal : RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal) :
    OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec
      (RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal × CtxRomAuth.CtxDigest) := do
  let digest ← RegistrationNativePlatformPublicAdapterArchivalPost.Spec.query (.inr (.hash []))
  pure (reveal, digest)

/-- The final actual archival eligibility event has positive probability for either non-first honest Test, through the real classical reveal and any adaptive post client. -/
theorem positive {Out : Type} (sharedTag : RootOutput) (hmac : HmacSha512)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (direction : Direction)
    (second : RegistrationNativeExperiment.Public → RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad (Tagged sharedTag hmac)
      0 0#u64 () bounds (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction (position direction))
      second budget () (fun _ => true) (fun _ => false) false] {true} := by
  let _ : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  let _ : PublicWrapperPlatform.LocalOperations := localOperations hmac
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  change 0 < 𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.game (Tagged sharedTag hmac)
    0 0#u64 () bounds (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client direction (position direction)) second budget ()
    (RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.firstDecision
      (RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire 0#u64 budget (fun _ => true)))] {true}
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_marginal]
  simpa only [StateT.run'_eq] using first_positive (n := budget.cap 4 + budget.cap 5) sharedTag hmac bounds direction

/-- Both concrete traffic directions remain eligible after the actual classical archive and one real adaptive post hash query. -/
theorem both_directions (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (0 < 𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad (Tagged sharedTag hmac)
      0 0#u64 () bounds (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client .beaconToServer 2#u64)
      post budget () (fun _ => true) (fun _ => false) false] {true}) ∧
    (0 < 𝒟[RegistrationNativePlatformPublicAdapterLaterDisclosureEvents.lorBroad (Tagged sharedTag hmac)
      0 0#u64 () bounds (RegistrationNativePlatformPublicAdapterRecordReachabilityTest.client .serverToBeacon 3#u64)
      post budget () (fun _ => true) (fun _ => false) false] {true}) :=
  ⟨positive sharedTag hmac bounds .beaconToServer post, positive sharedTag hmac bounds .serverToBeacon post⟩

#guard_full_output_values positive includes [RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase.game_marginal, first_positive, RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlWitness.eligible]
#guard_full_output_values both_directions includes [positive, post, RegistrationNativePlatformPublicAdapterRecordReachabilityTestSourceReach.client_reached, RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold.fields, RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.build_token]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.first_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.first_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.post' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.post

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.both_directions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControl.both_directions
