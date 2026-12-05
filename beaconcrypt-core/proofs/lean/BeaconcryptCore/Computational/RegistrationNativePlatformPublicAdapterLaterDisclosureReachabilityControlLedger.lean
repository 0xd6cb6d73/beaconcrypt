-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachability
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureFirstPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLoggedExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFullProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSourceAuditPath
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The original sole admitted Test and ordinary-only prefix reduce archival broad eligibility to the public designation of that exact final full ledger. This local receipt does not supply designation or any successful-run premise to the final control. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlLedger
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

open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle testLeft testRight test_messages_admissible)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestCall (testLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger (Clean)

private theorem no_first_test (transcript : List PqxdhDeploymentInterface.Entry)
    (ordinary : ∀ entry ∈ transcript, entry.query.isLeft = true) :
    PqxdhRecordLiftIdeal.firstTest transcript = none := by
  induction transcript with
  | nil => rfl
  | cons entry tail ih =>
      have head := ordinary entry (by simp)
      have rest : ∀ entry ∈ tail, entry.query.isLeft = true := fun selected member => ordinary selected (by simp [member])
      rcases entry with ⟨query, reply⟩
      cases query with
      | inl core =>
          simpa only [PqxdhRecordLiftIdeal.firstTest, List.findSome?_cons,
            PqxdhRecordLiftIdeal.admissibleTest] using ih rest
      | inr secrecy => cases head

/-- On the unchanged sole original Test ledger, public target designation suffices for the exact archival broad eligibility predicate. -/
theorem single_test_eligible (sharedTag : RootOutput) (hmac : HmacSha512) (serverKid : U64)
    (budget : PqxdhDeploymentInterface.Budget) (before : Ledger) (clean : Clean before)
    (direction : Direction) (bit : Bool) (reply value : Value)
    (target : Fin budget.accept × Fin budget.capacity)
    (designated : PqxdhDeploymentTranscript.designateIn (taggedSetup sharedTag hmac).source.crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid budget (testLedger before direction bit reply).ledger.transcript
      (testHandle direction) = some target) :
    RegistrationNativeLorEvents.j (taggedSetup sharedTag hmac).source.crypto wire serverKid budget
      (fun _ => true) (value, testLedger before direction bit reply) = true := by
  classical
  apply decide_eq_true
  refine ⟨target, rfl, ⟨testHandle direction, ?_, designated⟩, ?_⟩
  · change PqxdhRecordLiftIdeal.firstTest (before.ledger.transcript ++
      [⟨.inr (.test (testHandle direction) testLeft testRight), reply⟩]) = some (testHandle direction)
    rw [PqxdhRecordLiftFlat.firstTest_append, no_first_test before.ledger.transcript clean.2.2.2]
    simp only [PqxdhRecordLiftIdeal.admissibleTest, test_messages_admissible, ite_true, Option.none_or]
  · intro prior entry suffix handle left right split query _admitted
    have member : entry ∈ (testLedger before direction bit reply).ledger.transcript := by
      rw [split]
      simp only [List.mem_append, List.mem_cons, true_or, or_true]
    change entry ∈ before.ledger.transcript ++ [⟨.inr (.test (testHandle direction) testLeft testRight), reply⟩] at member
    rcases List.mem_append.mp member with earlier | last
    · have ordinary := clean.2.2.2 entry earlier
      rw [query] at ordinary
      cases ordinary
    · simp only [List.mem_singleton] at last
      cases last
      have same : testHandle direction = handle := by
        exact congrArg (fun q => match q with | .inr (.test selected _ _) => selected | _ => testHandle direction) query
      rw [← same]
      exact designated

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlLedger

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlLedger.single_test_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureReachabilityControlLedger.single_test_eligible
