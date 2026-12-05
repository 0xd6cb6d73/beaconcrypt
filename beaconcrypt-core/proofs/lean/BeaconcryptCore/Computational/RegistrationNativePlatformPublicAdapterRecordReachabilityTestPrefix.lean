-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestEmission
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsEvents
/-! The actual honest registration prefix and its Finish leave the original Test bookkeeping empty. Every ledger fact is derived from the supported ordinary callbacks of that same source prefix. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core embed modeEmbed)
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

open RegistrationNativePlatformPublicAdapterRecordReachabilityTest (testHandle testLeft testRight testLeftSlice testRightSlice test_messages_admissible test_source_bytes test)
open RegistrationNativePlatformPublicAdapterRecordReachabilityTestFrontend (runFrom handler)


open RegistrationNativePlatformPublicAdapterRecordReachabilityTestOrdinaryLedger (Clean ordinary_clean)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendPrefix (created_run)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete (finishOutcomes)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux (finishLedger)
open RegistrationNativePlatformPublicAdapterRecordReachabilitySendComplete (afterLedger)
private abbrev Response := PqxdhServerRegistrationPublication.Response
private abbrev PrefixResult (n : Nat) := ((Option Response × Ledger) × Native n) × Unit
private abbrev FinishResult (n : Nat) := (RustM (Option Pqxdh.Bytes) × Native n) × Unit

private theorem clean_empty : Clean RegistrationNativeLedger.empty := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro entry member <;> cases member

private theorem clean_record (ledger : Ledger) (clean : Clean ledger)
    (query : RegistrationNativeInterface.Spec.Domain) (reply : RegistrationNativeInterface.Spec.Range query) :
    Clean (RegistrationNativeLedger.record ledger ⟨.inl query, reply⟩) := by
  refine ⟨clean.1, clean.2.1, ?_, ?_⟩
  · intro entry member
    change entry ∈ ledger.transcript ++ [⟨.inl query, reply⟩] at member
    rcases List.mem_append.mp member with earlier | last
    · exact clean.2.2.1 entry earlier
    · simp only [List.mem_singleton] at last
      cases last
      rfl
  · intro entry member
    change entry ∈ ledger.ledger.transcript ++ [(RegistrationNativeInterface.Entry.mk (.inl query) reply).erase] at member
    rcases List.mem_append.mp member with earlier | last
    · exact clean.2.2.2 entry earlier
    · simp only [List.mem_singleton] at last
      cases last
      cases query <;> rfl

/-- Every actual honest Create/Bundle/Accept/Build prefix retains the original first-Test branch and complete ordinary-only transcript. -/
theorem created_clean (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (before : PrefixResult n)
    (supported : some (created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds)) : Clean before.1.1.2 := by
  rw [created_run] at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨initialized, started, following⟩ := supported
  obtain ⟨initial, rfl, _owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [mem_support_bind_iff, mem_support_pure_iff] at following
  obtain ⟨result, called, same⟩ := following
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
  exact ordinary_clean sharedTag hmac initial.created initial.credential bounds RegistrationNativeLedger.empty clean_empty
    _ initial.state () before called

/-- The actual successful Finish only appends its original ordinary receipt, preserving no-Test/no-fresh bookkeeping from the same honest Build prefix. -/
theorem finish_clean (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (created : Created) (before : PrefixResult n) (after : FinishResult n)
    (supported : some (created, before, after) ∈ support (finishOutcomes (n := n) sharedTag hmac bounds)) :
    Clean (afterLedger before after) := by
  unfold finishOutcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, prefixCall, following⟩ := supported
  cases prior with
  | none => simp only [mem_support_pure_iff, reduceCtorEq] at following
  | some prior =>
      obtain ⟨otherCreated, previous⟩ := prior
      obtain ⟨receipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt
        sharedTag hmac bounds otherCreated previous prefixCall
      simp only [receipt.reply, mem_support_bind_iff, mem_support_pure_iff] at following
      obtain ⟨finished, _called, same⟩ := following
      cases same
      simp only [afterLedger, receipt.reply, Option.elim_some]
      exact clean_record before.1.1.2 (created_clean sharedTag hmac bounds created before prefixCall)
        (.inr (.finish 0 receipt.encoded)) (RegistrationNativeRawAdapter.resultOption after.1.1)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix.created_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix.created_clean

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix.finish_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityTestPrefix.finish_clean
