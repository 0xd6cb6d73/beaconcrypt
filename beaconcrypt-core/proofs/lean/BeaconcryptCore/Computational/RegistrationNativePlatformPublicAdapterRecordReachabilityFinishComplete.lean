-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace

/-! Complete honest registration on the tagged control: actual supported Finish outcomes install complementary kernels, and the complete event has positive probability under the original samplers. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken (createdOutcomes created_outcomes)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration (outcomes prefix_reached)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen (Success finish_callback)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedRuntime (implementation)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes (credential)
local notation "control" => RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes.source
local notation "Ledger" => RegistrationNativeLedger.State
local notation "Response" => PqxdhServerRegistrationPublication.Response
local notation "wire" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire
variable {n : Nat}
private abbrev Created := PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)
private abbrev Native := RegistrationNativeExperiment.State n Unit control
private abbrev PrefixResult := ((Option Response × Ledger) × Native (n := n)) × Unit
private abbrev FinishResult := ((RustM (Option Pqxdh.Bytes) × Native (n := n)) × Unit)

open RegistrationNativePlatformPublicAdapterRecordReachabilityProgram (Ordinary core embed modeEmbed)
open RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux (prefixClient)
open RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux (finishClient finishLedger)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlAgreement (checks)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup (ensureInit)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlData (array)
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

private noncomputable def runClient {A : Type} (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : Created) (owned : RegistrationNativeMldsa.Credential control)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (work : OracleComp (Ordinary .P) A)
    (before : Native (n := n)) (previous : Unit) : ProbComp (((A × Ledger) × Native (n := n)) × Unit) :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
  (RegistrationNativePlatformOrdinaryExperiment.run (taggedSetup sharedTag hmac) checks RegistrationNativeConcreteCodec.wire
    RegistrationNativePlatformPublicAdapterRouting.route (Tagged sharedTag hmac).agreement.representation created control owned
    (Tagged sharedTag hmac).keyView (Tagged sharedTag hmac).sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation (Tagged sharedTag hmac).allocateJoin)
    (Tagged sharedTag hmac).reserveRegistration (Tagged sharedTag hmac).reservePeer (Tagged sharedTag hmac).reserveFrame (Tagged sharedTag hmac).erased
    (RegistrationNativePlatformConcreteSource.helper (Tagged sharedTag hmac).reserveFrame)
    (RegistrationNativePlatformConcreteSource.writer (Tagged sharedTag hmac).reservePackets) bounds .P
    (RegistrationNativePlatformPublicAdapterInterface.compile .P (simulateQ (modeEmbed .P) work)) before).run previous

private theorem run_split (sharedTag : RootOutput) (hmac : HmacSha512)
    (created : Created) (owned : RegistrationNativeMldsa.Credential control) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (edPin : Std.Array U8 32#usize) (mlPin : Std.Array U8 1952#usize) (keyId : U64) (before : Native (n := n)) (previous : Unit) :
    runClient sharedTag hmac created owned bounds (finishClient edPin mlPin keyId) before previous = (do
      let prior ← runClient sharedTag hmac created owned bounds (prefixClient edPin mlPin keyId) before previous
      match prior.1.1.1 with
      | none => pure (((none, prior.1.1.2), prior.1.2), prior.2)
      | some response =>
        if response.serialized.length ≤ Usize.max then
          let after ← ((implementation sharedTag hmac created owned
            (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run prior.1.2).run prior.2
          pure (((RegistrationNativeRawAdapter.resultOption after.1.1, finishLedger prior.1.1.2 response after.1.1), after.1.2), after.2)
        else pure (((none, prior.1.1.2), prior.1.2), prior.2)) := by
  simp only [runClient, RegistrationNativePlatformOrdinaryExperiment.run,
    ← RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.compiled]
  rw [RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.typed_client]
  simp only [simulateQ_bind, StateT.run_bind]
  apply bind_congr
  intro prior
  rcases prior with ⟨⟨⟨response, ledger⟩, native⟩, platform⟩
  cases response with
  | none => simp only [simulateQ_pure, StateT.run_pure]
  | some response =>
    dsimp only
    split_ifs
    · simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, bind_pure_comp]
      rfl
    · simp only [simulateQ_pure, StateT.run_pure]

/-- The appended honest public client, embedded without disclosure, testing or fresh calls. -/
noncomputable def registrationComplete (publication : RegistrationNativeExperiment.Public) :
    OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := control) (KemSK := Unit) .P) (Option Pqxdh.Bytes) :=
  simulateQ (embed (mldsa := control) (KemSK := Unit) .P)
    (finishClient (array 32#usize publication.identity.ed25519) publication.mldsaPublic publication.serverKeyId)

/-- The original source ordinary experiment on the appended public client, retaining its full ledger and all poststates. -/
noncomputable def sourceOutcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    ProbComp (Option (((Option Pqxdh.Bytes × Ledger) × Native (n := n)) × Unit)) := do
  let initialized ← RegistrationNativeExperiment.start (n := n) (taggedSetup sharedTag hmac) control ensureInit 0 0#u64
  match initialized with
  | none => pure none
  | some initial =>
    let result ← runClient sharedTag hmac initial.created initial.credential bounds
      (finishClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state ()
    pure (some result)

/-- The high public profile is exactly the original appended-client source execution for every observer of the full client value and ledger. -/
theorem observed (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (decision : Option Pqxdh.Bytes × Ledger → Bool) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    (RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P registrationComplete
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => decision value) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)).run () =
      (fun outcome => (outcome.any fun result => decision result.1.1, ())) <$> sourceOutcomes (n := n) sharedTag hmac bounds := by
  refine (congrArg (fun profile => StateT.run profile ())
    (RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source_ordinary (n := n) sharedTag hmac 0 0#u64 bounds .P
      (fun publication => finishClient (array 32#usize publication.identity.ed25519) publication.mldsaPublic publication.serverKeyId)
      decision)).trans ?_
  unfold RegistrationNativePlatformOrdinaryExperiment.profile sourceOutcomes runClient
  simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp, bind_map_left, map_bind]
  apply bind_congr
  intro initialized
  cases initialized with
  | none => simp only [StateT.run_pure, map_pure, Option.any_none]
  | some initial => simp only [StateT.run_map, Functor.map_map, Option.any_some]

/-- The literal original prefix followed by its actual typed Finish on the returned encoded response. -/
noncomputable def finishOutcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    ProbComp (Option (Created × PrefixResult (n := n) × FinishResult (n := n))) := do
  let prior ← createdOutcomes (n := n) sharedTag hmac bounds
  match prior with
  | none => pure none
  | some (created, before) =>
    match before.1.1.1 with
    | none => pure none
    | some response =>
      let after ← ((implementation sharedTag hmac created credential
        (.inr (.finish 0 (RegistrationNativeWire.readResponse wire response.serialized)))).run before.1.2).run before.2
      pure (some (created, before, after))

/-- The public client's full result, with its appended Finish ledger entry and unchanged actual poststates. -/
def completeProjection (outcome : Option (Created × PrefixResult (n := n) × FinishResult (n := n))) :
    Option (((Option Pqxdh.Bytes × Ledger) × Native (n := n)) × Unit) :=
  outcome.map fun (_, before, after) =>
    (((RegistrationNativeRawAdapter.resultOption after.1.1,
       before.1.1.1.elim before.1.1.2 (fun response => finishLedger before.1.1.2 response after.1.1)), after.1.2), after.2)

private theorem created_run (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    createdOutcomes (n := n) sharedTag hmac bounds = (do
      let initialized ← RegistrationNativeExperiment.start (n := n) (taggedSetup sharedTag hmac) control ensureInit 0 0#u64
      match initialized with
      | none => pure none
      | some initial =>
        let result ← runClient sharedTag hmac initial.created initial.credential bounds
          (prefixClient (array 32#usize initial.public.identity.ed25519) initial.public.mldsaPublic initial.public.serverKeyId) initial.state ()
        pure (some (initial.created, result))) := rfl

private theorem message_size : CborSizing.maxMessageSize ≤ Usize.max := by
  cases System.Platform.numBits_eq with
  | inl bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]
  | inr bits => simp [CborSizing.maxMessageSize, Usize.max, Usize.numBits, UScalarTy.numBits, bits]

private theorem response_fits {encoded : Pqxdh.Bytes} {packet : registration.ResponsePacket}
    (decoded : RegistrationNativeWire.readResponse wire encoded = some packet) : encoded.length ≤ Usize.max := by
  unfold RegistrationNativeWire.readResponse at decoded
  split_ifs at decoded with fits
  · exact fits.trans message_size

/-- Exact typed/raw/public-client correspondence, including the original complete ledger and every native and platform poststate. -/
theorem source_outcomes (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    completeProjection <$> finishOutcomes (n := n) sharedTag hmac bounds = sourceOutcomes (n := n) sharedTag hmac bounds := by
  unfold finishOutcomes sourceOutcomes
  rw [created_run]
  simp only [map_bind, bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro initialized started
  obtain ⟨initial, rfl, owned, _owners, _consumed, _counter, _matching, _selected, _found, _vacant⟩ :=
    RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup sharedTag hmac initialized started
  simp only [bind_assoc, pure_bind]
  rw [run_split]
  simp only [bind_assoc]
  apply bind_congr_of_forall_mem_support
  intro before called
  have reached : some (initial.created, before) ∈ support (createdOutcomes (n := n) sharedTag hmac bounds) := by
    rw [created_run]
    simp only [mem_support_bind_iff]
    refine ⟨some initial, started, ?_⟩
    simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨before, called, rfl⟩
  obtain ⟨receipt⟩ := RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt
    sharedTag hmac bounds initial.created before reached
  have fits := response_fits receipt.decoded
  simp only [receipt.reply, ite_eq_left fits, owned, map_bind, map_pure, completeProjection, Option.map_some, Option.elim_some, bind_assoc, pure_bind]

/-- Every supported complete run returns the exact installed-kernel success predicate. -/
def FinishSuccessClaim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) : Prop :=
  ∀ outcome ∈ support (finishOutcomes (n := n) sharedTag hmac bounds),
    ∃ created before after, outcome = some (created, before, after) ∧ Success after

/-- The exact complete-event observer, including both installed roles and their counters. -/
noncomputable def finishEvent (outcome : Option (Created × PrefixResult (n := n) × FinishResult (n := n))) : Bool := by
  classical
  exact match outcome with
    | none => false
    | some (_, _, after) => decide (Success after)

/-- Strict positivity of the complete event under the original finite samplers. -/
def FinishPositiveClaim (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) : Prop :=
  0 < 𝒟[finishEvent <$> finishOutcomes (n := n) sharedTag hmac bounds] {true}

/-- The original prefix succeeds on every supported path, and its actual returned response completes the actual typed Finish. -/
theorem finish_success (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    FinishSuccessClaim (n := n) sharedTag hmac bounds := by
  intro outcome supported
  unfold finishOutcomes at supported
  simp only [mem_support_bind_iff] at supported
  obtain ⟨prior, prefixCall, continued⟩ := supported
  have projected : prior.map Prod.snd ∈ support (outcomes (n := n) sharedTag hmac bounds) := by
    rw [← created_outcomes, support_map]
    exact Set.mem_image_of_mem _ prefixCall
  obtain ⟨result, normal, ⟨encoded, reply, _installed⟩, _pending⟩ := prefix_reached sharedTag hmac bounds _ projected
  cases prior with
  | none => simp only [Option.map_none, reduceCtorEq] at normal
  | some prior =>
    obtain ⟨created, before⟩ := prior
    have same : before = result := Option.some.inj normal
    subst result
    simp only [reply, mem_support_bind_iff, mem_support_pure_iff] at continued
    obtain ⟨after, called, rfl⟩ := continued
    exact ⟨created, before, after, rfl, finish_callback sharedTag hmac bounds created before prefixCall _ reply after called⟩

/-- A supported zero-coin run exists for the original computation, and universal completion makes its exact event true. -/
theorem finish_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    FinishPositiveClaim (n := n) sharedTag hmac bounds := by
  classical
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [support_map]
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (finishOutcomes (n := n) sharedTag hmac bounds)
  obtain ⟨created, before, after, normal, completed⟩ := finish_success sharedTag hmac bounds _ supported
  refine ⟨_, supported, ?_⟩
  rw [normal]
  simpa only [finishEvent, decide_eq_true_eq] using completed

/-- The actual high public profile returns a completed application with strictly positive probability under the unchanged original samplers. -/
theorem public_positive (sharedTag : RootOutput) (hmac : HmacSha512) (bounds : PqxdhDeploymentInterface.FreshBounds) :
    letI : PublicWrapperPlatform.CryptoOperations := cryptography sharedTag hmac
    letI : PublicWrapperPlatform.LocalOperations := localOperations hmac
    letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) := originalCrypto sharedTag hmac
    letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) := originalLocal hmac
    0 < 𝒟[(RegistrationNativePlatformPublicAdapterLiveDisclosureExecution.modeProfile (n := n) (Tagged sharedTag hmac)
      0 0#u64 () bounds .P registrationComplete
      (fun publication output => (RegistrationNativePlatformPublicAdapterExecution.observe (fun _ value _ => value.1.isSome) publication
        (RegistrationNativePlatformPublicAdapterTraceLift.eraseOutcome output)).1)).run' ()] {true} := by
  apply (OracleComp.mem_support_iff_evalDist_singleton_pos _ true).mp
  rw [StateT.run'_eq, observed sharedTag hmac bounds (fun value => value.1.isSome),
    ← source_outcomes]
  simp only [Functor.map_map, support_map]
  have supported := RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported
    (finishOutcomes (n := n) sharedTag hmac bounds)
  obtain ⟨created, before, after, normal, application, owner, established, server, peer, shell, kernel, reply, _rest⟩ :=
    finish_success sharedTag hmac bounds _ supported
  refine ⟨_, supported, ?_⟩
  rw [normal]
  simp only [completeProjection, Option.map_some, Option.any_some, reply,
    RegistrationNativeRawAdapter.resultOption, Option.isSome_some]

#guard_full_output_values finish_success includes [RegistrationNativePlatformPublicAdapterRecordReachabilityFinishOpen.finish_callback, RegistrationNativePlatformPublicAdapterRecordReachabilityRegistration.prefix_reached, RegistrationNativePlatformPublicAdapterRecordReachabilityBuildToken.created_outcomes]
#guard_full_output_values finish_positive includes [finish_success, RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported]
#guard_full_output_values source_outcomes includes [run_split, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishCompleteAux.typed_client, RegistrationNativePlatformPublicAdapterRecordReachabilityFinishReceipt.build_receipt, RegistrationNativePlatformPublicAdapterRecordReachabilityRegistrationAux.startup]
#guard_full_output_values observed includes [RegistrationNativePlatformPublicAdapterRecordReachabilityProgram.source_ordinary]
#guard_full_output_values public_positive includes [observed, source_outcomes, finish_success, RegistrationNativePlatformPublicAdapterInitialPayloadControlReachabilityTrace.zero_supported]
#guard_full_output_values finish_success excludes [RegistrationNativeAdInitFields.same_request_fields, RegistrationAdHashAgreement.init_fields_from_cache, RegistrationAdHashIdentity.completed_identities_of_ad_eq]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishOutcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishOutcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.FinishSuccessClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.FinishSuccessClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishEvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finishEvent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.FinishPositiveClaim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.FinishPositiveClaim

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finish_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finish_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finish_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.finish_positive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.registrationComplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.registrationComplete

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.sourceOutcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.sourceOutcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.observed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.completeProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.completeProjection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.source_outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.source_outcomes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.public_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishComplete.public_positive
