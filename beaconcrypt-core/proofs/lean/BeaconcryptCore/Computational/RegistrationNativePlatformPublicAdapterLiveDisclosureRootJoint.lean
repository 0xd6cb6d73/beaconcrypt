-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The actual full source-tape Carrier callback and the private root-demand compiler have the same projected OracleComp tree. Their structural common execution retains both complete private states and proves exact source and root marginals, without adding sampling or assuming a whole-run correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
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



local notation "Base" => RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
local notation "Private" => RegistrationNativePlatformPublicAdapterAuditLowModel.Private (n := n) configuration created credential
local notation "model" => RegistrationNativePlatformPublicAdapterAuditLowModel.model (n := n) configuration created credential
local notation "calls" => RegistrationNativePlatformPublicAdapterDispatcher.calls (n := n) configuration created credential

/-- The same actual full source-tape callback erases through its internally maintained SDK/audit carriers to the exact original core native callback. -/
theorem core_marginal (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Base) :
    (fun result => (result.1, result.2.1.1.1)) <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before =
    (RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query).run before.1.1.1 := by
  have logged := RegistrationNativePlatformPublicAdapterLoggedJoint.program_erase configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simp only [simulateQ_spec_query] at logged
  calc
    _ = Prod.map id Prod.fst <$> (Prod.map id (RegistrationNativePlatformExtractedSdkPublic.project Private) <$>
        (Prod.map id Prod.fst <$>
          (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before)) := by
      simp only [Functor.map_map, RegistrationNativePlatformExtractedSdkPublic.project, Prod.map_def, id_eq]
    _ = Prod.map id Prod.fst <$> (Prod.map id (RegistrationNativePlatformExtractedSdkPublic.project Private) <$>
        (RegistrationNativePlatformExtractedSdkPublic.handler Private model calls query).run before.1) := by rw [logged]
    _ = Prod.map id Prod.fst <$> (model query).run before.1.1 := by
      rw [RegistrationNativePlatformExtractedSdkPublic.query]
      rfl
    _ = _ := RegistrationNativePlatformPublicAdapterAuditLowModel.native_query configuration created credential query before.1.1

abbrev State := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential × Book × Trace

noncomputable def rootState (before : State (n := n) configuration created credential) : RootState × Trace :=
  ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project before.1.1.1.1, before.2.1), before.2.2)

noncomputable def rootHandler : QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (StateT (RootState × Trace) ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential ∘ₛ
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks

noncomputable def leftObservation {T : Type} (result : T × Base) : T × Backend :=
  (result.1, RegistrationNativePlatformPublicAdapterArchivalKemNative.project result.2.1.1.1)

def rightObservation {T : Type} (result : T × (RootState × Trace)) : T × Backend := (result.1, result.2.1.1)

/-- Both complete callback trees have exactly the same reply and projected Native/P/pool output; all marginal equations come from the actual source compilers internally. -/
theorem common (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    leftObservation configuration created credential <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1 =
    rightObservation <$>
      (rootHandler configuration created credential query).run (rootState configuration created credential before) := by
  have rooted := RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.program_source configuration created credential correct
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before.1.1.1.1 before.2.1 before.2.2
  simp only [simulateQ_spec_query] at rooted
  have logged := congrArg (Functor.map (Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project))
    (core_marginal configuration created credential query before.1)
  simp only [Functor.map_map] at logged
  exact logged.trans rooted.symm


abbrev Packet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :=
  { pair : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Base) ×
      (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × (RootState × Trace)) //
    leftObservation configuration created credential pair.1 = rightObservation pair.2 }

noncomputable def sample (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    ProbComp (Packet (n := n) configuration created credential query) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.program
    (leftObservation configuration created credential) rightObservation
    ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1)
    ((rootHandler configuration created credential query).run (rootState configuration created credential before))
    (common configuration created credential correct query before)

noncomputable def update (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (packet : Packet (n := n) configuration created credential query) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State (n := n) configuration created credential :=
  (packet.val.1.1, packet.val.1.2, packet.val.2.2.1.2, packet.val.2.2.2)

/-- The joint packet contains the identical actual full-tape callback outcome. -/
theorem sample_first (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    (fun packet => packet.val.1) <$> sample configuration created credential correct query before =
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.first_map _ _ _ _ _

/-- The same joint packet contains the identical actual root-aware callback outcome. -/
theorem sample_second (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    (fun packet => packet.val.2) <$> sample configuration created credential correct query before =
      (rootHandler configuration created credential query).run (rootState configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.second_map _ _ _ _ _

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The packet's own common-output proof synchronizes the retained root backend with the actual current source/native carrier. -/
theorem update_root (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (packet : Packet (n := n) configuration created credential query) :
    Prod.map id (rootState configuration created credential) (update configuration created credential query packet) = packet.val.2 := by
  have replyEq := congrArg Prod.fst packet.property
  have nativeEq := congrArg Prod.snd packet.property
  change packet.val.1.1 = packet.val.2.1 at replyEq
  change RegistrationNativePlatformPublicAdapterArchivalKemNative.project packet.val.1.2.1.1.1 = packet.val.2.2.1.1 at nativeEq
  change (packet.val.1.1,
    ((RegistrationNativePlatformPublicAdapterArchivalKemNative.project packet.val.1.2.1.1.1, packet.val.2.2.1.2), packet.val.2.2.2)) = packet.val.2
  rw [replyEq, nativeEq]

noncomputable def handler (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec
      (StateT (State (n := n) configuration created credential) ProbComp) := fun query before =>
  update configuration created credential query <$> sample configuration created credential correct query before

/-- Erasing only private root metadata preserves the complete literal logged source callback tree. -/
theorem query_base (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (handler configuration created credential correct query).run before =
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1 := by
  simp only [handler, StateT.run, Functor.map_map]
  exact sample_first configuration created credential correct query before

/-- The other projection preserves the complete private root-demand callback, including its same actual source reply and entire root metadata. -/
theorem query_root (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    Prod.map id (rootState configuration created credential) <$> (handler configuration created credential correct query).run before =
      (rootHandler configuration created credential query).run (rootState configuration created credential before) := by
  simp only [handler, StateT.run, Functor.map_map, update_root]
  exact sample_second configuration created credential correct query before


variable {T : Type}
/-- The complete adaptive joint low program erases exactly to the actual logged source/tape execution, along its original read-dependent continuation. -/
theorem program_base (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec T)
    (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential correct) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst
    (query_base configuration created credential correct) work before

/-- The same adaptive joint program retains the exact root-aware private execution and every original oracle choice. -/
theorem program_root (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec T)
    (before : State (n := n) configuration created credential) :
    Prod.map id (rootState configuration created credential) <$>
      (simulateQ (handler configuration created credential correct) work).run before =
    (simulateQ (rootHandler configuration created credential) work).run (rootState configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (rootState configuration created credential)
    (query_root configuration created credential correct) work before

/-- Every actual joint callback supplies both internally coupled source support facts, retaining the entire tape and private root trace. -/
theorem query_support (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support ((handler configuration created credential correct query).run before)) :
    (reply, after.1) ∈ support
      ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1) ∧
    (reply, rootState configuration created credential after) ∈ support
      ((rootHandler configuration created credential query).run (rootState configuration created credential before)) := by
  constructor
  · rw [← query_base configuration created credential correct query before, support_map]
    exact ⟨(reply, after), supported, rfl⟩
  · rw [← query_root configuration created credential correct query before, support_map]
    exact ⟨(reply, after), supported, rfl⟩


/-- The joint private collector retains the full literal adaptive source execution, including its actual source objects and complete chronological tape. -/
theorem program_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec T)
    (before : State (n := n) configuration created credential) :
    (fun result => RegistrationNativePlatformPublicAdapterSourceRuntime.embed
      (result.1, RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential result.2.1)) <$>
        (simulateQ (handler configuration created credential correct) work).run before =
    RegistrationNativePlatformPublicAdapterSourceRuntime.run
      (simulateQ (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) work)
      (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential before.1) := by
  have marginal := congrArg (Functor.map (fun result => RegistrationNativePlatformPublicAdapterSourceRuntime.embed
    (result.1, RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential result.2)))
      (program_base configuration created credential correct work before)
  simp only [Functor.map_map] at marginal
  exact marginal.trans (RegistrationNativePlatformPublicAdapterLoggedJoint.program_source configuration created credential work before.1)

/-- Every successful actual joined Accept derives the literal retained source token and its own reached private root-demand receipt from that same callback. -/
theorem accepted_source (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (input : Slice U8) (before after : State (n := n) configuration created credential) (handle : Nat)
    (supported : (some handle, after) ∈ support
      ((handler configuration created credential correct (.inl (.inr (.accept input)))).run before)) :
    ∃ accepted token,
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects
        (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1)).tokens handle = some token ∧
      token.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      Nonempty (RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
        (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted after.2.2) := by
  have called := (query_support configuration created credential correct (.inl (.inr (.accept input))) before after (some handle) supported).2
  have collected : (some handle, rootState configuration created credential after) ∈ support
    ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.handler configuration created credential)
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource.compile (n := n) (source := source) (E := E) setup checks)
        (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query (.inl (.inr (.accept input)))))).run
          (rootState configuration created credential before)) := by
    simpa only [simulateQ_spec_query, rootHandler, QueryImpl.apply_compose] using called
  obtain ⟨accepted, stored, receipt⟩ := RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.compiled
    configuration created credential correct input (rootState configuration created credential before)
      (rootState configuration created credential after) handle collected
  change after.1.1.1.1.1.server.sessions[handle]? = some (some (⟨accepted⟩ : peer.ConsumedRegistration)) at stored
  have projection := RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.source_tokens
    configuration created credential after.1 handle
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative.table at projection
  rw [stored] at projection
  change ((RegistrationNativePlatformPublicAdapterSourceRuntime.objects
    (RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState configuration created credential after.1)).tokens handle).map
      (fun token => token.registration) = some (⟨accepted⟩ : peer.ConsumedRegistration) at projection
  obtain ⟨token, found, registrationEq⟩ := Option.map_eq_some_iff.mp projection
  exact ⟨accepted, token, found, registrationEq, receipt⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.core_marginal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.common

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample_second

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.update_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.update_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.program_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.program_base

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.program_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.program_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.accepted_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.accepted_source
