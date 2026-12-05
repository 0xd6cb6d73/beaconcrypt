-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTraceScope
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram
/-! The actual full source-tape Carrier and the root-aware corrected Finish with its extra private Stage tape share the same literal source sampler. Both original marginals identify exactly the earlier RootJoint tree when the extra tape is erased; the annotation therefore does not select a different probabilistic coupling. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint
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


local notation "OldState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
local notation "Tape" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.Tape
local notation "AnnotatedState" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.State RootState

abbrev State := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential × Tape

noncomputable def rootState (before : State (n := n) configuration created credential) : AnnotatedState :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootState configuration created credential before.1, before.2)

noncomputable def rootHandler : QueryImpl Low (StateT AnnotatedState ProbComp) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low setup checks rootImplementation

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The annotated actual low callback erases to the exact earlier root-aware compiler, retaining its whole root trace. -/
theorem root_erase (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : AnnotatedState) :
    Prod.map id Prod.fst <$> (rootHandler configuration created credential query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rootHandler configuration created credential query).run before.1 := by
  calc
    _ = (RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.low setup checks rootImplementation query).run before.1 :=
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconAnnotated.low_erase setup checks rootImplementation query before
    _ = _ := (RegistrationNativePlatformPublicAdapterLiveDisclosureRootProgram.query_source setup checks rootImplementation query before.1).symm

noncomputable def leftObservation {T : Type} (result : T × Base) : T × Backend :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.leftObservation configuration created credential result

def rightObservation {T : Type} (result : T × AnnotatedState) : T × Backend := (result.1, result.2.1.1.1)

/-- Both annotated trees have the identical actual reply and complete projected native/platform/pool state. -/
theorem common (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    leftObservation configuration created credential <$>
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1.1 =
    rightObservation <$> (rootHandler configuration created credential query).run (rootState configuration created credential before) := by
  have rooted := congrArg (Functor.map RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rightObservation)
    (root_erase configuration created credential query (rootState configuration created credential before))
  simp only [Functor.map_map] at rooted
  exact (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.common configuration created credential correct query before.1).trans rooted.symm

abbrev Packet (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :=
  { pair : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × Base) × (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × AnnotatedState) //
    leftObservation configuration created credential pair.1 = rightObservation pair.2 }

noncomputable def sample (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    ProbComp (Packet (n := n) configuration created credential query) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.program
    (leftObservation configuration created credential) rightObservation
    ((RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1.1)
    ((rootHandler configuration created credential query).run (rootState configuration created credential before))
    (common configuration created credential correct query before)

/-- The first annotated packet marginal is the complete literal original source/tape callback. -/
theorem sample_first (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    (fun packet => packet.val.1) <$> sample configuration created credential correct query before =
      (RegistrationNativePlatformPublicAdapterLoggedJoint.handler configuration created credential query).run before.1.1 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.first_map _ _ _ _ _

/-- The second annotated packet marginal is the actual corrected Finish and original root collector. -/
theorem sample_second (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    (fun packet => packet.val.2) <$> sample configuration created credential correct query before =
      (rootHandler configuration created credential query).run (rootState configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.second_map _ _ _ _ _

noncomputable def drop (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (packet : Packet (n := n) configuration created credential query) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.Packet (n := n) configuration created credential query :=
  ⟨(packet.val.1, packet.val.2.1, packet.val.2.2.1), packet.property⟩

/-- Both exact free-tree marginals identify the identical earlier structural joint sampler after erasing only the added Stage tape. -/
theorem sample_erase (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    drop configuration created credential query <$> sample configuration created credential correct query before =
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample configuration created credential correct query before.1 := by
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoinUnique.pairing
    (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.leftObservation configuration created credential)
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.rightObservation
  · simp only [Functor.map_map]
    exact (sample_first configuration created credential correct query before).trans
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample_first configuration created credential correct query before.1).symm
  · have marginal := congrArg (Functor.map (Prod.map id Prod.fst))
      (sample_second configuration created credential correct query before)
    simp only [Functor.map_map] at marginal
    simpa only [Functor.map_map, drop, Prod.map_def, id_eq] using marginal.trans ((root_erase configuration created credential query (rootState configuration created credential before)).trans
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.sample_second configuration created credential correct query before.1).symm)

noncomputable def update (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (packet : Packet (n := n) configuration created credential query) :
    RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × State (n := n) configuration created credential :=
  (packet.val.1.1, (packet.val.1.2, packet.val.2.2.1.1.2, packet.val.2.2.1.2), packet.val.2.2.2)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Synchronization retains the whole annotated root-side state using the packet's own literal-source observation equality. -/
theorem update_root (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (packet : Packet (n := n) configuration created credential query) :
    Prod.map id (rootState configuration created credential) (update configuration created credential query packet) = packet.val.2 := by
  have replyEq := congrArg Prod.fst packet.property
  have nativeEq := congrArg Prod.snd packet.property
  change packet.val.1.1 = packet.val.2.1 at replyEq
  change RegistrationNativePlatformPublicAdapterArchivalKemNative.project packet.val.1.2.1.1.1 = packet.val.2.2.1.1.1 at nativeEq
  change (packet.val.1.1, (((RegistrationNativePlatformPublicAdapterArchivalKemNative.project packet.val.1.2.1.1.1,
    packet.val.2.2.1.1.2), packet.val.2.2.1.2), packet.val.2.2.2)) = packet.val.2
  rw [replyEq, nativeEq]

noncomputable def handler (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac) :
    QueryImpl Low (StateT (State (n := n) configuration created credential) ProbComp) := fun query before =>
  update configuration created credential query <$> sample configuration created credential correct query before

/-- Erasing only the added tape preserves the identical original joint callback, including both original private states and their original source coupling. -/
theorem query_erase (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (handler configuration created credential correct query).run before =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before.1 := by
  have same := congrArg (Functor.map (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.update configuration created credential query))
    (sample_erase configuration created credential correct query before)
  simpa only [handler, RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler,
    StateT.run, Functor.map_map, drop, update,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.update, Prod.map_def, id_eq] using same

/-- The other projection retains the complete actual corrected Finish observation and root-demand collector. -/
theorem query_root (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : State (n := n) configuration created credential) :
    Prod.map id (rootState configuration created credential) <$> (handler configuration created credential correct query).run before =
      (rootHandler configuration created credential query).run (rootState configuration created credential before) := by
  simp only [handler, StateT.run, Functor.map_map, update_root]
  exact sample_second configuration created credential correct query before

variable {T : Type}
/-- Complete adaptive source execution keeps its exact earlier joint source tree after private annotation erasure. -/
theorem program_erase (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp Low T) (before : State (n := n) configuration created credential) :
    Prod.map id Prod.fst <$> (simulateQ (handler configuration created credential correct) work).run before =
      (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct) work).run before.1 :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ Prod.fst (query_erase configuration created credential correct) work before

/-- The same adaptive execution also retains every actual first-record observation and its exact root collector state. -/
theorem program_root (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp Low T) (before : State (n := n) configuration created credential) :
    Prod.map id (rootState configuration created credential) <$> (simulateQ (handler configuration created credential correct) work).run before =
      (simulateQ (rootHandler configuration created credential) work).run (rootState configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (rootState configuration created credential)
    (query_root configuration created credential correct) work before

/-- Each actual annotated joint callback supplies support on both the unchanged full source joint and the actual observed root-aware source. -/
theorem query_support (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before after : State (n := n) configuration created credential)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support ((handler configuration created credential correct query).run before)) :
    (reply, after.1) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before.1) ∧
    (reply, rootState configuration created credential after) ∈ support
      ((rootHandler configuration created credential query).run (rootState configuration created credential before)) := by
  constructor
  · rw [← query_erase configuration created credential correct query before, support_map]
    exact ⟨(reply, after), supported, rfl⟩
  · rw [← query_root configuration created credential correct query before, support_map]
    exact ⟨(reply, after), supported, rfl⟩

/-- Every earlier actual joined callback can be lifted to the same complete joined outcome with an actual reached Finish tape, starting from any prior tape. -/
theorem query_lift (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : OldState) (past : Tape) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query)
    (supported : (reply, after) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct query).run before)) :
    ∃ later, (reply, (after, later)) ∈ support
      ((handler configuration created credential correct query).run (before, past)) := by
  rw [← query_erase configuration created credential correct query (before, past), support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq := congrArg Prod.fst same
  have stateEq := congrArg Prod.snd same
  change actual.1 = reply at replyEq
  change actual.2.1 = after at stateEq
  exact ⟨actual.2.2, by simpa only [← replyEq, ← stateEq, Prod.mk.eta] using called⟩

/-- The full adaptive original joint run admits the actual extra Finish observations while preserving every original returned value and private state. -/
theorem program_lift (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
    (work : OracleComp Low T) (before after : OldState) (past : Tape) (reply : T)
    (supported : (reply, after) ∈ support
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler configuration created credential correct) work).run before)) :
    ∃ later, (reply, (after, later)) ∈ support
      ((simulateQ (handler configuration created credential correct) work).run (before, past)) := by
  rw [← program_erase configuration created credential correct work (before, past), support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  have replyEq := congrArg Prod.fst same
  have stateEq := congrArg Prod.snd same
  change actual.1 = reply at replyEq
  change actual.2.1 = after at stateEq
  exact ⟨actual.2.2, by simpa only [← replyEq, ← stateEq, Prod.mk.eta] using called⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.root_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.root_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.common

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_first

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_second

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.sample_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.update_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.update_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.program_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.program_root

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_support

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.query_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.program_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconJoint.program_lift
