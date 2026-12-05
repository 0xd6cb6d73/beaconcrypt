-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGhostAcceptTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept

/-! The tag on a Server token is the coordinate of the latest producer with that handle. A successful Accept records the coordinate of the final read from its own callback. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open ratchet (RatchetChain)
open PqxdhKemIndCca
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore (lastFixed)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordOrdinal (coordinate)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (Report TagSpec report tokenUpdate)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT lastOf lastOf_compat tagView mapView_tag tauT
  wordT ledger_realize stack_realize stack_lower_base)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)

section Ghost
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Packet" => {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
  setup configuration.generator configuration.view previous identityIndex identifier rng)}
local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "Entry" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List Entry

open RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerLowAccept (NonAcceptLow nonaccept_low_same)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObservedQuiet (failed_accept_same)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerNonLow (nonlow_same reveal_same)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor (additions_single)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (acceptTag)
open RegistrationNativePlatformPublicAdapterLowSpec (nativeAdapter)

variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (key : MlKem768PublicKey)
variable (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (exposed : Bool)

local notation "WorldState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "WordState" => WorldState × RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Monitored" => (WordState × Obs) × List Entry
local notation "Seen" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observedTyped
  configuration created credential selected pairs key challenge candidate exposed
local notation "Typed" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducer.implementation
  (fun state : WordState × Obs =>
    RegistrationNativeKemServerState.State.parsedAccepts (Prod.fst (Prod.fst (Prod.fst (Prod.fst (Prod.fst state))))))
  (fun state : WordState × Obs => Prod.snd (Prod.fst state)) Seen
local notation "baseOther" => RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential
local notation "rootService" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac

attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  RegistrationNativePlatformSourceAccept.authenticate RegistrationWorldAuthentication.begin
  RegistrationNativePlatformOrdinaryExperiment.canonicalWire

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem accept_effect (raw : Slice U8) (before : Monitored) (result : Option Nat × Monitored)
    (called : result ∈ support ((simulateQ Typed
      (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        (nativeAdapter (.inl (.inr (.accept raw)))))).run before)) :
    match result.1 with
    | none => result.2.2 = before.2
    | some handle => ∃ entry : Entry, result.2.2 = before.2 ++ [entry] ∧ entry.binding.handle = handle ∧
      (report before.1.1.1.1.2.2 result.2.1.1.1.1.2.2).getLast?.bind Prod.snd = rootTag entry.binding.root := by
  simp only [nativeAdapter, RegistrationNativePlatformPublicAdapterInterface.adapter,
    RegistrationNativePlatformPublicAdapterInterface.nativeCommand, simulateQ_spec_query,
    RegistrationNativeRawAdapter.adapter] at called
  cases parsed : RegistrationNativeWire.readInit RegistrationNativeConcreteCodec.wire (TranscriptAuthParts.absSlice raw) with
  | none =>
    simp only [parsed, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at called
    cases called
    rfl
  | some packet =>
    simp only [parsed, simulateQ_map, simulateQ_spec_query, StateT.run_map] at called
    obtain ⟨reached, reachedSupport, rfl⟩ := mem_support_map_peel _ _ called
    cases accepted : RegistrationNativeRawAdapter.resultOption reached.1 with
    | none =>
      have failed : ¬ ∃ handle, reached.1 = .ok (some handle) := by
        rintro ⟨handle, equation⟩
        rw [equation] at accepted
        cases accepted
      exact failed_accept_same configuration created credential selected pairs key challenge candidate exposed
        packet before reached.1 reached.2 failed reachedSupport
    | some handle =>
      have success : reached.1 = .ok (some handle) := by
        cases reply : reached.1 with
        | fail error => simp [reply, RegistrationNativeRawAdapter.resultOption] at accepted
        | div => simp [reply, RegistrationNativeRawAdapter.resultOption] at accepted
        | ok token =>
          exact congrArg RustM.ok (by simpa only [reply, RegistrationNativeRawAdapter.resultOption] using accepted)
      obtain ⟨actual, observed, marked⟩ := mem_support_map_peel _ _ reachedSupport
      have replyEq : actual.1 = .ok (some handle) := (congrArg Prod.fst marked).symm.trans success
      have unobserved := RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerObserved.observed_erase
        configuration created credential selected pairs key challenge candidate exposed (.inr (.accept packet)) before.1
      have called : (.ok (some handle), actual.2.1) ∈ support
          ((simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
            (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup baseOther selected pairs key
              challenge candidate rootService exposed))
            (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)).run before.1.1) := by
        have projected : (RustM.ok (some handle), actual.2.1) ∈ support
            (Prod.map id Prod.fst <$> (Seen (.inr (.accept packet))).run before.1) := by
          rw [support_map]
          exact ⟨actual, observed, by simp only [Prod.map_def, id_eq, replyEq]⟩
        rw [unobserved] at projected
        exact projected
      obtain ⟨binding, earlier, entry, appended, bindingHandle, history, original, word, _reply⟩ :=
        typed_accept_last setup checks baseOther selected pairs key challenge candidate exposed rootService packet handle before.1.1 actual.2.1 called
      have recorded := congrArg (fun result => result.2.2) marked
      have nextTrace := congrArg (fun result => result.2.1.1.1.1.2.2) marked
      refine ⟨⟨binding, before.1.1.1.1.1.1.parsedAccepts⟩, ?_, bindingHandle, ?_⟩
      · simpa only [additions_single _ _ _ _ appended] using recorded
      · simp only [nextTrace, report, history, List.append_assoc, List.drop_left, List.map_append,
          List.map_cons, List.map_nil, List.getLast?_concat, Option.bind_some]
        unfold coordinate rootTag
        rw [original, word]
        rfl

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem ghost_frame (before after : LibState) (tags : Nat → Option Message)
    (records : after.2 = before.2) (prior : GhostInv before tags) : GhostInv after tags := by
  intro handle
  rw [records]
  exact prior handle

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto originalLocal originalContainers in
private theorem ghost_append (before after : LibState) (tags : Nat → Option Message)
    (entry : Entry) (appended : after.2 = before.2 ++ [entry])
    (prior : GhostInv before tags) :
    GhostInv after (Function.update tags entry.binding.handle (rootTag entry.binding.root)) := by
  intro handle
  rw [appended, List.filter_append]
  by_cases same : handle = entry.binding.handle
  · subst handle
    simp [Function.update_self]
  · rw [Function.update_of_ne same]
    have different : entry.binding.handle ≠ handle := Ne.symm same
    simpa [different] using prior handle

omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem nonaccept_update (ordinal : Nat) (low : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (reply : (Spec (n := n) (source := source) (KemSK := KemSK)).Range (.inl (.inl (ordinal, low))))
    (reported : Report) (tags : Nat → Option Message) (quiet : NonAcceptLow low) :
    tokenUpdate (.inl (.inl (ordinal, low))) reply reported tags = tags := by
  rcases low with (coin | command) | refused
  · rfl
  · cases command
    case accept => exact False.elim quiet
    all_goals rfl
  · rfl

local notation "S" => RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
local notation "trace" => (fun state : LibState => Prod.snd (Prod.snd (Prod.fst (Prod.fst (Prod.fst state)))))

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The monitored callback and the reporting wrapper preserve the last producer tag at every handle. -/
theorem ghost_step :
    GhostStep (n := n) configuration budget := by
  intro ready σ prepared candidate query before tags result called prior
  let service : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT LibState ProbComp) := S configuration ready.initial.created ready.initial.credential
    σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val
  change result ∈ support ((fun z => ((z.1, report (trace before) (trace z.2)),
    (z.2, tokenUpdate query z.1 (report (trace before) (trace z.2)) tags))) <$> (service query).run before) at called
  obtain ⟨reached, supported, rfl⟩ := mem_support_map_peel _ _ called
  rcases query with ((⟨ordinal, low⟩ | nonlow) | handle)
  · simp only [service, RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.service, StateT.run] at supported
    obtain ⟨observed, read, rfl⟩ := mem_support_map_peel _ _ supported
    by_cases quiet : NonAcceptLow low
    · have entries := nonaccept_low_same configuration ready.initial.created ready.initial.credential σ.2.val
        prepared.pairs prepared.publicKey prepared.challenge candidate _ low ((before.1, []), before.2) observed quiet read
      change GhostInv (observed.2.1.1, observed.2.2)
        (tokenUpdate (.inl (.inl (ordinal, low))) (observed.1, observed.2.1.2) _ tags)
      rw [nonaccept_update ordinal low _ _ tags quiet]
      exact ghost_frame before _ tags entries prior
    · rcases low with (coin | command) | refused
      · exact False.elim (quiet trivial)
      · cases command
        case accept raw =>
          have effect := accept_effect configuration ready.initial.created ready.initial.credential σ.2.val
            prepared.pairs prepared.publicKey prepared.challenge candidate _ raw ((before.1, []), before.2) observed read
          cases accepted : observed.1 with
          | none =>
            rw [accepted] at effect
            change GhostInv (observed.2.1.1, observed.2.2) tags
            exact ghost_frame before _ tags effect prior
          | some handle =>
            rw [accepted] at effect
            obtain ⟨entry, appended, sameHandle, tag⟩ := effect
            change GhostInv (observed.2.1.1, observed.2.2)
              (acceptTag (some handle) (report (trace before) (trace (observed.2.1.1, observed.2.2))) tags)
            rw [acceptTag, ← sameHandle]
            rw [tag]
            exact ghost_append before _ tags entry appended prior
        all_goals exact False.elim (quiet trivial)
      · exact False.elim (quiet trivial)
  · have entries := nonlow_same configuration ready.initial.created ready.initial.credential σ.2.val
      prepared.pairs prepared.publicKey prepared.challenge candidate _ nonlow before reached supported
    exact ghost_frame before reached.2 tags entries prior
  · have entries := reveal_same configuration ready.initial.created ready.initial.credential σ.2.val
      prepared.pairs prepared.publicKey prepared.challenge candidate _ handle before reached supported
    exact ghost_frame before reached.2 tags entries prior

#guard_full_output_values ghost_step includes [typed_accept_last, failed_accept_same, nonaccept_low_same, nonlow_same, reveal_same]

end Ghost
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ghost_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.ghost_step
