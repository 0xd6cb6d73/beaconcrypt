-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPartition
/-! Picker coverage on the actual support of the initial-payload ordinary profile. This module discharges the `cover` hypothesis of `InitialPayloadLorSkeleton.lor_of_hops`: for every experiment bit and event side, the mass of the broad event outside the changed-prekey origin exception equals the sum over all targets of the per-target event masses, for every adversary that respects the public budget.

The argument reads only the executable public monitor of the initial-payload native client. Every monitor step appends exactly one public transcript entry whose query is the handled query, and the challenge freezes the transcript at that moment as its public target. Hence, on every reachable monitor, the frozen pre-Build transcript is a prefix of the current one, and the number of its entries in each query class is at most the adversary's cap for that class (`compile_ranges`). On the public designation prefix, the accept count is at most the raw accept-class count (`acceptCount_le`) and the number of created owners is at most the create-class count (`owners_le`). So the frozen target respects `acceptCount ≤ budget.accept` and `owners ≤ budget.create < budget.capacity`. Every supported outcome of the actual ordinary startup profile carries such a monitor (`outcome_ranges`, through the literal full compiler run and the support-shrinking of simulation), so the picker names a target whenever the broad public eligibility holds (`pick_range`). The probability equation (`cover_hop`) then follows from the finite partition `InitialPayloadPartition.mass` with an optional target index whose `none` part has mass zero on the support, and from the exact per-target event characterization `InitialPayloadLorPick.targetEvent_eq_true`. No cryptographic assumption, no source or secrecy equality and no probability loss appears; the only premise beyond the source definitions is the adversary's public resource bound, the same `Respects budget` premise the existing endpoints take. -/
open CoreModels Aeneas OracleComp OracleSpec ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (Spec Entry queryClass Respects)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor handler compile recordOrdinary)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ designationPrefix)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot pick)

/-! ### Transcript counting -/

/-- The number of public monitor transcript entries in query class `kind` (challenge attempts count as Build). -/
def classCount (kind : Fin 14) (entries : List Entry) : Nat :=
  entries.countP fun entry => decide (queryClass entry.query = kind)

/-- One monitor entry contributes to the designation prefix only in its own query class. -/
private theorem designation_entry (kind : Fin 14) (entry : Entry) :
    (designationPrefix [entry]).countP (fun entry => decide (PqxdhDeploymentInterface.queryClass entry.query = kind)) ≤
      classCount kind [entry] := by
  rcases entry with ⟨(coin | command) | challenge, reply⟩
  · exact Nat.zero_le _
  · cases command <;> first | exact Nat.le_of_eq rfl | exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The designation prefix has at most as many entries of each query class as the monitor transcript. -/
private theorem designation_count (kind : Fin 14) (entries : List Entry) :
    (designationPrefix entries).countP (fun entry => decide (PqxdhDeploymentInterface.queryClass entry.query = kind)) ≤
      classCount kind entries := by
  induction entries with
  | nil => exact Nat.le_refl 0
  | cons entry rest ih =>
    have single := designation_entry kind entry
    have split : designationPrefix (entry :: rest) = designationPrefix [entry] ++ designationPrefix rest := by
      simp only [designationPrefix, ← List.filterMap_append, List.singleton_append]
    have splitCount : classCount kind (entry :: rest) = classCount kind [entry] + classCount kind rest := by
      simp only [classCount, ← List.countP_append, List.singleton_append]
    rw [split, List.countP_append, splitCount]
    omega

/-- On the public designation prefix, the accept count is at most the raw accept-class count of the monitor transcript. -/
theorem acceptCount_le (entries : List Entry) :
    PqxdhDeploymentTranscript.acceptCount (designationPrefix entries) ≤ classCount 3 entries := by
  refine le_trans (List.countP_mono_left ?_) (designation_count 3 entries)
  intro entry _ isAccept
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · cases isAccept
  · cases command <;> first | rfl | cases isAccept
  · cases isAccept

/-- One deployment entry adds at most one created owner, and only when it is a create command. -/
private theorem step_owners (summary : PqxdhDeploymentTranscript.Summary) (entry : PqxdhDeploymentInterface.Entry) :
    (PqxdhDeploymentTranscript.step summary entry).owners.length ≤
      summary.owners.length + if decide (PqxdhDeploymentInterface.queryClass entry.query = 1) = true then 1 else 0 := by
  rcases entry with ⟨(coin | command) | secrecy, reply⟩
  · exact Nat.le_add_right _ _
  · cases command with
    | create pin keyId =>
      cases reply with
      | none => exact Nat.le_add_right _ _
      | some index =>
        cases parsed : PqxdhDeploymentInterface.parsePin pin with
        | none =>
          simp [PqxdhDeploymentTranscript.step, PqxdhDeploymentTranscript.stepCommand, parsed]
        | some word =>
          simp [PqxdhDeploymentTranscript.step, PqxdhDeploymentTranscript.stepCommand, parsed,
            PqxdhDeploymentInterface.queryClass]
    | bundle owner =>
      cases reply <;> simp only [PqxdhDeploymentTranscript.step, PqxdhDeploymentTranscript.stepCommand] <;>
        split_ifs <;> exact Nat.le_add_right _ _
    | finish owner raw =>
      cases reply <;> simp only [PqxdhDeploymentTranscript.step, PqxdhDeploymentTranscript.stepCommand] <;>
        split_ifs <;> exact Nat.le_add_right _ _
    | _ => exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _

/-- Folding a deployment transcript adds at most its create-class count of owners. -/
private theorem fold_owners (summary : PqxdhDeploymentTranscript.Summary) (entries : List PqxdhDeploymentInterface.Entry) :
    (entries.foldl PqxdhDeploymentTranscript.step summary).owners.length ≤
      summary.owners.length + entries.countP fun entry => decide (PqxdhDeploymentInterface.queryClass entry.query = 1) := by
  induction entries generalizing summary with
  | nil => exact Nat.le_add_right _ _
  | cons entry rest ih =>
    rw [List.foldl_cons, List.countP_cons]
    have stepped := step_owners summary entry
    have later := ih (PqxdhDeploymentTranscript.step summary entry)
    omega

/-- On the public designation prefix, the number of created owners is at most the create-class count of the monitor transcript. -/
theorem owners_le (entries : List Entry) :
    (PqxdhDeploymentTranscript.summarize (designationPrefix entries)).owners.length ≤ classCount 1 entries := by
  have folded := fold_owners PqxdhDeploymentTranscript.Summary.empty (designationPrefix entries)
  have counted := designation_count 1 entries
  simp only [PqxdhDeploymentTranscript.summarize]
  have empty : PqxdhDeploymentTranscript.Summary.empty.owners.length = 0 := rfl
  omega

/-! ### The executable public monitor -/

/-- The monitor invariant: a frozen challenge target records a prefix of the current public transcript. -/
private def Frozen (monitor : Monitor) : Prop :=
  ∀ target, monitor.selected = some target → target.before <+: monitor.transcript

/-- Every ordinary call other than Finish runs its network query and records it. -/
private theorem ordinary_run (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Monitor) (notFinish : ∀ owner bytes, query ≠ .inr (.finish owner bytes)) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before =
      (fun reply => (reply, recordOrdinary query reply before)) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.network query := by
  rcases query with coin | command
  · rfl
  · cases command with
    | finish owner bytes => exact absurd rfl (notFinish owner bytes)
    | _ => rfl

/-- One ordinary monitor step appends exactly its own entry and keeps the frozen target. -/
private theorem ordinary_step (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : Monitor) (result : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query × Monitor)
    (reached : result ∈ support ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.ordinary query).run before)) :
    ∃ reply : Spec.Range (.inl query),
      result.2.transcript = before.transcript ++ [(⟨.inl query, reply⟩ : Entry)] ∧ result.2.selected = before.selected := by
  rcases query with coin | command
  · rw [ordinary_run _ before (fun _ _ wrong => by cases wrong), support_map] at reached
    obtain ⟨reply, -, rfl⟩ := reached
    exact ⟨reply, rfl, rfl⟩
  · cases command with
    | finish owner bytes =>
      rw [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.finish, mem_support_bind_iff] at reached
      obtain ⟨application, -, last⟩ := reached
      rw [mem_support_pure_iff] at last
      subst last
      exact ⟨application.isSome, rfl, rfl⟩
    | _ =>
      rw [ordinary_run _ before (fun _ _ wrong => by cases wrong), support_map] at reached
      obtain ⟨reply, -, rfl⟩ := reached
      exact ⟨reply, rfl, rfl⟩

/-- One monitor step appends exactly one entry carrying the handled query; it either keeps the frozen target or freezes the transcript it started from. -/
private theorem handler_step (bit : Bool) (query : Spec.Domain) (before : Monitor) (result : Spec.Range query × Monitor)
    (reached : result ∈ support ((handler bit query).run before)) :
    ∃ entry : Entry, entry.query = query ∧ result.2.transcript = before.transcript ++ [entry] ∧
      (result.2.selected = before.selected ∨
        ∃ target : PublicTarget, result.2.selected = some target ∧ target.before = before.transcript) := by
  cases query with
  | inl query =>
    obtain ⟨reply, transcript, selected⟩ := ordinary_step query before result reached
    exact ⟨⟨.inl query, reply⟩, rfl, transcript, Or.inl selected⟩
  | inr query =>
    cases query with
    | build session left right =>
      change result ∈ support
        ((RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge bit session left right).run before) at reached
      by_cases permitted : (!before.selected.isSome ∧
          RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right)
      · simp only [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.challenge, StateT.run, ite_eq_left permitted,
          mem_support_bind_iff, mem_support_pure_iff] at reached
        obtain ⟨reply, -, rfl⟩ := reached
        exact ⟨RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right reply, rfl, rfl,
          Or.inr ⟨_, rfl, rfl⟩⟩
      · rw [RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.refused bit session left right before permitted,
          mem_support_pure_iff] at reached
        subst reached
        exact ⟨RegistrationNativePlatformPublicAdapterInitialPayloadInterface.challengeEntry session left right none, rfl, rfl,
          Or.inl rfl⟩

/-- Every reachable monitor keeps the frozen-prefix invariant and stays within the class allowance of the adversary. -/
private theorem monitor_count (bit : Bool) (kind : Fin 14) {X : Type} (work : OracleComp Spec X) (cap : Nat)
    (bounded : work.IsQueryBoundP (fun query => queryClass query = kind) cap) (before : Monitor) (frozen : Frozen before)
    (result : X × Monitor) (reached : result ∈ support ((simulateQ (handler bit) work).run before)) :
    Frozen result.2 ∧ classCount kind result.2.transcript ≤ classCount kind before.transcript + cap := by
  induction work using OracleComp.inductionOn generalizing cap before with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
    subst reached
    exact ⟨frozen, Nat.le_add_right _ _⟩
  | query_bind query next ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    obtain ⟨allowed, rest⟩ := bounded
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
    obtain ⟨middle, first, second⟩ := reached
    obtain ⟨entry, entryQuery, appended, selected⟩ := handler_step bit query before middle first
    have middleFrozen : Frozen middle.2 := by
      intro target stored
      rw [appended]
      rcases selected with keep | ⟨fresh, now, frozenBefore⟩
      · rw [keep] at stored
        exact (frozen target stored).trans (List.prefix_append _ _)
      · rw [now] at stored
        obtain rfl := Option.some.inj stored
        rw [frozenBefore]
        exact List.prefix_append _ _
    have later := ih middle.1 _ (rest middle.1) middle.2 middleFrozen second
    refine ⟨later.1, ?_⟩
    have counted := later.2
    rw [appended] at counted
    simp only [classCount, List.countP_append, List.countP_singleton, entryQuery] at counted ⊢
    by_cases same : queryClass query = kind
    · have positive := allowed.resolve_left (fun absurd => absurd same)
      simp only [same, decide_true, ite_true] at counted
      omega
    · simp only [same, decide_false, Bool.false_eq_true, ite_false] at counted
      omega

/-- On every reachable monitor of the compiled adaptive client, the frozen public target respects the accept and creation budgets. -/
theorem compile_ranges {X : Type} (bit : Bool) (work : OracleComp Spec X) (budget : Budget) (bounded : Respects budget work)
    (result : X × Monitor) (reached : result ∈ support (compile bit work {})) (target : PublicTarget)
    (stored : result.2.selected = some target) :
    PqxdhDeploymentTranscript.acceptCount (designationPrefix target.before) ≤ budget.accept ∧
      (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ≤ budget.capacity := by
  have start : Frozen ({} : Monitor) := fun _ impossible => by cases impossible
  have accepts := monitor_count bit 3 work (budget.cap 3) (bounded 3) {} start result reached
  have creates := monitor_count bit 1 work (budget.cap 1) (bounded 1) {} start result reached
  have prefixAccepts : classCount 3 target.before ≤ classCount 3 result.2.transcript :=
    (accepts.1 target stored).sublist.countP_le
  have prefixCreates : classCount 1 target.before ≤ classCount 1 result.2.transcript :=
    (creates.1 target stored).sublist.countP_le
  have acceptBound := acceptCount_le target.before
  have ownerBound := owners_le target.before
  have emptyCount (kind : Fin 14) : classCount kind ({} : Monitor).transcript = 0 := rfl
  have acceptCap : budget.cap 3 = budget.accept := rfl
  have createCap : budget.cap 1 = budget.create := rfl
  have capacity : budget.capacity = budget.create + 1 := rfl
  rw [emptyCount] at accepts creates
  omega

/-- Simulation through an oracle-valued handler only shrinks the support. -/
private theorem support_simulateQ_subset {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {X : Type}
    (impl : QueryImpl spec (OracleComp spec')) (work : OracleComp spec X) :
    support (simulateQ impl work) ⊆ support work := by
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind query next ih =>
    intro value reached
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at reached
    obtain ⟨reply, -, later⟩ := reached
    rw [mem_support_bind_iff]
    exact ⟨reply, mem_support_query query reply, ih reply later⟩

section Outcome
variable {n : Nat} {ι KemSK Platform E A : Type} {base : OracleSpec ι}
variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
  (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
  (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
  (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
  (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
  (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
  (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
  (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
  (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
  (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
  (identityIndex : Nat) (serverKeyId : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (previous : Platform)

/-- On every supported outcome of the actual ordinary startup profile of a budget-respecting adaptive client, the frozen public challenge target respects the accept and creation budgets. -/
theorem outcome_ranges (bit : Bool) (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A) (budget : Budget)
    (bounded : ∀ publication, Respects budget (adversary publication))
    (observed : RegistrationNativeEvents.Observed (RegistrationNativeExperiment.Public × (A × Monitor))
      (RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : some observed ∈ support (RegistrationNativePlatformOrdinaryStartupTargets.outcome (n := n) setup checks wire
      route representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      source ensureInit identityIndex serverKeyId bounds (nativeAdversary bit adversary) previous))
    (target : PublicTarget) (stored : (publicResult observed.1.1).selected = some target) :
    PqxdhDeploymentTranscript.acceptCount (designationPrefix target.before) ≤ budget.accept ∧
      (PqxdhDeploymentTranscript.summarize (designationPrefix target.before)).owners.length ≤ budget.capacity := by
  obtain ⟨initial, -, ran⟩ := RegistrationNativePlatformOrdinaryStartupTargets.full_receipt setup checks wire route
    representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    source ensureInit identityIndex serverKeyId bounds (nativeAdversary bit adversary) previous observed supported
  rw [RegistrationNativeFullCompiler.run] at ran
  have value : observed.1.1 ∈ support
      (RegistrationNativeInterface.asModeO .P (nativeAdversary bit adversary initial.public)) := by
    apply OracleComp.support_simulateQ_run'_subset (n := ProbComp) _ _ (RegistrationNativeLedger.empty, (initial.state, previous))
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst ran
  have native : observed.1.1 ∈ support (nativeAdversary bit adversary initial.public) :=
    support_simulateQ_subset RegistrationNativeInterface.observeFull _ value
  simp only [nativeAdversary, support_map, Set.mem_image] at native
  obtain ⟨inner, reached, same⟩ := native
  have stored' : inner.2.selected = some target := by
    rw [← same] at stored
    exact stored
  exact compile_ranges bit (adversary initial.public) budget (bounded initial.public) inner reached target stored'

/-- On every supported outcome of the actual ordinary startup profile of a budget-respecting adaptive client, the picker names a target for every broadly eligible frozen challenge target. -/
theorem pick_range (crypto : Pqxdh.Crypto) (pickWire : RegistrationNativeWire.Wire) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A) (budget : Budget)
    (bounded : ∀ publication, Respects budget (adversary publication))
    (observed : RegistrationNativeEvents.Observed (RegistrationNativeExperiment.Public × (A × Monitor))
      (RegistrationNativeExperiment.State n KemSK source) × Platform)
    (supported : some observed ∈ support (RegistrationNativePlatformOrdinaryStartupTargets.outcome (n := n) setup checks wire
      route representation view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
      source ensureInit identityIndex serverKeyId bounds (nativeAdversary bit adversary) previous))
    (target : PublicTarget) (stored : (publicResult observed.1.1).selected = some target)
    (eligible : PublicJ crypto (RegistrationNativeWire.ledgerCodec pickWire) target) :
    pick crypto pickWire budget target ≠ none := by
  obtain ⟨accepts, owners⟩ := outcome_ranges setup checks wire route representation view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer source ensureInit identityIndex serverKeyId bounds
    previous bit adversary budget bounded observed supported target stored
  obtain ⟨t, chosen⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick_some crypto pickWire budget target
    eligible accepts owners
  rw [chosen]
  exact Option.some_ne_none t

end Outcome

/-! ### The probability equation -/

variable {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (identityIndex : Nat) (identifier : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp Spec A)
variable (guess : RegistrationNativeExperiment.Public → A → Bool)
variable (budget : Budget) (previous : P)

local notation "codec" => RegistrationNativeWire.ledgerCodec
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire)
local notation "outcomeOf" bit => RegistrationNativePlatformOrdinaryStartupTargets.outcome (n := budget.cap 4 + budget.cap 5)
  setup checks RegistrationNativeConcreteCodec.wire RegistrationNativePlatformPublicAdapterRouting.route
  configuration.agreement.representation configuration.keyView configuration.sealFailure
  (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
  configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
  (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
  (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
  source (pure true) identityIndex identifier bounds (nativeAdversary bit adversary) previous

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Every skeleton ordinary event probability is read off one common optional ordinary outcome. -/
private theorem ordinary_map (bit : Bool) (event : PublicResult A → Bool) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary configuration identityIndex identifier bounds
        adversary budget previous bit event =
      (fun result => result.any fun observed => event (publicResult observed.1.1)) <$> (outcomeOf bit) := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary
    RegistrationNativePlatformPublicAdapterInitialPayloadProfileCompiler.ordinaryProfile
  rw [StateT.run'_eq, RegistrationNativePlatformOrdinaryStartupTargets.profile_outcome, Functor.map_map]
  congr 1
  funext result
  cases result <;> rfl

local notation "ORD" => RegistrationNativePlatformPublicAdapterInitialPayloadLorSkeleton.ordinary configuration identityIndex
  identifier bounds adversary budget previous
local notation "EV" => RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto
  (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) guess budget
local notation "BROAD" => RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent setup.source.crypto codec guess
local notation "ORIGIN" => RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event setup.source.crypto codec

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The skeleton `cover` hop on the actual ordinary profile: for every budget-respecting adaptive client, every experiment bit and every event side, the broad event outside the changed-prekey origin exception has exactly the total mass of the disjoint per-target events. -/
theorem cover_hop (bounded : ∀ publication, Respects budget (adversary publication)) :
    ∀ bit w, 𝒟[ORD bit (fun result => BROAD w bit result && !ORIGIN result.selected)] {true} =
      ∑ t, 𝒟[ORD bit (EV t w bit)] {true} := by
  intro bit w
  simp only [ordinary_map configuration identityIndex identifier bounds adversary budget previous bit,
    ← prEvent_eq_evalDist_singleton, prEvent_map]
  let picked : Option (RegistrationNativeEvents.Observed (RegistrationNativeExperiment.Public × (A × Monitor))
      (RegistrationNativeExperiment.State (budget.cap 4 + budget.cap 5) KemSK source) × P) → Option (Target budget) :=
    fun result => result.bind fun observed => (publicResult observed.1.1).selected.bind
      (pick setup.source.crypto (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) budget)
  refine (RegistrationNativePlatformPublicAdapterInitialPayloadPartition.mass (outcomeOf bit) _ picked).trans ?_
  rw [Fintype.sum_option]
  have nothing : Pr{let result ← (outcomeOf bit)}[(result.any fun observed =>
      BROAD w bit (publicResult observed.1.1) && !ORIGIN (publicResult observed.1.1).selected) = true ∧
        picked result = none] = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    intro result reached ⟨event, unpicked⟩
    cases result with
    | none => cases event
    | some observed =>
      simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at event
      obtain ⟨t, hit⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_cover setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) guess budget w bit
        (publicResult observed.1.1) event.1 event.2
        (fun target stored => outcome_ranges setup checks RegistrationNativeConcreteCodec.wire
          RegistrationNativePlatformPublicAdapterRouting.route configuration.agreement.representation configuration.keyView
          configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
          configuration.reserveRegistration configuration.reservePeer configuration.reserveFrame configuration.erased
          (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame)
          (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets)
          source (pure true) identityIndex identifier bounds previous bit adversary budget bounded observed reached target stored)
      have chosen := ((RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_eq_true setup.source.crypto
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire) guess budget t w bit
        (publicResult observed.1.1)).mp hit).2.2
      have none' : picked (some observed) = none := unpicked
      simp only [picked, Option.bind_some] at none'
      rw [chosen] at none'
      cases none'
  rw [nothing, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  apply prEvent_congr
  intro result
  cases result with
  | none => simp [picked]
  | some observed =>
    simp only [Option.any_some, picked, Option.bind_some]
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent_eq_true]
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.classCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.classCount

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.acceptCount_le' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.acceptCount_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.owners_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.owners_le

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.compile_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.compile_ranges

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.outcome_ranges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.outcome_ranges

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.pick_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.pick_range

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.cover_hop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorPickCover.cover_hop
