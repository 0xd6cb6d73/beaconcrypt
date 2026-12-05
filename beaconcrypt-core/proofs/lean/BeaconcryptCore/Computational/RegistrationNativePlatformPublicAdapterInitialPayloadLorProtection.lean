-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm
import BeaconcryptCore.Computational.RegistrationNativeStartupMetricSource
/-! Protection corollary for the challenge demand.

This module connects the protection trace (R1) to the private challenge-slot tracker of the slot partition. It works on `LorProtectionReference.flagged`, the reference run of the slot partition (`LorSlotLaw.reference`, the run that defines `LorSlots.component`) with one more private bit beside the tracker: the flag records whether some eager material demand was answered while the challenge Build was marked active. Dropping the flag gives exactly the reference run (`LorProtectionReference.flagged_reference`), so `LorProtectionReference.component_flagged` restates every slot-partition component on the flagged run.

`tracker_some`: on every supported outcome of the flagged run at the concrete configuration, if the public result satisfies the frozen target event `LorPick.targetEvent t w bit` (eligible public target, outside the changed-prekey origin exception, picking `t`) and the challenge demand succeeded (flag set), then the tracker holds a selected slot. `none_refused` is the contrapositive: a frozen target event with no selected slot means that no material demand of the challenge Build was answered.

The proof follows one supported flagged run. The client invariant (`LorProtectionClient.client_invariant`) gives, when the flag is set, the monitor's selected target and the recorded full-interface Build of its session, together with the implication "if the compiled SDK Build program at that recorded state demands only selected material, the tracker has a slot". The coupling (`LorProtectionCouple.top_project`, `unmarked_source`, `trace_project`) maps that recorded run and the recorded run of the protection trace onto the same recorded warm native run, so some supported protection-trace run has the same monitor and a recorded Build step at a state with the same Server state. The protection trace's `LorProtectionTraceHiddenNativeHistory.native_selected` then proves that every material demand of that Build program is `InstallKernelStorage.Selected`; its startup facts come from a public startup receipt for the same credential (`StartupMetric.startup_source`), which only fixes the empty Beacon, session and parsed-Accept state. A selected demand that is answered returns a hidden reference (`LorProtectionFlag.demand_hidden`), which the active tracker records.

The premises are the drawn challenger prefix and the original per-publication `InitialPayloadInterface.Respects` budget, the same premises as the protection trace; `component_flagged` additionally takes the configuration resources `Conversion view` and `AeadLength` of the slot partition. There is no success, uniqueness, probability or cryptographic premise, and no premise on the run. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorPick (Target Slot)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix draw)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag (Ghost)

/-- A frozen target event fixes the frozen conditions of its selected public target. -/
theorem target_facts {A : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (guess : RegistrationNativeExperiment.Public → A → Bool) (budget : Budget) (t : Target budget) (w bit : Bool)
    (result : PublicResult A) (designation : PublicTarget) (stored : result.selected = some designation)
    (event : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent crypto wire guess budget t w bit result = true) :
    PublicJ crypto (RegistrationNativeWire.ledgerCodec wire) designation ∧
      ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed crypto (RegistrationNativeWire.ledgerCodec wire) designation ∧
      RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick crypto wire budget designation = some t := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent,
    RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.broadEvent,
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.guessingEvent,
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligibilityEvent,
    RegistrationNativePlatformPublicAdapterInitialPayloadEvents.eligible,
    RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.event, stored, Option.any_some, Option.bind_some,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] at event
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at event
    exact ⟨event.1.1, event.1.2, event.2⟩
  | true =>
    simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq] at event
    exact ⟨event.1.1.1, event.1.2, event.2⟩

/-- A successful tracked startup has a public startup receipt for the same public credential and frontend (the two Worlds differ only in accounting coordinates). -/
theorem startup_receipt {n : Nat} {I KemSK : Type} {base : OracleSpec I} (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (identity : PqxdhJointIdentity.PublicIdentity)
    (started : RegistrationNativeHiddenStartup.Started source) (reached : PqxdhRecordLiftWorld.State n)
    (supported : (some started, reached) ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.tracked (n := n)
      setup wire route source ensureInit identityIndex serverKeyId identity)) :
    ∃ receipt : PqxdhRecordLiftWorld.State n, (some started.native, receipt) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId identity).run
        (PqxdhRecordLiftWorld.initial (n := n))) := by
  have equal := RegistrationNativeStartupMetric.startup_source (n := n) setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) route
    source ensureInit identityIndex serverKeyId identity PqxdhRecordLiftWorld.initial
  have mapped : (some started.native, RegistrationNativeG3MetricWorld.mask reached) ∈ support
      (Prod.map (Option.map RegistrationNativeHiddenStartup.Started.native) RegistrationNativeG3MetricWorld.mask <$>
        (simulateQ (CborRecordWorldSimulation.guarded setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route)
          (RegistrationNativeHiddenStartup.start setup source ensureInit identityIndex serverKeyId identity)).run PqxdhRecordLiftWorld.initial) := by
    rw [support_map]
    exact ⟨_, supported, rfl⟩
  rw [equal, support_map] at mapped
  obtain ⟨⟨found, receipt⟩, foundReached, same⟩ := mapped
  have native : found = some started.native := congrArg Prod.fst same
  subst native
  exact ⟨receipt, foundReached⟩

/-- With an empty session list, the protection trace's symbolic cold state projects to the native warm start over the given World. -/
theorem cold_project {KemSK Platform : Type} (source : RegistrationNativeMldsa.Source) (budget : Budget)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (started : RegistrationNativePublicStartup.Started source) (empty : started.frontend.server.sessions = [])
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) (candidate : PqxdhKemIndCca.MlKemSharedSecret) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source candidate
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold (KemSK := KemSK) source budget materials previous
        started reached) =
    ((started.frontend, previous),
      (RegistrationNativePlatformG3UniformOpaqueNative.privateState (KemSK := KemSK)
        (none : RegistrationNativeKemSwitchSource.Phase) budget materials, reached)) := by
  rcases started with ⟨credential, ⟨⟨control, pin, consumed, sessions⟩, beacons, environment, counter⟩⟩
  cases empty
  rfl

section Main
variable {I KemSK Platform E A : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (previous : Platform) (budget : Budget) (t : Target budget)

local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "packetWriter" => RegistrationNativePlatformConcreteSource.writer reservePackets

/-- Protection corollary: on every supported outcome of the flagged reference run at the concrete configuration, a frozen target event and a successful challenge demand imply a selected slot. -/
theorem tracker_some (p : Prefix KemSK) (drawn : p ∈ support (draw setup budget t))
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool)
    (value : PublicResult A × Ghost (budget.cap 4 + budget.cap 5))
    (supported : some value ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged setup checks wire route
      source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter
      bounds bit adversary previous budget t p materials))
    (event : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto canonical guess budget t w bit value.1 = true)
    (succeeded : value.2.2 = true) :
    value.2.1.selected ≠ none := by
  simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged, mem_support_bind_iff] at supported
  obtain ⟨⟨initialized, reached⟩, startupReached, rest⟩ := supported
  cases initialized with
  | none => simp only [mem_support_pure_iff, reduceCtorEq] at rest
  | some started =>
    simp only [support_map, Set.mem_image, Option.some.injEq] at rest
    obtain ⟨result, runReached, rfl⟩ := rest
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.lowered_source,
      ← RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.top_erases (log := []), Functor.map_map, support_map]
      at runReached
    obtain ⟨recorded, recordedReached, rfl⟩ := runReached
    obtain ⟨_, flagged⟩ := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.client_invariant setup
      (RegistrationNativeWire.ledgerCodec wire) route canonical (RegistrationNativeMldsa.owned source started.native.credential) p.seed p.scalar
      p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
        p.candidate)
      checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased
      helper packetWriter setup.source.crypto serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) _ rfl rfl recorded recordedReached
    obtain ⟨designation, payload, stored, step, member, queried, good⟩ := flagged succeeded
    obtain ⟨eligible, unchanged, picked⟩ := target_facts setup.source.crypto canonical guess budget t w bit _ designation stored event
    obtain ⟨receipt, receiptReached⟩ := startup_receipt setup wire route source ensureInit identityIndex serverKeyId
      (setup.joint.publicKeys p.seed) started reached startupReached
    have shape := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.startup_shape setup source ensureInit
      identityIndex serverKeyId (setup.joint.publicKeys p.seed) PqxdhRecordLiftWorld.initial receipt started.native receiptReached
    have topProjected := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.top_project setup
      (RegistrationNativeWire.ledgerCodec wire) route canonical (RegistrationNativeMldsa.owned source started.native.credential) p.seed p.scalar
      p.candidate
      (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge
        p.candidate)
      default checks source t.2.val t.1.val (setup.dh.publicKey p.scalar) view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper packetWriter setup.source.crypto serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInitialPayloadMarkedClient.compile bit
        (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) {})
      ((RegistrationNativeLedger.empty,
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK)
            (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started.native previous materials reached),
          (({} : RegistrationNativePlatformPublicAdapterInitialPayloadSlotTracker.Tracker (budget.cap 4 + budget.cap 5)), false))), [])
    rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.unmarked_source] at topProjected
    have traced := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.trace_project setup checks wire route source
      started.native.credential p.seed p.scalar p.candidate default t.2.val t.1.val view failure allocation reserveRegistration reservePeer
      reserveFrame erased helper packetWriter t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge setup.source.crypto serverKeyId
      bounds (RegistrationNativeInterface.asModeO .P (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit
        (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) {}))
      ((RegistrationNativeLedger.empty,
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source p.candidate
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold (KemSK := KemSK) source budget materials
            previous started.native reached)), [])
    have startEq : RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap
        (Prod.map id (fun state => RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
          (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.reassociate state)))
        ((RegistrationNativeLedger.empty,
          RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenClosedSource.project source p.candidate
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold (KemSK := KemSK) source budget materials
              previous started.native reached)), []) =
        ((RegistrationNativeLedger.empty,
          RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK)
              (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started.native previous materials reached)), []) := by
      simp only [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap, List.map_nil, Prod.map, id_eq]
      rw [cold_project source budget materials previous started.native shape.2.2 reached p.candidate]
      rfl
    rw [startEq] at traced
    have inUnmarked : Prod.map id (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap (Prod.map id Prod.fst)) recorded ∈
        support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.handler
          (RegistrationNativeFullCompiler.handler setup.source.crypto canonical serverKeyId bounds
            (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther.native setup checks wire route source started.native.credential
              p.seed p.scalar p.candidate
              (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
                p.profile.challenge p.candidate)
              default t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter)))
          (RegistrationNativeInterface.asModeO .P (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit
            (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) {}))).run
          ((RegistrationNativeLedger.empty,
            RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
              (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.trackedStart (KemSK := KemSK)
                (ProviderState := RegistrationNativeKemSwitchSource.Phase) budget none started.native previous materials reached)), [])) := by
      have mapped := Set.mem_image_of_mem (Prod.map id (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap
        (Prod.map id Prod.fst))) recordedReached
      rw [← support_map, topProjected] at mapped
      exact mapped
    rw [← traced, support_map] at inUnmarked
    obtain ⟨traceResult, traceReached, traceSame⟩ := inUnmarked
    have monitorSame : traceResult.1 = recorded.1 := congrArg Prod.fst traceSame
    have logSame := congrArg (fun state => state.2.2) traceSame
    simp only [Prod.map, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.logMap] at logSame
    obtain ⟨traceStep, traceMember, stepSame⟩ := List.mem_map.mp
      (logSame ▸ List.mem_map_of_mem member :
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.stepMap (Prod.map id Prod.fst) step ∈
          traceResult.2.2.map (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.stepMap
            (Prod.map id (fun state => RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.pi false
              (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.reassociate state)))))
    have querySame : traceStep.query = step.query := congrArg
      RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.Step.query stepSame
    have beforeSame := congrArg RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory.Step.before stepSame
    have serverSame : traceStep.before.2.1.1.server = step.before.2.1.1.1.1.server := congrArg (fun state => state.2.1.1.1.server) beforeSame
    have selectedBuild := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.native_selected
      (n := budget.cap 4 + budget.cap 5) setup checks source (RegistrationNativeMldsa.owned source started.native.credential) budget t p view
      failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets drawn serverKeyId bounds bit
      (adversary ⟨setup.joint.publicKeys p.seed, started.native.credential.publicKey, serverKeyId⟩) (bounded _)
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenStartup.cold (KemSK := KemSK) source budget materials
        previous started.native reached)
      shape.1 rfl shape.2.1 rfl traceResult traceReached designation (monitorSame ▸ stored) eligible unchanged picked traceStep traceMember
      payload (querySame.trans queried)
    apply good
    intro frame
    have protectedFrame := selectedBuild frame
    rw [serverSame] at protectedFrame
    exact protectedFrame.mono (fun query holds => by cases query <;> exact holds)

/-- Contrapositive of `tracker_some`: a frozen target event without a selected slot means that no material demand of the challenge Build was answered (the challenge Build stopped before a successful material demand). -/
theorem none_refused (p : Prefix KemSK) (drawn : p ∈ support (draw setup budget t))
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (guess : RegistrationNativeExperiment.Public → A → Bool) (w : Bool)
    (value : PublicResult A × Ghost (budget.cap 4 + budget.cap 5))
    (supported : some value ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionReference.flagged setup checks wire route
      source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased helper packetWriter
      bounds bit adversary previous budget t p materials))
    (event : RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.targetEvent setup.source.crypto canonical guess budget t w bit value.1 = true)
    (empty : value.2.1.selected = none) :
    value.2.2 = false := by
  cases flag : value.2.2 with
  | false => rfl
  | true =>
    exact absurd empty (tracker_some setup checks source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
      reservePeer reserveFrame erased helper reservePackets bounds bit adversary previous budget t p drawn bounded materials guess w value
      supported event flag)

end Main

#guard_full_output_values tracker_some includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenNativeHistory.native_selected, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionClient.client_invariant, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.top_project, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionCouple.trace_project, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTop.lowered_source, startup_receipt]
#guard_full_output_values tracker_some includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.demand_hidden, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionFlag.dictionary_step, RegistrationNativeSelectiveHiddenDemand.successful, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.backend, RegistrationNativePlatformPublicAdapterInitialPayloadLorJoin.query_join, RegistrationNativeStartupMetric.startup_source]
#guard_full_output_values tracker_some excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values none_refused includes [tracker_some]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.target_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.target_facts

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.startup_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.startup_receipt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.cold_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.cold_project

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.tracker_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.tracker_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.none_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtection.none_refused
