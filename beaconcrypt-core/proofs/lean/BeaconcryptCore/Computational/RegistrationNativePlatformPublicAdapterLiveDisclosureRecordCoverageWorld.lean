-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageWorld
/-! The complete current ordinary World preserves arbitrary established-slot coverage. This supplies the actual-root receipt coverage component separately from material positions, with the real source writer, CBOR guards and both physical states retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld
open RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage
variable {n : Nat} {I KemSK Reader Response P E A : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (reserve : Nat → StateT P ProbComp (core.result.Result Unit E))
private theorem logged_support {S X : Type}
    (impl : QueryImpl RawCtxMixedOwner.NativeSpec (StateT S ProbComp))
    (work : OracleComp RawCtxMixedOwner.NativeSpec X) (before : S)
    (result : (X × List PqxdhDeploymentNative.Frame) × S)
    (supported : result ∈ support ((simulateQ impl (PqxdhDeploymentNative.logged work)).run before)) :
    (result.1.1, result.2) ∈ support ((simulateQ impl work).run before) := by
  have erased := congrArg (fun program => (simulateQ impl program).run before)
    (PqxdhDeploymentNative.logged_forget work [])
  simp only [simulateQ_map, StateT.run_map] at erased
  rw [← erased, support_map]
  exact ⟨result, supported, rfl⟩

theorem server (route : RawCtxServerRouting.SenderDecoder) (query : RawCtxServerMixed.SourceSpec.Domain)
    (serverAllowed : U64 → Prop) (beaconAllowed : Nat → Prop)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxServerMixed.SourceSpec.Range query)
    (invariant : CoveredWorld serverAllowed beaconAllowed before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.serverStep setup codec reserve route query).run before).run previous)) :
    CoveredWorld serverAllowed beaconAllowed after := by
  cases selected : before.server with
  | none =>
    cases query <;> simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
    all_goals change ((reply, after), next) ∈ support (pure ((none, before), previous) : ProbComp _) at supported
    all_goals rw [mem_support_pure_iff] at supported
    all_goals cases supported; exact invariant
  | some selectedServer =>
    simp only [RegistrationNativePlatformOrdinaryWorld.serverStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support ((do
      let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged
          ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead query).run
            selectedServer.records))).run before.primitive).run previous
      pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.serverTag query) performed.1.1.2
        { before with server := some { selectedServer with records := performed.1.1.1.2 }, primitive := performed.1.2 }), performed.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨performed, called, same⟩ := supported
    cases same
    have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
          (PqxdhDeploymentNative.logged
            ((MldsaServerRouting.handler PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead query).run
              selectedServer.records))).run (before.primitive, previous)) := by
      rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
      exact ⟨performed, called, rfl⟩
    have covered := RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.server
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
      PqxdhRefinement.absBytes (fun _ => selectedServer.sender) route codec.frameRead serverAllowed query
      selectedServer.records (before.primitive, previous) (invariant.1 selectedServer selected)
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    constructor
    · intro current present
      simp only [PqxdhRecordLiftWorld.produce, Option.some.injEq] at present
      cases present
      exact covered
    · exact invariant.2


theorem beacon (owner : Nat) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (serverAllowed : U64 → Prop) (beaconAllowed : Nat → Prop)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : RawCtxMixedOwner.SourceSpec.Range query)
    (invariant : CoveredWorld serverAllowed beaconAllowed before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.beaconStep setup codec reserve owner query).run before).run previous)) :
    CoveredWorld serverAllowed beaconAllowed after := by
  cases selected : before.owners[owner]? with
  | none =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support (pure ((PqxdhDeploymentNative.absent query, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant
  | some phase =>
    simp only [RegistrationNativePlatformOrdinaryWorld.beaconStep, StateT.run, selected] at supported
    change ((reply, after), next) ∈ support ((do
      let performed ← ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged
          ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))).run before.primitive).run previous
      pure ((performed.1.1.1.1, PqxdhRecordLiftWorld.produce (PqxdhDeploymentNative.beaconTag owner) performed.1.1.2
        { before with
          owners := before.owners.set owner performed.1.1.1.2.phase
          ownerRaw := Function.update before.ownerRaw owner performed.1.1.1.2.rawAttempts
          primitive := performed.1.2 }), performed.2)) : ProbComp _) at supported
    simp only [mem_support_bind_iff, mem_support_pure_iff] at supported
    obtain ⟨performed, called, same⟩ := supported
    cases same
    have actual : (performed.1.1, (performed.1.2, performed.2)) ∈ support
        ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
          (PqxdhDeploymentNative.logged
            ((PqxdhRecordLiftBeacon.handler codec.frameRead query).run ⟨phase, before.ownerRaw owner⟩))).run
              (before.primitive, previous)) := by
      rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, support_map]
      exact ⟨performed, called, rfl⟩
    have initial : BeaconCovered (beaconAllowed owner) ⟨phase, before.ownerRaw owner⟩ := by
      cases phase with
      | inactive _ => trivial
      | established shell kernel => exact invariant.2 owner shell kernel selected
    have covered := RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverage.beacon
      (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve).flattenStateT
      codec.frameRead (beaconAllowed owner) query ⟨phase, before.ownerRaw owner⟩ (before.primitive, previous) initial
      (performed.1.1.1, (performed.1.2, performed.2)) (logged_support _ _ _ _ actual)
    constructor
    · exact invariant.1
    · intro other shell kernel present
      simp only [PqxdhRecordLiftWorld.produce] at present
      by_cases same : other = owner
      · subst other
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp selected).1, Option.some.injEq] at present
        simpa only [BeaconCovered, present] using covered
      · rw [List.getElem?_set_ne (Ne.symm same)] at present
        exact invariant.2 other shell kernel present


theorem record (route : RawCtxServerRouting.SenderDecoder) (query : PqxdhRecordLiftInterface.RecordQuery)
    (serverAllowed : U64 → Prop) (beaconAllowed : Nat → Prop)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P)
    (reply : (PqxdhRecordLiftInterface.RecordSpec .O).Range query)
    (invariant : CoveredWorld serverAllowed beaconAllowed before)
    (supported : ((reply, after), next) ∈ support
      (((RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))).run before).run previous)) :
    CoveredWorld serverAllowed beaconAllowed after := by
  simp only [RegistrationNativePlatformOrdinaryWorld.guarded, StateT.run] at supported
  cases refused : CborRecordWorldClient.refusal (n := n) (.inr (.inr query)) (CborRecordWorldCursor.worldShell before) with
  | none =>
    rw [refused] at supported
    cases query with
    | inl selected =>
      cases selected with
      | inl pair => exact server setup codec reserve route (.inl pair) serverAllowed beaconAllowed before after previous next reply invariant supported
      | inr bytes => exact server setup codec reserve route (.inr bytes) serverAllowed beaconAllowed before after previous next reply invariant supported
    | inr selected =>
      rcases selected with ⟨owner, query⟩
      cases query with
      | inl plaintext => exact beacon setup codec reserve owner (.inl plaintext) serverAllowed beaconAllowed before after previous next reply invariant supported
      | inr bytes => exact beacon setup codec reserve owner (.inr bytes) serverAllowed beaconAllowed before after previous next reply invariant supported
  | some refusedReply =>
    rw [refused] at supported
    change ((reply, after), next) ∈ support (pure ((refusedReply, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant

noncomputable def records (route : RawCtxServerRouting.SenderDecoder) :
    QueryImpl (PqxdhRecordLiftInterface.RecordSpec .O) (RegistrationNativePlatformOrdinaryWorld.M n P) :=
  fun query => RegistrationNativePlatformOrdinaryWorld.guarded setup codec reserve route (.inr (.inr query))


theorem program (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (PqxdhRecordLiftInterface.RecordSpec .O) A)
    (serverAllowed : U64 → Prop) (beaconAllowed : Nat → Prop)
    (before after : PqxdhRecordLiftWorld.State n) (previous next : P) (reply : A)
    (invariant : CoveredWorld serverAllowed beaconAllowed before)
    (supported : ((reply, after), next) ∈ support
      (((simulateQ (records setup codec reserve route) work).run before).run previous)) :
    CoveredWorld serverAllowed beaconAllowed after := by
  induction work using OracleComp.inductionOn generalizing before previous after next reply with
  | pure value =>
    change ((reply, after), next) ∈ support (pure ((value, before), previous) : ProbComp _) at supported
    rw [mem_support_pure_iff] at supported
    cases supported
    exact invariant
  | query_bind query cont ih =>
    change ((reply, after), next) ∈ support ((do
      let called ← (((records setup codec reserve route query).run before).run previous)
      ((simulateQ (records setup codec reserve route) (cont called.1.1)).run called.1.2).run called.2) : ProbComp _) at supported
    rw [mem_support_bind_iff] at supported
    obtain ⟨called, actual, continued⟩ := supported
    exact ih called.1.1 called.1.2 after called.2 next reply
      (record setup codec reserve route query serverAllowed beaconAllowed before called.1.2 previous called.2 called.1.1 invariant actual)
      continued

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.server' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.server
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.beacon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.beacon
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.record
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRecordCoverageWorld.program
