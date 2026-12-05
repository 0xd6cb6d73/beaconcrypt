-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkCreate
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost

/-! Literal publication bills transfer through every actual changing Word state. Zero-fee administrative effects remain genuine pure state changes; actual hash/coin/provider/writer work is not erased. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhRecordLiftInterface
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Auxiliary Value : Type}
variable {base : OracleSpec I}

/-- A literal weighted bill transfers through all dependent replies and full reached states. -/
theorem weighted_state_cost {ι κ State A : Type} {spec : OracleSpec ι} {targetSpec : OracleSpec κ}
    (impl : QueryImpl spec (StateT State (OracleComp targetSpec))) (fee : spec.Domain → Nat)
    (work : OracleComp spec A) (count factor : Nat) (bounded : Weighted fee work count)
    (step : ∀ query before, ((impl query).run before).IsTotalQueryBound (fee query * factor))
    (before : State) : ((simulateQ impl work).run before).IsTotalQueryBound (count * factor) := by
  apply IsQueryBound.simulateQ_run_of_step
    (combine := Nat.add) (mapBudget := fun budget => budget * factor)
    (stepBudget := fun query _ => fee query * factor) bounded ?_ ?_ ?_ before
  · intro γ δ firstWork next first second firstBound nextBound
    exact isTotalQueryBound_bind firstBound nextBound
  · intro query budget state allowed
    exact step query state
  · intro query budget allowed
    change fee query * factor + (budget - fee query) * factor = budget * factor
    have reduced : fee query + (budget - fee query) = budget := by omega
    simpa only [Nat.add_mul] using congrArg (fun amount => amount * factor) reduced

/-- A source fee of zero denotes actual pure administrative state work in this opaque World. -/
theorem effects_zero_cost (query : (EnvEffects n).Domain)
    (zero : RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query = 0)
    (before : WorldH n) : ((effectsH query).run before).IsTotalQueryBound 0 := by
  rcases query with coin | request
  · simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost] at zero
  · cases request with
    | peerPresent keyId => trivial
    | ownerPresent owner => trivial
    | appendOwner keyId pin phase => trivial
    | advanceOwner owner phase =>
      simp only [effectsH, capabilityH, StateT.run]
      split
      · split <;> trivial
      · trivial
    | hash bytes =>
      simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost] at zero
    | installServer keyId binding reference =>
      cases reference with
      | hidden slot =>
        simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost] at zero
      | known kernel =>
        simp only [effectsH, capabilityH, installServerRefH, StateT.run]
        split
        · trivial
        · split <;> trivial
    | installBeacon owner shell reference =>
      cases reference with
      | hidden slot =>
        simp [RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.seedCost] at zero
      | known kernel =>
        simp only [effectsH, capabilityH, installBeaconRefH, StateT.run]
        split <;> trivial

/-- The configured source writer retains every actual reservation, serialization result and platform poststate. -/
theorem packet_writer_cost
    (reserve : Usize → StateT P ProbComp (core.result.Result Unit E)) (cap : Nat)
    (bounded : ∀ amount before, ((reserve amount).run before).IsTotalQueryBound cap)
    (query : (AdapterRegistrationWriterRequestMonad.Spec E).Domain) (before : StateH n source P KemSK) :
    ((platformWorkH (RegistrationNativePlatformConcreteSource.writer reserve query)).run before).IsTotalQueryBound cap := by
  exact platform_work_cost _ cap
    (fun state => RegistrationNativePlatformPublicExternalWriters.writer_bound reserve cap bounded query state) before

/-- The complete actual publication retains the original shared-hash and two writer fees. -/
def publicationCost (qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  (64 + 2 * caps.packet) * trustedCost qKeygen qEncap

local notation "Quoted" => RegistrationNativePlatformGenericBundle.M source Auxiliary
  (OracleComp (RegistrationNativePlatformGenericBundle.Spec E n KemSK))

private theorem quoted_effect_bill (cap : Nat) (query : (EnvEffects n).Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost cap)
      (((RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.effect query) : Quoted _).run owners).run env)
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query) := by
  change Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost cap)
    ((fun reply => ((reply, owners), env)) <$>
      (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query (.inl (.inl query)))))
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query)
  exact RegistrationNativeWeightedContext.map_bound _ _ _ _
    (RegistrationNativeWeightedContext.query_bound
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost (n := n) (E := E) (KemSK := KemSK) cap)
      (.inl (.inl query)))

private theorem quoted_sample_bill (cap : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost cap)
      (((RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar) : Quoted _).run owners).run env) 32 := by
  have bounded := RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl)
    PqxdhJointGapDh.sampleScalar 32 PqxdhJointGapDh.sampleScalar_uniform
  have actual := RegistrationNativeWeightedContext.run_bound (fun _ => 1)
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost (n := n) (E := E) (KemSK := KemSK) cap)
    (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
      (RegistrationNativeBeaconFrontend.effect (.inl query))) PqxdhJointGapDh.sampleScalar 32 owners env
    (by simpa only [Nat.one_mul] using bounded)
    (by
      intro query current environment
      exact quoted_effect_bill cap (.inl query) current environment)
  simpa only [RegistrationNativeBeaconFrontend.sample, RegistrationNativePlatformGenericBundle.liftLegacy_simulate] using actual

private noncomputable def publicationTail (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes) :
    Quoted (RustM (Option (alloc.vec.Vec U8))) := do
  let published ← RegistrationNativePlatformBeaconPublication.begin
    (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
      (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
    (RegistrationNativePlatformGenericBundle.encoder E) ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
    ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin
  match published with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok (.Err _) => pure (.ok none)
  | .ok (.Ok finished) => do
    RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
      (RegistrationNativeBeaconFrontend.updatePhase index (.initSent finished.pending oneTime))
    let _ ← RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
      (RegistrationNativeBeaconFrontend.effect (.inr (.advanceOwner owner.worldOwner .initSent)))
    pure (.ok (some finished.encoded))

private theorem quoted_tail_bill (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (cap index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost cap)
      (((publicationTail (E := E) (n := n) setup index owner oneTime).run owners).run env) (64 + 2 * cap) := by
  simp only [publicationTail, StateT.run_bind]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ (64 + 2 * cap) 0
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee
      cap setup index owner oneTime owners env)
  intro published
  rcases published with ⟨⟨published, current⟩, environment⟩
  cases published with
  | fail error => trivial
  | div => trivial
  | ok result =>
    cases result with
    | Err error => trivial
    | Ok finished =>
      let updated := match current[index]? with
        | none => current
        | some previous => current.set index { previous with phase := .initSent finished.pending oneTime }
      change Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost cap)
        ((fun _ : Bool => ((RustM.ok (some finished.encoded), updated), environment)) <$>
          (liftM ((RegistrationNativePlatformGenericBundle.Spec E n KemSK).query
            (.inl (.inl (.inr (.advanceOwner owner.worldOwner .initSent))))))) 0
      simp [Weighted, isQueryBound_map_iff, isQueryBound_query_iff,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost]

private theorem quoted_program_bill (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (cap index : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (env : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost cap)
      (((RegistrationNativePlatformGenericBundle.program (n := n) E setup source index).run owners).run env) (96 + 2 * cap) := by
  simp only [RegistrationNativePlatformGenericBundle.program, RegistrationNativePlatformGenericBundle.bundle,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases owned : owners[index]? with
  | none => trivial
  | some owner =>
    dsimp only
    cases phase : owner.phase with
    | fresh =>
      simp only [StateT.run_bind]
      apply PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ (32 + (64 + 2 * cap)) _ ?_ (by omega)
      apply PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ 32 (64 + 2 * cap) (quoted_sample_bill cap owners env)
      intro sampled
      rcases sampled with ⟨⟨oneTime, current⟩, environment⟩
      have tailBound := quoted_tail_bill (n := n) (E := E) setup cap index owner oneTime current environment
      simp only [publicationTail, StateT.run_bind] at tailBound
      convert tailBound using 1
      congr 1
      funext actual
      rcases actual with ⟨⟨reply, afterOwners⟩, afterEnv⟩
      cases reply with
      | fail error => rfl
      | div => rfl
      | ok result => cases result <;> rfl
    | freshWithCoins oneTime =>
      dsimp only
      simp only [StateT.run_bind]
      have bounded := PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ (64 + 2 * cap) (96 + 2 * cap)
        (quoted_tail_bill (n := n) (E := E) setup cap index owner oneTime owners env) (by omega)
      simp only [publicationTail, StateT.run_bind] at bounded
      convert bounded using 1
      congr 1
      funext actual
      rcases actual with ⟨⟨reply, afterOwners⟩, afterEnv⟩
      cases reply with
      | fail error => rfl
      | div => rfl
      | ok result => cases result <;> rfl
    | initSent pending oneTime => trivial
    | established completed => trivial
    | aborted control => trivial

open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}

/-- Every actual publication callback supplies its weighted fee at EVERY full Word state. -/
theorem bundle_handler_fee_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (packetsBound : ∀ amount state, ((configuration.reservePackets amount).run state).IsTotalQueryBound caps.packet)
    (query : (RegistrationNativePlatformGenericBundle.Spec E n KemSK).Domain)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      cfg.writer query).run before).IsTotalQueryBound
      (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost caps.packet query *
        trustedCost qKeygen qEncap) := by
  let cfg := cfgAt configuration target ready prepared
  cases query with
  | inl trusted =>
    cases trusted with
    | inl effect =>
      by_cases zero : RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost effect = 0
      · have actual := finish_native_cost (worldWorkH (effectsH effect)) 0
          (fun state => world_work_cost (effectsH effect) 0 (fun world => effects_zero_cost effect zero world) state) before
        simpa only [bundleHandlerH, trustedCreateH,
          RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.cost, zero, Nat.zero_mul] using actual
      · exact (trusted_create_cost configuration target ready prepared (.inl effect) before qKeygen qEncap
          keygenBound encapBound functional).mono (by
          change trustedCost qKeygen qEncap ≤
            RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost effect * trustedCost qKeygen qEncap
          have positive : 1 ≤ RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost effect := by omega
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (trustedCost qKeygen qEncap) positive)
    | inr primitive =>
      exact (trusted_create_cost configuration target ready prepared (.inr primitive) before qKeygen qEncap
        keygenBound encapBound functional).mono (by
        change trustedCost qKeygen qEncap ≤ 32 * trustedCost qKeygen qEncap
        omega)
  | inr writer =>
    exact (packet_writer_cost configuration.reservePackets caps.packet packetsBound writer before).mono (by
      change caps.packet ≤ caps.packet * trustedCost qKeygen qEncap
      have positive : 1 ≤ trustedCost qKeygen qEncap := by unfold trustedCost; omega
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left caps.packet positive)

/-- The actual publication retains both detached local poststates and the same complete changing Word. -/
theorem publication_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (packetsBound : ∀ amount state, ((configuration.reservePackets amount).run state).IsTotalQueryBound caps.packet)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvH) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((simulateQ (bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer)
      (((RegistrationNativePlatformBeaconPublication.begin
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.outgoing (n := n) cfg.setup source index owner query))
        (RegistrationNativePlatformGenericBundle.encoder E) ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs cfg.setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (cfg.setup.dh.publicKey oneTime)⟩ owner.pin).run owners).run env)).run before).IsTotalQueryBound
      (publicationCost qKeygen qEncap caps) := by
  exact weighted_state_cost _ _ _ (64 + 2 * caps.packet) (trustedCost qKeygen qEncap)
    (RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee
      caps.packet (cfgAt configuration target ready prepared).setup index owner oneTime owners env)
    (fun query state => bundle_handler_fee_cost configuration target ready prepared caps qKeygen qEncap
      keygenBound encapBound functional packetsBound query state) before

/-- The actual Bundle includes the original optional32-byte draw before its publication and phase advance. -/
def bundleCost (qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  (96 + 2 * caps.packet) * trustedCost qKeygen qEncap

/-- Complete actual Bundle retains all writer/Rust outcomes and fresh-commits local fields over the same reached Word. -/
theorem bundle_cost
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) (qKeygen qEncap : Nat)
    (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps key)).IsTotalQueryBound qEncap)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
    (packetsBound : ∀ amount state, ((configuration.reservePackets amount).run state).IsTotalQueryBound caps.packet)
    (index : Nat) (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((bundleH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer index).run
      before).IsTotalQueryBound (bundleCost qKeygen qEncap caps) := by
  let cfg := cfgAt configuration target ready prepared
  apply beacon_work_cost _ (bundleCost qKeygen qEncap caps) _ before
  intro owners env current
  change ((simulateQ (bundleHandlerH cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge cfg.writer)
    (((RegistrationNativePlatformGenericBundle.program E cfg.setup source index).run owners).run env)).run current).IsTotalQueryBound
      ((96 + 2 * caps.packet) * trustedCost qKeygen qEncap)
  exact weighted_state_cost _ _ _ (96 + 2 * caps.packet) (trustedCost qKeygen qEncap)
    (quoted_program_bill cfg.setup caps.packet index owners env)
    (fun query state => bundle_handler_fee_cost configuration target ready prepared caps qKeygen qEncap
      keygenBound encapBound functional packetsBound query state) current

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_state_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_state_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_zero_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_zero_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.packet_writer_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.packet_writer_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.publicationCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.publicationCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_handler_fee_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_handler_fee_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.publication_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.publication_cost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundleCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundleCost
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_state_cost includes [
  OracleComp.IsQueryBound.simulateQ_run_of_step]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_zero_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.packet_writer_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalWriters.writer_bound,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_handler_fee_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.effects_zero_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.trusted_create_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.packet_writer_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.publication_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_state_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_handler_fee_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.beacon_work_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.weighted_state_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformGenericBundle.program]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.bundle_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
