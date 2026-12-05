-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordCreateCost
/-! Actual effectful Init publication fees include the mutable writer at Core Ready and all failed prefixes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost
open BeaconcryptCore.Refinement
open PqxdhRecordLiftCtxProgramBounds (Weighted)
variable {n : Nat} {I KemSK E Auxiliary Value : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Spec" => RegistrationNativePlatformGenericBundle.Spec E n KemSK
local notation "M" => RegistrationNativePlatformGenericBundle.M source Auxiliary (OracleComp Spec)
/-- The literal generic publication source keeps World, conservative KEM and writer fees distinct. -/
def cost (packetCap : Nat) : (Spec).Domain → Nat
  | .inl (.inl query) => RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost query
  | .inl (.inr _) => 32
  | .inr _ => packetCap
private theorem writer_lift {A B : Type} (action : RustM A)
    (next : A → AdapterRegistrationWriterRequestMonad.Program E B) (cap : Nat)
    (bounded : ∀ value, (next value).run.IsTotalQueryBound cap) :
    ((AdapterRecordRequestMonad.liftRust action >>= next : AdapterRegistrationWriterRequestMonad.Program E B).run).IsTotalQueryBound cap := by
  cases action <;> simp only [AdapterRegistrationWriterRequestMonad.Program.run_bind,
    AdapterRegistrationWriterRequestMonad.Program.run_lift, pure_bind]
  · exact bounded _
  all_goals trivial
private theorem writer_query {B : Type} (query : AdapterRegistrationWriterRequestMonad.Request)
    (next : AdapterRegistrationWriterRequestMonad.Response E query → AdapterRegistrationWriterRequestMonad.Program E B)
    (cap : Nat) (bounded : ∀ value, (next value).run.IsTotalQueryBound cap) :
    ((AdapterRegistrationWriterRequestMonad.Program.query query >>= next : AdapterRegistrationWriterRequestMonad.Program E B).run).IsTotalQueryBound (cap + 1) := by
  simp only [AdapterRegistrationWriterRequestMonad.Program.run_bind, AdapterRegistrationWriterRequestMonad.Program.query]
  rw [isTotalQueryBound_query_bind_iff]
  refine ⟨by omega, ?_⟩
  intro reply
  cases reply with
  | ok value => simpa only [Nat.add_sub_cancel] using bounded value
  | fail error | div => trivial
private theorem writer_body (capacity : Usize) (packet : beaconcrypt_parse.transport.initkex) :
    (AdapterRegistrationWriterRequestMonad.Lifted.writeInit (E := E)
      (m := AdapterRegistrationWriterRequestMonad.Program E) capacity packet).run.IsTotalQueryBound 2 := by
  unfold AdapterRegistrationWriterRequestMonad.Lifted.writeInit AdapterWireRequestExtraction.encodeRecord
    AdapterWireRequestMonad.Lifted.new AdapterWireRequestMonad.Lifted.resultOk
    AdapterWireRequestMonad.Lifted.branch AdapterWireRequestMonad.Lifted.resize
    AdapterWireRequestMonad.Lifted.derefMut AdapterWireRequestMonad.Lifted.truncate
    AdapterWireRequestMonad.Lifted.fromResidual
  repeat' first
    | apply writer_lift; intro value
    | apply writer_query; intro value
    | split
    | trivial
private theorem writer_init (packet : beaconcrypt_parse.transport.initkex) :
    (AdapterRegistrationWriterRequestExtraction.encodeInit (E := E)
      (m := AdapterRegistrationWriterRequestMonad.Program E) packet).run.IsTotalQueryBound 2 := by
  unfold AdapterRegistrationWriterRequestExtraction.encodeInit
    AdapterRegistrationWriterRequestMonad.Lifted.len AdapterRegistrationWriterRequestMonad.Lifted.initCapacity
    AdapterRegistrationWriterRequestMonad.Lifted.branch AdapterRegistrationWriterRequestMonad.Lifted.fromResidual
  repeat' first
    | apply writer_lift; intro value
    | split
    | exact writer_body _ _
    | trivial
private theorem encoder_fee (packetCap : Nat) (view : registration.InitView)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (cost (E := E) (n := n) (KemSK := KemSK) packetCap)
      (((RegistrationNativePlatformGenericBundle.encoder E view).run owners).run environment) (2 * packetCap) := by
  simp only [RegistrationNativePlatformGenericBundle.encoder, RegistrationNativePlatformGenericBundle.encoderWith,
    StateT.run_lift, StateT.run_map, bind_pure_comp, Functor.map_map, Weighted, isQueryBound_map_iff]
  have bounded := PqxdhRecordLiftCtxProgramBounds.weighted_indicator (fun _ => True) packetCap _ 2
    ((isQueryBoundP_true_iff _ _).mpr (writer_init (E := E) (RegistrationNativePlatformWriter.initPacket view)))
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun _ => packetCap) _ _ _ (2 * packetCap)
  · simpa only [ite_true, Nat.mul_comm] using bounded
  · intro query
    simp [RegistrationNativePlatformGenericBundle.writerLift, cost, Weighted, isQueryBound_query_iff]
private theorem outgoing_fee (packetCap : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (query : RegistrationBeaconInitExecutor.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (cost (n := n) (E := E) (KemSK := KemSK) packetCap)
      (((RegistrationNativePlatformGenericBundle.liftLegacy (RegistrationNativePlatformGenericBundle.trustedLift (n := n) (E := E) (KemSK := KemSK))
        (RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner query)).run owners).run environment)
      (match query with | .inl (.hash _) => 64 | _ => 0) := by
  change Weighted (cost packetCap)
    (simulateQ RegistrationNativePlatformGenericBundle.trustedLift
      (((RegistrationNativeBeaconFrontend.outgoing setup source index owner query).run owners).run environment)) _
  cases query with
  | inl query =>
    cases query with
    | hash request =>
      simp [        RegistrationNativeBeaconFrontend.outgoing, RegistrationNativeBeaconFrontend.hash, RegistrationNativeBeaconFrontend.effect,
        StateT.run_lift, StateT.run_map, RegistrationNativePlatformGenericBundle.trustedLift,
        cost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.capabilityCost,
        Weighted, isQueryBound_query_iff]
    | sign request payload digest =>
      simp [RegistrationNativeBeaconFrontend.outgoing,
        StateT.run_pure, Weighted]
  | inr request =>
    simp only [RegistrationNativeBeaconFrontend.outgoing]
    split
    · simp [RegistrationNativeBeaconFrontend.logEd, StateT.run_modify, StateT.run_pure, Weighted]
    · trivial

private def Bounded (packetCap : Nat) (work : M Value) (cap : Nat) : Prop :=
  ∀ owners environment, Weighted (cost packetCap) ((work.run owners).run environment) cap
private theorem bind_fee {A B : Type} (packetCap : Nat) (work : M A) (next : A → M B)
    (firstCap nextCap : Nat) (firstBound : Bounded packetCap work firstCap)
    (nextBound : ∀ value, Bounded packetCap (next value) nextCap) :
    Bounded packetCap (work >>= next) (firstCap + nextCap) := by
  intro owners environment
  simp only [StateT.run_bind]
  exact PqxdhRecordLiftCtxProgramBounds.weighted_bind _ _ _ _ _ (firstBound owners environment)
    (fun reached => nextBound reached.1.1 reached.1.2 reached.2)

private theorem continue_fee {Input Encoded : Type} (packetCap : Nat) (action : RustM Input)
    (next : Input → M (RustM (RegistrationBeaconInitExecutor.Result Encoded))) (cap : Nat)
    (bounded : ∀ value, Bounded packetCap (next value) cap) :
    Bounded packetCap (RegistrationNativePlatformBeaconPublication.continueWith action next) cap := by
  cases action with
  | ok value => exact bounded value
  | fail error | div => intro owners environment; trivial

private theorem ready_fee (packetCap : Nat) (pending : registration.BeaconInitReady) :
    Bounded (n := n) (source := source) (E := E) (KemSK := KemSK) (Auxiliary := Auxiliary) packetCap
      (RegistrationNativePlatformBeaconPublication.ready (RegistrationNativePlatformGenericBundle.encoder E) pending) (2 * packetCap) := by
  unfold RegistrationNativePlatformBeaconPublication.ready
  apply continue_fee
  intro view
  simpa only [Nat.add_zero] using bind_fee packetCap _ _ (2 * packetCap) 0
    (encoder_fee packetCap view) (fun _ _ _ => by trivial)

private theorem hash_fee (packetCap : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconInitHash) :
    Bounded (n := n) (E := E) (Auxiliary := Auxiliary) packetCap
      (RegistrationNativePlatformBeaconPublication.fromHash
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
        (RegistrationNativePlatformGenericBundle.encoder E) pending) (64 + 2 * packetCap) := by
  unfold RegistrationNativePlatformBeaconPublication.fromHash
  apply continue_fee
  intro request
  apply bind_fee packetCap _ _ 64 (2 * packetCap)
    (outgoing_fee packetCap setup index owner (.inl (.hash request)))
  intro digest
  apply continue_fee
  intro effect
  cases effect <;> first | exact ready_fee packetCap _ | intro owners environment; trivial

private theorem ed_fee (packetCap : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (pending : registration.BeaconEd25519Signing) :
    Bounded (n := n) (E := E) (Auxiliary := Auxiliary) packetCap
      (RegistrationNativePlatformBeaconPublication.fromEd
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.outgoing setup source index owner query))
        (RegistrationNativePlatformGenericBundle.encoder E) pending) (64 + 2 * packetCap) := by
  rw [RegistrationNativePlatformBeaconPublication.fromEd.eq_def]
  apply continue_fee
  intro request
  rw [← Nat.zero_add (64 + 2 * packetCap)]
  apply bind_fee packetCap _ _ 0 (64 + 2 * packetCap)
    (outgoing_fee packetCap setup index owner (.inr request))
  intro reply
  cases actual : pending.resume reply with
  | fail error | div => intro owners environment; trivial
  | ok effect =>
    cases effect with
    | Ed25519SigningRequested next => exact ed_fee packetCap setup index owner next
    | HashRequested selected => exact hash_fee packetCap setup index owner selected
    | _ => intro owners environment; trivial
termination_by RegistrationBeaconInitExecutor.edRank pending
decreasing_by exact RegistrationBeaconInitExecutor.ed_rank pending reply next actual

/-- Complete actual effectful Init publication pays its shared hash and at most two writer leaves, under arbitrary source replies. -/
theorem publication_fee (packetCap : Nat) (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (cost (n := n) (E := E) (KemSK := KemSK) packetCap)
      (((RegistrationNativePlatformBeaconPublication.begin
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner query))
        (RegistrationNativePlatformGenericBundle.encoder E) ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin).run owners).run environment)
      (64 + 2 * packetCap) := by
  suffices bounded : Bounded (Auxiliary := Auxiliary) packetCap
      (RegistrationNativePlatformBeaconPublication.begin
        (fun query => RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
          (RegistrationNativeBeaconFrontend.outgoing (n := n) setup source index owner query))
        (RegistrationNativePlatformGenericBundle.encoder E) ⟨owner.pin.binding⟩ (RegistrationNativeBeaconFrontend.inputs setup owner)
        ⟨PqxdhRootTableInitialization.rootArray (setup.dh.publicKey oneTime)⟩ owner.pin) (64 + 2 * packetCap) from bounded owners environment
  unfold RegistrationNativePlatformBeaconPublication.begin
  apply continue_fee
  intro effect
  cases effect <;> first | exact ed_fee packetCap setup index owner _ | intro current reached; trivial

private theorem sample_fee (packetCap : Nat) (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState Auxiliary) :
    Weighted (cost (n := n) (E := E) (KemSK := KemSK) packetCap)
      (((RegistrationNativePlatformGenericBundle.liftLegacy RegistrationNativePlatformGenericBundle.trustedLift
        (RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar)).run owners).run environment) 32 := by
  change Weighted (cost packetCap)
    (simulateQ RegistrationNativePlatformGenericBundle.trustedLift
      (((RegistrationNativeBeaconFrontend.sample PqxdhJointGapDh.sampleScalar).run owners).run environment)) 32
  have weighted := RegistrationNativeWeightedContext.probability_bound (fun _ => 1) 1 (fun _ => rfl)
    PqxdhJointGapDh.sampleScalar 32 PqxdhJointGapDh.sampleScalar_uniform
  have interpreted := RegistrationNativeWeightedContext.run_bound (fun _ => 1)
    (fun query : (RegistrationNativeBeaconFrontend.Trusted n KemSK).Domain =>
      cost (n := n) (E := E) (KemSK := KemSK) packetCap (.inl query))
    (fun query => RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (mldsaSource := source)
      (Auxiliary := Auxiliary) (.inl query))
    PqxdhJointGapDh.sampleScalar 32 owners environment (by simpa only [Nat.one_mul] using weighted)
    (fun query first second => by
      simp [RegistrationNativeBeaconFrontend.effect, StateT.run_lift, StateT.run_map,
        cost, RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeEffects.effectCost,
        Weighted, isQueryBound_query_iff])
  simp only [RegistrationNativeBeaconFrontend.sample]
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (spec := RegistrationNativeBeaconFrontend.Trusted n KemSK)
    (fun query => cost (n := n) (E := E) (KemSK := KemSK) packetCap (.inl query)) _ _ _ 32 interpreted
  intro query
  simp [RegistrationNativePlatformGenericBundle.trustedLift, Weighted, isQueryBound_query_iff]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientResourceNativeWordBundleCost.publication_fee
