-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformG3UniformOpaqueGame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterTargetCoordinates
/-! Hidden game normal form of the initial-payload left-or-right bound. For each experiment bit, each accept-ordinal/Beacon-owner target `t` and each public event `event`, the existing opaque hidden material game `InitialPayloadMaterialComparison.hidden` at accept ordinal `t.1` and selected owner `t.2` is equal in distribution to an explicit three-stage program:

1. `draw` samples the challenger prefix: the joint identity seed, the static DH scalar, the genuine KEM profile with the selected owner at position `t.2` (`RegistrationNativeG3NativeRepeatUniformBound.prior`) and the uniform ML-KEM shared-secret `candidate`, in this order;
2. one eager uniform table of initial-record materials over the `B + F` initial-key slots is drawn;
3. `after` runs the actual complete World startup from the initial World state, and on success runs the literal `RegistrationNativePlatformSelectiveEntropyExecution.run` (the actual typed compiler of the native adversary over the selective-entropy backend) under the guarded World simulation `RegistrationNativePlatformG3RecordCoupling.hidden`, with `selectedOwner := t.2`, `selectedAccept := t.1` and the KEM-early provider `RegistrationNativeSecretWordKemEarly.actual` built from the drawn profile and candidate; the analysis chronology of the G2 trace is already erased (`G3UniformOpaqueAfter.work_erase`, used through `G3UniformOpaqueNative.hidden_source`). A failed startup yields `false`.

The proof composes three existing results: `G3UniformOpaqueGame.game_source` (the private draws can precede the World startup), `G3UniformOpaqueNative.after_source` (the warm hidden source is the genuine complete World program) and `G3UniformOpaqueNative.hidden_source` (the post-startup stage is the untraced selective-entropy execution under the guarded World). The tracked game also draws one further material table that nothing reads; it is removed here by the lossless-prefix law, so the prefix carries only the four coordinates above. Every step is an exact equality or an equality in distribution: there is no loss term, no hypothesis and no cryptographic premise. `stage_opaque` and `after_opaque` additionally identify the post-startup stage with the existing `G3UniformOpaqueAfter.hidden` form, which is the form the later join with the key-free warm stack consumes, and `after_native` identifies `after` with the existing whole-World program `G3UniformOpaqueNative.actual`, whose startup is `RegistrationNativeHiddenStartup.start` under the same guarded World. -/
open OracleComp OracleSpec CoreModels Aeneas ENNReal
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)

/-- The challenger prefix of the hidden game: identity seed, static DH scalar, genuine KEM profile and uniform KEM shared-secret candidate. -/
structure Prefix (KemSK : Type) where
  seed : PqxdhJointIdentity.IdentitySeed
  scalar : PqxdhJointGapDh.ScalarBytes
  profile : RegistrationNativeSecretWordAliasOuter.Profile KemSK
  candidate : PqxdhKemIndCca.MlKemSharedSecret

variable {I KemSK Platform E A : Type} {base : OracleSpec I}

/-- The prefix draws of the hidden game at target `t`, in the tracked order; the KEM profile places the challenge key at owner `t.2`. -/
noncomputable def draw (setup : Setup base KemSK) (budget : Budget) (t : Target budget) : ProbComp (Prefix KemSK) := do
  let seed ← PqxdhJointIdentity.sampleSeed
  let scalar ← PqxdhJointGapDh.sampleScalar
  let profile ← RegistrationNativeG3NativeRepeatUniformBound.prior setup.baseImpl setup.kem budget.create t.2
  let candidate ← $ᵗ PqxdhKemIndCca.MlKemSharedSecret
  pure ⟨seed, scalar, profile, candidate⟩

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (event : PublicResult A → Bool)

/-- The post-startup stage: on a successful startup, the literal selective-entropy execution of the native adversary under the guarded World, with selected owner `t.2`, selected accept ordinal `t.1` and the KEM-early provider of the drawn prefix, observed through `event`. -/
noncomputable def stage (budget : Budget) (t : Target budget) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (initialized : Option (RegistrationNativePublicStartup.Started source) ×
      PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) : ProbComp Bool :=
  match initialized.1 with
  | none => pure false
  | some started => (fun result => event (publicResult result.1.1.1)) <$>
      RegistrationNativePlatformG3RecordCoupling.hidden setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route
        (RegistrationNativePlatformSelectiveEntropyExecution.run setup checks wire source started.credential p.seed p.scalar p.candidate
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
            p.profile.challenge p.candidate)
          t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer serverKeyId bounds .P
          (nativeAdversary bit adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKeyId⟩)
          ((started.frontend, previous), RegistrationNativePlatformG3UniformOpaqueNative.privateState none budget materials))
        initialized.2

/-- The hidden game after its prefix and material draws: the actual complete World startup from the initial World state, then `stage`. -/
noncomputable def after (budget : Budget) (t : Target budget) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform) : ProbComp Bool := do
  let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
    (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
  stage setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
    helper writer bounds bit adversary event budget t p materials previous initialized

/-- The post-startup stage is the first component of the existing opaque warm hidden form at the same cut. -/
theorem stage_opaque (budget : Budget) (t : Target budget) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (initialized : Option (RegistrationNativePublicStartup.Started source) ×
      PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    Prod.fst <$> RegistrationNativePlatformG3UniformOpaqueAfter.hidden setup checks wire route source serverKeyId
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
          p.profile.challenge p.candidate) none t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds .P (nativeAdversary bit adversary)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.decision event)
        budget p.seed p.scalar p.candidate materials previous initialized =
      stage setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame erased
        helper writer bounds bit adversary event budget t p materials previous initialized := by
  rcases initialized with ⟨_ | started, reached⟩
  · simp only [RegistrationNativePlatformG3UniformOpaqueAfter.hidden, stage, map_pure]
  · rw [RegistrationNativePlatformG3UniformOpaqueNative.hidden_source]
    simp only [Functor.map_map, stage]
    rfl

/-- `after` is the actual startup followed by the first component of the existing opaque warm hidden form at the reached cut. -/
theorem after_opaque (budget : Budget) (t : Target budget) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform) :
    after setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p materials previous =
      (do
        let initialized ← (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKeyId
          (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))
        Prod.fst <$> RegistrationNativePlatformG3UniformOpaqueAfter.hidden setup checks wire route source serverKeyId
          (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
            p.profile.challenge p.candidate) none t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer bounds .P (nativeAdversary bit adversary)
          (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.decision event)
          budget p.seed p.scalar p.candidate materials previous initialized) := by
  unfold after
  apply bind_congr
  intro initialized
  exact (stage_opaque setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds bit adversary event budget t p materials previous initialized).symm

/-- The opaque warm hidden source at the drawn prefix is exactly the startup followed by `stage`. -/
theorem after_native (budget : Budget) (t : Target budget) (p : Prefix KemSK)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform) :
    Prod.fst <$> RegistrationNativePlatformG3UniformOpaqueNative.actual setup checks wire route source serverKeyId
        (RegistrationNativeSecretWordKemEarly.actual setup.baseImpl setup.kem t.2.val p.profile.pairs p.profile.publicKey
          p.profile.challenge p.candidate) none t.2.val t.1.val view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer bounds .P (nativeAdversary bit adversary)
        (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.decision event)
        budget p.seed p.scalar p.candidate materials previous ensureInit identityIndex =
      after setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
        reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p materials previous := by
  rw [← RegistrationNativePlatformG3UniformOpaqueNative.after_source]
  unfold RegistrationNativePlatformG3UniformOpaqueNative.after after
  simp only [map_bind]
  apply bind_congr
  intro initialized
  exact stage_opaque setup checks wire route source serverKeyId view failure allocation reserveRegistration reservePeer reserveFrame
    erased helper writer bounds bit adversary event budget t p materials previous initialized

/-- Hidden game normal form: the opaque hidden material game at target `t` draws the challenger prefix, then one eager initial-material table, then runs the actual startup and the literal selective-entropy execution under the guarded World. -/
theorem hidden_form (budget : Budget) (t : Target budget) (previous : Platform) :
    RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.hidden setup checks wire route source ensureInit
        identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
        bounds bit adversary event budget t.2 previous =ᵈ
      (do
        let p ← draw setup budget t
        let materials ← $ᵗ RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)
        after setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
          reservePeer reserveFrame erased helper writer bounds bit adversary event budget t p materials previous) := by
  have reordered := (RegistrationNativePlatformG3UniformOpaqueGame.game_source setup checks wire route source ensureInit
    identityIndex serverKeyId t.1.val view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
    bounds .P (nativeAdversary bit adversary)
    (RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison.decision event) budget t.2 previous).map Prod.fst
  refine reordered.trans ?_
  unfold RegistrationNativePlatformG3UniformOpaqueGame.game RegistrationNativePlatformG3UniformOpaqueGame.draws draw
  simp only [map_bind, bind_assoc, pure_bind]
  apply _root_.EvalDistEq.bind_right
  intro seed
  apply _root_.EvalDistEq.bind_right
  intro scalar
  refine (OracleComp.EvalDistEq.bind_const _ _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro profile
  apply _root_.EvalDistEq.bind_right
  intro candidate
  apply _root_.EvalDistEq.bind_right
  intro materials
  rw [after_native setup checks wire route source ensureInit identityIndex serverKeyId view failure allocation reserveRegistration
    reservePeer reserveFrame erased helper writer bounds bit adversary event budget t ⟨seed, scalar, profile, candidate⟩ materials
    previous]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.Prefix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage_opaque' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage_opaque

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.hidden_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.hidden_form

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after_opaque' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after_opaque
