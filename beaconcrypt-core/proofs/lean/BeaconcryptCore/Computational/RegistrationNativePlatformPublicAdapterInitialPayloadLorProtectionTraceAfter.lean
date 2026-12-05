-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace
/-! The R1 protection invariant holds on every run of the hidden game `LorHiddenForm.after`.

`LorProtectionTrace.challenge_selected` is stated on `LorProtectionTraceHiddenWarm.warm`, the actual native warm hidden run instrumented with callback snapshots. This module proves that this run is exactly the run inside the game. At the final concrete configuration (wire `RegistrationNativeConcreteCodec.wire`, routing `PublicAdapterRouting.route`, packet writer `ConcreteSource.writer reservePackets`), `stage_warm` shows that the post-startup stage of `LorHiddenForm.after` equals the public event of the instrumented warm run (using `LorProtectionTraceAfterExecution.execution` and the snapshot erasure `HiddenWarm.warm_erases`), and `after_warm` gives the whole game after its draws as the actual startup followed by that event. `Protected` names the per-result R1 conclusion and `warm_protected` packages `challenge_selected` as it. `after_selected` then concludes that every outcome of the game arises from a failed startup (outcome `false`) or from a supported instrumented warm run after a successful startup receipt, whose public event is the outcome and whose recorded history is protected. The premises are the actual prefix draw support and the original per-publication `Respects` budget; there is no source-equality, uniqueness, success or cryptographic premise. The link to the S2 slot tracker remains I-WP-R2. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm (Prefix)
open RegistrationNativePlatformPublicAdapterTargetCoordinates (Target)
open RegistrationNativePlatformPublicAdapterInitialPayloadMaterialComparison (PublicResult publicResult nativeAdversary)
variable {I KemSK Platform E A : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (source : RegistrationNativeMldsa.Source)
    (budget : PqxdhDeploymentInterface.Budget) (t : Target budget) (p : Prefix KemSK)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (reservePackets : Usize → StateT Platform ProbComp (core.result.Result Unit E))
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (adversary : RegistrationNativeExperiment.Public →
      OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (event : PublicResult A → Bool)

local notation "wire" => RegistrationNativePlatformConcreteSource.wire
local notation "codecWire" => RegistrationNativeConcreteCodec.wire
local notation "route" => RegistrationNativePlatformPublicAdapterRouting.route
local notation "canonical" => RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire
local notation "NativeFullState" => RegistrationNativeLedger.State × (RegistrationNativePlatformPublicFrontend.State source Platform ×
  (RegistrationNativeSelectiveHiddenInterpreter.State (budget.cap 4 + budget.cap 5) KemSK RegistrationNativeKemSwitchSource.Phase ×
    PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)))
open RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHistory (Step)
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor)
open RegistrationNativePlatformPublicAdapterInitialPayloadEligibility (PublicTarget PublicJ)

omit primitive in
private theorem wire_source : RegistrationNativePlatformConcreteSource.wire = RegistrationNativeConcreteCodec.wire := rfl

omit primitive in
private theorem run_map {NativeState V W : Type} (crypto : Pqxdh.Crypto) (wire' : RegistrationNativeWire.Wire)
    (bounds' : PqxdhDeploymentInterface.FreshBounds)
    (typed : QueryImpl RegistrationNativeRawAdapter.TypedSpec (StateT NativeState ProbComp))
    (f : V → W) (work : OracleComp (RegistrationNativeInterface.ModeSpec .P) V) (before : NativeState) :
    RegistrationNativeFullCompiler.run crypto wire' serverKid bounds' typed .P (f <$> work) before =
      Prod.map f id <$> RegistrationNativeFullCompiler.run crypto wire' serverKid bounds' typed .P work before := by
  unfold RegistrationNativeFullCompiler.run
  simp only [RegistrationNativeInterface.asModeO, simulateQ_map, StateT.run_map]
  rfl

/-- On a successful startup, the post-startup stage of the hidden game at the final concrete configuration is the public event of the R1 instrumented native warm run, read off its adversary output and monitor. -/
theorem stage_warm (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5)) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage setup checks codecWire route source serverKid
        view failure allocation reserveRegistration reservePeer reserveFrame erased helper
        (RegistrationNativePlatformConcreteSource.writer reservePackets) bounds bit adversary event budget t p materials previous
        (some started, reached) =
      (fun result => event (publicResult
          (⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩, result.1))) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks source budget t p
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩) materials previous started reached := by
  have erased' := RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_erases setup checks source
    budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit
    (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩) materials previous started reached
  have projected : ∀ (X : Type) (g : (A × RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.Monitor) → X),
      (fun result => g result.1) <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks source budget t p
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩) materials previous started reached =
      (fun result => g result.1) <$> (Prod.map id Prod.fst <$>
        RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks source budget t p
          view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds bit
          (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩) materials previous started reached) := by
    intro X g
    rw [Functor.map_map]
    rfl
  rw [← wire_source]
  rw [projected _ (fun result => event (publicResult
    (⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩, result))), erased']
  dsimp only
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.stage RegistrationNativePlatformG3RecordCoupling.hidden
  dsimp only
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.execution]
  unfold nativeAdversary
  rw [run_map]
  simp only [Functor.map_map]
  rfl

/-- The hidden game after its prefix and material draws is the actual startup followed, on success, by the public event of the R1 instrumented native warm run at the reached World; a failed startup yields `false`. -/
theorem after_warm (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform) :
    RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks codecWire route source ensureInit
        identityIndex serverKid view failure allocation reserveRegistration reservePeer reserveFrame erased helper
        (RegistrationNativePlatformConcreteSource.writer reservePackets) bounds bit adversary event budget t p materials previous =
      (RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKid
          (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5)) >>=
        fun initialized => match initialized.1 with
          | none => pure false
          | some started => (fun result => event (publicResult
                (⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩, result.1))) <$>
              RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks source budget t p
                view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid bounds
                bit (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩) materials previous started
                initialized.2 := by
  unfold RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after
  apply bind_congr
  rintro ⟨_ | started, reached⟩
  · rfl
  · exact stage_warm setup checks source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased
      helper reservePackets serverKid bounds bit adversary event materials previous started reached

/-- The R1 protection property of one instrumented warm result: every material request reached by a Build of the frozen eligible designated session (PublicJ, not Changed, pick = some t) in its recorded callback history satisfies `InstallKernelStorage.Selected`. -/
def Protected (started : RegistrationNativePublicStartup.Started source)
    (result : (A × Monitor) × (NativeFullState × List (Step NativeFullState))) : Prop :=
  ∀ designation : PublicTarget, result.1.2.selected = some designation →
    PublicJ setup.source.crypto (RegistrationNativeWire.ledgerCodec canonical) designation →
    ¬ RegistrationNativePlatformPublicAdapterInitialPayloadOriginEvent.Changed setup.source.crypto
      (RegistrationNativeWire.ledgerCodec canonical) designation →
    RegistrationNativePlatformPublicAdapterInitialPayloadLorPick.pick setup.source.crypto canonical budget designation = some t →
    ∀ snapshot ∈ result.2.2, ∀ application : Option Pqxdh.Bytes,
      snapshot.query = .inl (.inr (.build designation.session application)) →
      ∀ output ∈ support
        (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenBuildObservation.observed
          setup canonical route (RegistrationNativeMldsa.owned source started.credential) p.seed p.scalar p.candidate
          t.2.val p.profile.pairs p.profile.publicKey p.profile.challenge view failure allocation erased helper
          (RegistrationNativePlatformConcreteSource.writer reservePackets) reservePeer source designation.session
          (RegistrationNativeRawAdapter.application application) snapshot.before.2),
      ∀ message ∈ output.1.2, RegistrationNativeInstallKernelStorage.Selected setup p.seed p.scalar p.candidate message

/-- Every supported instrumented warm result after a successful startup receipt from the initial World is `Protected`; this is `LorProtectionTrace.challenge_selected` packaged per result. -/
theorem warm_protected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (bounded : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget work)
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5))
    (previous : Platform) (started : RegistrationNativePublicStartup.Started source)
    (reached : PqxdhRecordLiftWorld.State (budget.cap 4 + budget.cap 5))
    (startup : (some started, reached) ∈ support
      ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKid
        (setup.joint.publicKeys p.seed)).run PqxdhRecordLiftWorld.initial))
    (result : (A × Monitor) × (NativeFullState × List (Step NativeFullState)))
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks
      source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets serverKid
      bounds bit work materials previous started reached)) :
    Protected setup source budget t p view failure allocation reservePeer erased helper reservePackets started result := by
  intro designation stored eligible unchanged picked snapshot inHistory application queried output observed message demanded
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace.challenge_selected setup checks source budget t p
    view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets drawn ensureInit
    identityIndex serverKid bounds bit work bounded materials previous started reached startup result supported
    designation stored eligible unchanged picked snapshot inHistory application queried output observed message demanded

/-- Every outcome of the hidden game at the final concrete configuration comes either from a failed startup (outcome `false`) or from a supported R1 instrumented warm run after a successful startup receipt, whose public event is the outcome and whose recorded history is `Protected`. -/
theorem after_selected (drawn : p ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.draw setup budget t))
    (bounded : ∀ publication, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Respects budget (adversary publication))
    (materials : RegistrationNativeG3Tables.MaterialTable (budget.cap 4 + budget.cap 5)) (previous : Platform)
    (outcome : Bool)
    (supported : outcome ∈ support
      (RegistrationNativePlatformPublicAdapterInitialPayloadLorHiddenForm.after setup checks codecWire route source ensureInit
        identityIndex serverKid view failure allocation reserveRegistration reservePeer reserveFrame erased helper
        (RegistrationNativePlatformConcreteSource.writer reservePackets) bounds bit adversary event budget t p materials previous)) :
    ∃ initialized ∈ support ((RegistrationNativePublicStartupFrame.startup setup source ensureInit identityIndex serverKid
        (setup.joint.publicKeys p.seed)).run (PqxdhRecordLiftWorld.initial (n := budget.cap 4 + budget.cap 5))),
      (initialized.1 = none ∧ outcome = false) ∨
      ∃ started, initialized.1 = some started ∧
        ∃ result ∈ support (RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm setup checks
            source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased helper reservePackets
            serverKid bounds bit (adversary ⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩)
            materials previous started initialized.2),
          outcome = event (publicResult (⟨setup.joint.publicKeys p.seed, started.credential.publicKey, serverKid⟩, result.1)) ∧
          Protected setup source budget t p view failure allocation reservePeer erased helper reservePackets started result := by
  rw [after_warm, support_bind] at supported
  simp only [Set.mem_iUnion, exists_prop] at supported
  obtain ⟨⟨_ | started, reached⟩, initialized, reachedOutcome⟩ := supported
  · refine ⟨_, initialized, Or.inl ⟨rfl, ?_⟩⟩
    simpa using reachedOutcome
  · rw [support_map] at reachedOutcome
    obtain ⟨result, resultSupported, rfl⟩ := reachedOutcome
    refine ⟨_, initialized, Or.inr ⟨started, rfl, result, resultSupported, rfl, ?_⟩⟩
    exact warm_protected setup checks source budget t p view failure allocation reserveRegistration reservePeer reserveFrame erased
      helper reservePackets ensureInit identityIndex serverKid bounds bit drawn _ (bounded _) materials previous started reached
      initialized result resultSupported
#guard_full_output_values stage_warm includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfterExecution.execution, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceHiddenWarm.warm_erases]
#guard_full_output_values after_warm includes [stage_warm]
#guard_full_output_values warm_protected includes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTrace.challenge_selected]
#guard_full_output_values after_selected includes [after_warm, warm_protected]
#guard_full_output_values after_selected excludes [RegistrationNativeSecretWordChecked.material, RegistrationNativeSecretWordChecked.implementation, RegistrationNativeSecretWordCheckedFrontend.implementation]
#guard_full_output_values after_selected excludes [RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceNative.closed, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceCall.typed, RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceTyped.sourceTyped]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.stage_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.stage_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.after_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.after_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.Protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.Protected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.warm_protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.warm_protected

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.after_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorProtectionTraceAfter.after_selected
