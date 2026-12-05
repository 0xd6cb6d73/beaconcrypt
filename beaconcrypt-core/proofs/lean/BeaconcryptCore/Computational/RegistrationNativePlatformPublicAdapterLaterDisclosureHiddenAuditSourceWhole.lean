-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditSourceEnvironment

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Whole original startup, preparation, ledger and post source composition at a fixed full-output table. The assigned graph is supplied by the actual cold initialization, while concrete overflow and all startup failures remain. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot WorldSpec effectLift coinLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeEntropyRun (Outcome)
open RegistrationNativeG3GuardedMaterializedWorld (realize)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

noncomputable def fixedPointRun {A : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryWorldPointSpec n) A) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    OracleComp (WorldSpec n) (A × RegistrationNativeG3FirstTouch.Alloc n) :=
  (simulateQ (entryWorldFixed outputs) work).run allocator

private theorem run_point_bind {A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryWorldPointSpec n) A) (next : A → OracleComp (EntryWorldPointSpec n) B)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    fixedPointRun outputs (work >>= next) allocator =
      (fixedPointRun outputs work allocator >>= fun result => fixedPointRun outputs (next result.1) result.2) := by
  simp only [fixedPointRun, simulateQ_bind, StateT.run_bind]

private theorem run_point_map {A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryWorldPointSpec n) A) (f : A → B) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    fixedPointRun outputs (f <$> work) allocator = Prod.map f id <$> fixedPointRun outputs work allocator := by
  simp only [fixedPointRun, simulateQ_map, StateT.run_map, Prod.map_def, id_eq]

private theorem run_point_prefix {A B : Type} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (WorldSpec n) A) (next : A → OracleComp (EntryWorldPointSpec n) B)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    fixedPointRun outputs (simulateQ entryWorldOriginal work >>= next) allocator =
      (work >>= fun value => fixedPointRun outputs (next value) allocator) := by
  rw [run_point_bind]
  simp only [fixedPointRun, entry_world_original_fixed, bind_map_left]

private theorem run_state {I S A : Type} {spec : OracleSpec I} (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) (work : OracleComp spec A)
    (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n) :
    fixedPointRun outputs ((simulateQ impl work).run before) allocator =
      (fun result : A × (S × RegistrationNativeG3FirstTouch.Alloc n) => ((result.1, result.2.1), result.2.2)) <$>
        (simulateQ (entryWorldFixedHandler outputs impl) work).run (before, allocator) := by
  have actual := congrArg (fun distribution =>
    (fun result : A × (S × RegistrationNativeG3FirstTouch.Alloc n) => ((result.1, result.2.1), result.2.2)) <$> distribution)
    (entry_world_fixed_nested outputs impl work before allocator)
  simpa only [fixedPointRun, Functor.map_map, Prod.mk.eta, id_map'] using actual.symm

private theorem first_phase_seed {I S A B : Type} {spec : OracleSpec I}
    (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (left right : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) (work : OracleComp spec A)
    (pack : A × S → B) (before : S) (allocator : RegistrationNativeG3FirstTouch.Alloc n)
    (source : simulateQ (realize seeds) ((simulateQ (entryWorldFixedHandler outputs left) work).run (before, allocator)) =
      (simulateQ (entryWorldFixedHandler outputs right) work).run (before, allocator)) :
    simulateQ (realize seeds) (fixedPointRun outputs (pack <$> (simulateQ left work).run before) allocator) =
      fixedPointRun outputs (pack <$> (simulateQ right work).run before) allocator := by
  rw [run_point_map, run_point_map, run_state, run_state]
  simp only [Functor.map_map, simulateQ_map, Prod.map_def, id_eq]
  exact congrArg (fun distribution =>
    (fun result : A × (S × RegistrationNativeG3FirstTouch.Alloc n) => (pack (result.1, result.2.1), result.2.2)) <$> distribution) source

private theorem post_world_seed {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (hmac : PqxdhSecretInputKdf.HmacSha512) (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec A) :
    simulateQ (realize seeds)
      (simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld hmac) work) =
      simulateQ (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld hmac) work := by
  rw [← QueryImpl.simulateQ_compose]
  have neutral : realize seeds ∘ₛ RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld hmac =
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postWorld hmac := by
    funext query
    rcases query with coin | request
    · rfl
    · cases request <;> rfl
  rw [neutral]

private theorem post_step_seed {S Value Out : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → S → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (outcome : Outcome S Value) :
    simulateQ (realize seeds)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation outcome) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation outcome := by
  cases outcome with
  | none => rfl
  | some result =>
    rcases result with ⟨born, ⟨value, ledger⟩, state⟩
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, simulateQ_map, post_world_seed]

section Gated
variable {E I Failure : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit Failure))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
local notation "pointN" hidden => ghostPointNative setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper reserveFrame hidden selectedAccept selected prepared
include table

/-- The complete original first ledger phase and adaptive post have the exact known fixed source after materialization. The post remains the original coin/hash/HMAC program and preserves all outcomes. -/
theorem point_gated_source_seed {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (initial : EA n mlSource KemSK P × Log n)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (allocator : RegistrationNativeG3FirstTouch.Alloc n) (prior : AssignedEA seeds initial allocator) :
    simulateQ (realize seeds)
      (fixedPointRun outputs (ghostPointGatedProgram setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper reserveFrame true selectedAccept selected prepared
        crypto codec serverKeyId bounds work created initial hmac continuation) allocator) =
      fixedPointRun outputs (ghostPointGatedProgram setup checks representation writer credential view failure allocation
        reserveRegistration reservePeer erased helper reserveFrame false selectedAccept selected prepared
        crypto codec serverKeyId bounds work created initial hmac continuation) allocator := by
  unfold ghostPointGatedProgram
  rw [run_point_bind, run_point_bind, simulateQ_bind]
  rw [first_phase_seed outputs seeds (pointN true) (pointN false)
    (RegistrationNativeLedger.wrap crypto codec serverKeyId bounds (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work))
    (fun result => some (PqxdhRegistrationJointServerBirth.encode created, result)) initial allocator
    (native_program_source_seed outputs seeds table setup checks representation writer credential view failure allocation
      reserveRegistration reservePeer erased helper selectedAccept selected prepared reserveFrame _ initial allocator prior)]
  apply bind_congr
  rintro ⟨outcome, allocated⟩
  simp only [fixedPointRun, entry_world_original_fixed, simulateQ_map, post_step_seed]

end Gated

private theorem world_coins_seed {A : Type} (seeds : Slot n → PqxdhRecordLiftSeed.Seed) (work : ProbComp A) :
    simulateQ (realize seeds) (simulateQ coinLift work) = simulateQ coinLift work := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

/-- Internal projection retaining the actual birth, first/post value and ledger, source rendering frame and complete log, while forgetting only the entry output memo. -/
def decoratedFrame {Value : Type} (outcome : Outcome (EA n mlSource KemSK P × Log n) Value) :
    Outcome (EA n mlSource KemSK P × Log n) Value :=
  outcome.map fun result => (result.1, result.2.1, (ghostEAFrame result.2.2.1, result.2.2.2))

/-- The stronger internal source frame retains the required public-result/log/inFlight projection. -/
theorem decorated_frame_public {Value : Type} (outcome : Outcome (EA n mlSource KemSK P × Log n) Value) :
    decoratedPublic (decoratedFrame outcome) = decoratedPublic outcome := by
  cases outcome <;> rfl

/-- Material-related complete original hidden executions agree on the stronger internal rendering frame and actual log. -/
theorem ghost_outcome_frame {Value World : Type}
    (first second : (Outcome (EA n mlSource KemSK P × Log n) Value × RegistrationNativeG3FirstTouch.Alloc n) × World)
    (related : GhostOutcomeRelated first second) : decoratedFrame first.1.1 = decoratedFrame second.1.1 := by
  rcases first with ⟨⟨first, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some right => exact False.elim related
  | some left =>
    cases second with
    | none => exact False.elim related
    | some right =>
      rcases left with ⟨born, value, before⟩
      rcases right with ⟨otherBorn, reply, after⟩
      rcases related with ⟨sameBorn, sameValue, states⟩
      change some (born, value, (ghostEAFrame before.1, before.2)) =
        some (otherBorn, reply, (ghostEAFrame after.1, after.2))
      rw [sameBorn, sameValue, states.2, states.1.2]

section Client
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformPublicAdapterArchivalCapture (Reveal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
variable {ι KemSK P E R Error Value Out : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalCrypto : CryptoOperations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT ProbComp)]
variable [originalLocal : LocalOperations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (_root_.BeaconcryptCore.Refinement.AdapterPublicWrapperRustT.RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (first : RegistrationNativeExperiment.Public →
  OracleComp (RegistrationNativePlatformPublicAdapterInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
variable (second : RegistrationNativeExperiment.Public → RustM Value → Reveal →
  OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)
variable (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64)


omit material platform ed primitives [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations]
  [PublicWrapperPlatform.ContainerOperations] [PublicWrapperPlatform.CryptoOperations]
  [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations] originalGenerators originalCrypto in
private theorem startup_source_seed (seeds : Slot n → PqxdhRecordLiftSeed.Seed) :
    simulateQ (realize seeds)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) setup source ensureInit identityIndex serverKeyId) =
      RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) setup source ensureInit identityIndex serverKeyId := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW
  rw [simulateQ_bind, world_coins_seed]
  apply bind_congr
  rintro ⟨constructed, constructionState⟩
  cases constructed with
  | none => rfl
  | some created =>
    rw [simulateQ_bind, world_coins_seed]
    apply bind_congr
    intro generated
    cases generated with
    | none => rfl
    | some credential =>
      rw [simulateQ_bind, simulateQ_spec_query]
      change ((WorldSpec n).query (.inl created) : OracleComp (WorldSpec n) Unit) >>= _ = _
      apply bind_congr
      intro initializeReply
      rw [simulateQ_bind, world_coins_seed]
      apply bind_congr
      intro initialized
      cases initialized.1 <;> first | rfl | rename_i result; cases result <;> rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original decorated hidden fixed-table source becomes the exact known source after realizing assigned kernels. The cold startup supplies the seed graph; no origin, phase, arrival-order or caller execution premise is introduced. -/
theorem ghost_point_client_source_seed
    (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (target : Fin budget.accept × Fin budget.capacity) :
    simulateQ (realize seeds)
      (fixedPointRun outputs (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc) =
      fixedPointRun outputs (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc := by
  unfold ghostPointWorkWith
  rw [run_point_prefix, run_point_prefix, simulateQ_bind, startup_source_seed]
  apply bind_congr
  intro started
  cases started with
  | none => rfl
  | some initial =>
    rw [run_point_prefix, run_point_prefix, simulateQ_bind, world_coins_seed]
    apply bind_congr
    intro prepared
    exact point_gated_source_seed outputs seeds table setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
      target.1.val target.2.val prepared setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []) setup.hmac
      (ghostContinuation (second initial.public)) PqxdhRegistrationJointKemSecondEntry.emptyAlloc
      (assigned_initial seeds previous initial)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The exact fixed-source equality may be interpreted by any original World handler, retaining the complete local result, allocator and reached World. -/
theorem ghost_fixed_client_seed_source {World : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (outputs : RegistrationNativeG3FirstTouch.Table n) (seeds : Slot n → PqxdhRecordLiftSeed.Seed)
    (table : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (outputs slot)).2 = seeds slot)
    (target : Fin budget.accept × Fin budget.capacity) (physical : World) :
    fixedWorldRun (world ∘ₛ realize seeds) outputs
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical =
    fixedWorldRun world outputs
      (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId false target)
      PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical := by
  have actual := congrArg (fun computation => (simulateQ world computation).run physical)
    (ghost_point_client_source_seed configuration bounds first second budget previous ensureInit identityIndex serverKeyId outputs seeds table target)
  simpa only [fixedWorldRun, fixedPointRun, ← QueryImpl.simulateQ_compose] using actual

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The fixed material law also retains the original source rendering frame and actual log. This is an internal projection law, with no arbitrary observer or final presence premise. -/
theorem ghost_fixed_client_frame_law {World : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (target : Fin budget.accept × Fin budget.capacity) (physical : World) :
    LazyOracleDiscard.LawEq
      ((fun result => decoratedFrame result.1.1) <$> fixedWorldRun world firstTable
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical)
      ((fun result => decoratedFrame result.1.1) <$> fixedWorldRun world secondTable
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical) := by
  have actual := ghost_fixed_client_relation configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    world firstTable secondTable materials target physical
  have mapped := evalDistEq_map_of_relTriple (relTriple_post_mono actual (fun {_ _} related => ghost_outcome_frame _ _ related))
  intro B inst next
  exact (mapped.bind_left next).evalDist_eq

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixedPointRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixedPointRun

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixedPointRun includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_gated_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_gated_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_gated_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.native_program_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedFrame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedFrame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decorated_frame_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decorated_frame_public

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decorated_frame_public includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedPublic]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_outcome_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_outcome_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_outcome_frame excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_client_source_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_client_source_seed

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_client_source_seed includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.assigned_initial]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_seed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_seed_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_seed_source includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_point_client_source_seed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_frame_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_frame_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_frame_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_relation]
