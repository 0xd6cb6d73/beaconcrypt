-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditGhostFixedNative

open CoreModels Aeneas OracleComp OracleSpec
open OracleComp.ProgramLogic.Relational
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

/-! Compose the original complete client under material-equal fixed tables. The actual first-phase ledger, adaptive reveal/post continuation, startup and all failed outcomes remain in the same execution. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (EA)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativeEntropyRun (Outcome)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P World : Type}

/-- Fixed full-output interpretation beside the complete original World, retaining the actual whole return, allocator and World. -/
noncomputable def fixedWorldRun {A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryWorldPointSpec n) A) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before : World) :
    ProbComp ((A × RegistrationNativeG3FirstTouch.Alloc n) × World) :=
  (simulateQ world ((simulateQ (entryWorldFixed outputs) work).run alloc)).run before

private theorem whole_run_bind {A B : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryWorldPointSpec n) A) (next : A → OracleComp (EntryWorldPointSpec n) B)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before : World) :
    fixedWorldRun world outputs (work >>= next) alloc before =
      (fixedWorldRun world outputs work alloc before >>= fun result =>
        fixedWorldRun world outputs (next result.1.1) result.1.2 result.2) := by
  simp only [fixedWorldRun, simulateQ_bind, StateT.run_bind]

private theorem whole_run_map {A B : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (EntryWorldPointSpec n) A) (f : A → B)
    (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before : World) :
    fixedWorldRun world outputs (f <$> work) alloc before =
      (fun result => ((f result.1.1, result.1.2), result.2)) <$> fixedWorldRun world outputs work alloc before := by
  simp only [fixedWorldRun, simulateQ_map, StateT.run_map]

private theorem whole_run_pure {A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (value : A) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before : World) :
    fixedWorldRun world outputs (pure value) alloc before = pure ((value, alloc), before) := by
  simp only [fixedWorldRun, simulateQ_pure, StateT.run_pure]

private theorem whole_run_forward {A : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (work : OracleComp (WorldSpec n) A) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (before : World) :
    fixedWorldRun world outputs (simulateQ entryWorldOriginal work) alloc before =
      (fun result => ((result.1, alloc), result.2)) <$> (simulateQ world work).run before := by
  have actual := congrArg (fun distribution => (simulateQ world distribution).run before)
    (entry_world_original_fixed outputs work alloc)
  simpa only [fixedWorldRun, simulateQ_map, StateT.run_map, Prod.map_def, id_eq] using actual

private theorem whole_run_source {I S A : Type} {spec : OracleSpec I}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp)) (outputs : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl spec (StateT S (OracleComp (EntryWorldPointSpec n)))) (work : OracleComp spec A)
    (before : S) (alloc : RegistrationNativeG3FirstTouch.Alloc n) (physical : World) :
    fixedWorldRun world outputs ((simulateQ impl work).run before) alloc physical =
      (fun result : A × ((S × RegistrationNativeG3FirstTouch.Alloc n) × World) =>
        (((result.1, result.2.1.1), result.2.1.2), result.2.2)) <$>
        (simulateQ (entryWorldFixedProbHandler world outputs impl) work).run ((before, alloc), physical) := by
  have actual := congrArg (fun distribution =>
      (fun result : (A × (S × RegistrationNativeG3FirstTouch.Alloc n)) × World =>
        (((result.1.1, result.1.2.1), result.1.2.2), result.2)) <$> distribution)
    (OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT
      world (entryWorldFixedHandler outputs impl) work (before, alloc) physical)
  rw [entry_world_fixed_nested] at actual
  have handler : entryWorldFixedProbHandler world outputs impl =
      (world.mapStateTBase (entryWorldFixedHandler outputs impl)).flattenStateT := by
    funext query current
    rfl
  simpa only [fixedWorldRun, simulateQ_map, StateT.run_map, Functor.map_map, Prod.map_def, id_eq,
    Function.comp_def, handler, id_map'] using actual

/-- The internal whole-outcome relation shares the full public first/post value and ledger, the actual log and source frame, allocator and reached World. -/
def GhostOutcomeRelated {Value : Type}
    (first second : (Outcome (EA n mlSource KemSK P × Log n) Value × RegistrationNativeG3FirstTouch.Alloc n) × World) : Prop :=
  match first.1.1, second.1.1 with
  | none, none => first.1.2 = second.1.2 ∧ first.2 = second.2
  | some (born, value, state), some (other, reply, after) =>
      born = other ∧ value = reply ∧ GhostEAFixedRelated ((state, first.1.2), first.2) ((after, second.1.2), second.2)
  | _, _ => False

private theorem continuation_frame {Value Out : Type}
    (second : RustM Value → RegistrationNativePlatformPublicAdapterArchivalCapture.Reveal →
      OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (value : Value) (firstState secondState : EA n mlSource KemSK P × Log n)
    (frames : ghostEAFrame firstState.1 = ghostEAFrame secondState.1) :
    ghostContinuation second value firstState = ghostContinuation second value secondState := by
  have reveal : RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA firstState.1 =
      RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA secondState.1 := by
    calc
      _ = RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA (ghostEAFrame firstState.1) := rfl
      _ = RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA (ghostEAFrame secondState.1) :=
        congrArg RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA frames
      _ = _ := rfl
  change second (.ok value) (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA firstState.1) =
    second (.ok value) (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.revealA secondState.1)
  exact congrArg (second (.ok value)) reveal


private theorem related_world (first second : GhostEAFixedState n mlSource KemSK P World)
    (related : GhostEAFixedRelated first second) (reached : World) :
    GhostEAFixedRelated (first.1, reached) (second.1, reached) := by
  rcases related with ⟨⟨⟨memo, allocated, firstInv, secondInv, firstLive, secondLive, _⟩, logs⟩, frame⟩
  exact ⟨⟨⟨memo, allocated, firstInv, secondInv, firstLive, secondLive, rfl⟩, logs⟩, frame⟩

private theorem first_phase_relation {Value : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (impl : QueryImpl RegistrationNativeInterface.Spec
      (StateT (EA n mlSource KemSK P × Log n) (OracleComp (EntryWorldPointSpec n))))
    (work : OracleComp RegistrationNativeInterface.Spec (Value × RegistrationNativeLedger.State))
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (first second : GhostEAFixedState n mlSource KemSK P World)
    (held : RelTriple
      ((simulateQ (entryWorldFixedProbHandler world firstTable impl) work).run first)
      ((simulateQ (entryWorldFixedProbHandler world secondTable impl) work).run second)
      (fun left right => left.1 = right.1 ∧ GhostEAFixedRelated left.2 right.2)) :
    RelTriple
      (fixedWorldRun world firstTable
        ((fun result => some (PqxdhRegistrationJointServerBirth.encode created, result)) <$>
          (simulateQ impl work).run first.1.1) first.1.2 first.2)
      (fixedWorldRun world secondTable
        ((fun result => some (PqxdhRegistrationJointServerBirth.encode created, result)) <$>
          (simulateQ impl work).run second.1.1) second.1.2 second.2)
      GhostOutcomeRelated := by
  rw [whole_run_map, whole_run_map, whole_run_source, whole_run_source]
  simp only [Functor.map_map]
  apply relTriple_map
  apply relTriple_post_mono held
  intro left right pair
  exact ⟨rfl, pair.1, pair.2⟩

private theorem post_phase_relation {Value Out : Type}
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (blind : ∀ value first second, ghostEAFrame first.1 = ghostEAFrame second.1 → continuation value first = continuation value second)
    (first second : (Outcome (EA n mlSource KemSK P × Log n) Value × RegistrationNativeG3FirstTouch.Alloc n) × World)
    (related : GhostOutcomeRelated first second) :
    RelTriple
      (fixedWorldRun world firstTable
        (simulateQ entryWorldOriginal (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation first.1.1))
        first.1.2 first.2)
      (fixedWorldRun world secondTable
        (simulateQ entryWorldOriginal (RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep hmac continuation second.1.1))
        second.1.2 second.2)
      GhostOutcomeRelated := by
  rcases first with ⟨⟨first, firstAlloc⟩, physical⟩
  rcases second with ⟨⟨second, secondAlloc⟩, other⟩
  cases first with
  | none =>
    cases second with
    | none =>
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, simulateQ_pure, whole_run_pure]
      exact relTriple_pure_pure related
    | some right => exact False.elim related
  | some left =>
    cases second with
    | none => exact False.elim related
    | some right =>
      rcases left with ⟨born, ⟨value, ledger⟩, before⟩
      rcases right with ⟨otherBorn, ⟨reply, otherLedger⟩, after⟩
      rcases related with ⟨sameBorn, samePublic, states⟩
      change born = otherBorn at sameBorn
      change (value, ledger) = (reply, otherLedger) at samePublic
      cases sameBorn
      cases samePublic
      have shared : physical = other := states.1.1.2.2.2.2.2.2
      subst other
      have samePost := blind value before after states.2
      rw [whole_run_forward, whole_run_forward]
      simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureGatedProgram.postStep, samePost,
        simulateQ_map, StateT.run_map, Functor.map_map]
      apply PqxdhServerAuthEntryFactor.relTriple_map_same
      intro result _
      exact ⟨rfl, rfl, related_world _ _ states result.2⟩

section Gated
variable {E I Failure : Type} {base : OracleSpec I} [primitive : AdapterSealPrimitive.Operations]
variable (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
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
local notation "actualEnv" => ghostEnvWith (n := n) (mlSource := mlSource) (P := P)
  setup checks representation writer credential view failure allocation reserveRegistration reservePeer erased helper
  (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.slotOf true) selectedAccept selected prepared
local notation "pointEnv" => ghostPointStep setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper true selectedAccept selected prepared
local notation "pointN" => ghostPointNative setup checks representation writer credential view failure allocation
  reserveRegistration reservePeer erased helper reserveFrame true selectedAccept selected prepared

include materials
/-- The complete original gated ledger/post program retains its actual outcome/log, allocator and World under the internal fixed-table material relation. Continuation frame blindness is a local component condition, supplied by the actual reveal/post continuation below. -/
theorem ghost_fixed_gated_relation {Reader Response Value Out : Type}
    (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKeyId : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (work : OracleComp (RegistrationNativeInterface.ModeSpec PqxdhDeploymentInterface.Mode.P) Value)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (continuation : Value → EA n mlSource KemSK P × Log n → OracleComp RegistrationNativePlatformPublicAdapterArchivalPost.Spec Out)
    (blind : ∀ value first second, ghostEAFrame first.1 = ghostEAFrame second.1 → continuation value first = continuation value second)
    (first second : GhostEAFixedState n mlSource KemSK P World) (related : GhostEAFixedRelated first second) :
    RelTriple
      (fixedWorldRun world firstTable
        (ghostPointGatedProgram setup checks representation writer credential view failure allocation reserveRegistration reservePeer
          erased helper reserveFrame true selectedAccept selected prepared crypto codec serverKeyId bounds work created first.1.1 hmac continuation)
        first.1.2 first.2)
      (fixedWorldRun world secondTable
        (ghostPointGatedProgram setup checks representation writer credential view failure allocation reserveRegistration reservePeer
          erased helper reserveFrame true selectedAccept selected prepared crypto codec serverKeyId bounds work created second.1.1 hmac continuation)
        second.1.2 second.2)
      GhostOutcomeRelated := by
  unfold ghostPointGatedProgram
  rw [whole_run_bind, whole_run_bind]
  apply relTriple_bind (first_phase_relation world firstTable secondTable pointN
    (RegistrationNativeLedger.wrap crypto codec serverKeyId bounds
      (RegistrationNativeInterface.asModeO PqxdhDeploymentInterface.Mode.P work)) created first second
    (ghost_fixed_native_program world firstTable secondTable materials setup checks representation writer credential view failure
      allocation reserveRegistration reservePeer erased helper reserveFrame selectedAccept selected prepared _ first second related))
  intro left right pair
  exact post_phase_relation world firstTable secondTable hmac continuation blind left right pair

end Gated
/-- The internal whole-outcome relation preserves exactly the public result, actual log and final inFlight projection. -/
theorem ghost_outcome_public {Value : Type}
    (first second : (Outcome (EA n mlSource KemSK P × Log n) Value × RegistrationNativeG3FirstTouch.Alloc n) × World)
    (related : GhostOutcomeRelated first second) : decoratedPublic first.1.1 = decoratedPublic second.1.1 := by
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
      rcases related with ⟨_, same, states⟩
      have logs : before.2 = after.2 := states.1.2
      have flight : before.1.entry.inFlight = after.1.entry.inFlight :=
        congrArg (fun state => state.entry.inFlight) states.2
      change some (value, before.2, before.1.entry.inFlight) = some (reply, after.2, after.1.entry.inFlight)
      rw [same, logs, flight]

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


omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete original decorated hidden client couples at material-equal fixed full-output tables. Actual startup, Prepared, ledger, adaptive reveal/post, failed startup and concrete overflow are all retained; source invariants and continuation blindness are internally supplied. -/
theorem ghost_fixed_client_relation
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (target : Fin budget.accept × Fin budget.capacity) (physical : World) :
    RelTriple
      (fixedWorldRun world firstTable
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical)
      (fixedWorldRun world secondTable
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical)
      GhostOutcomeRelated := by
  unfold ghostPointWorkWith
  rw [whole_run_bind, whole_run_bind, whole_run_forward, whole_run_forward]
  simp only [bind_map_left]
  apply relTriple_bind (relTriple_refl _)
  intro left right same
  change left = right at same
  subst right
  rcases left with ⟨started, afterStartup⟩
  cases started with
  | none =>
    rw [whole_run_pure, whole_run_pure]
    exact relTriple_pure_pure ⟨rfl, rfl⟩
  | some initial =>
    rw [whole_run_bind, whole_run_bind, whole_run_forward, whole_run_forward]
    simp only [bind_map_left]
    apply relTriple_bind (relTriple_refl _)
    intro left right same
    change left = right at same
    subst right
    rcases left with ⟨prepared, afterPrepared⟩
    exact ghost_fixed_gated_relation world firstTable secondTable materials setup checks configuration.agreement.representation
      (RegistrationNativePlatformConcreteSource.writer configuration.reservePackets) initial.credential configuration.keyView
      configuration.sealFailure (RegistrationNativePlatformExtractedSdkBuildNormal.allocation configuration.allocateJoin)
      configuration.reserveRegistration configuration.reservePeer configuration.erased
      (RegistrationNativePlatformConcreteSource.helper configuration.reserveFrame) configuration.reserveFrame
      target.1.val target.2.val prepared setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      initial.public.serverKeyId bounds
      (RegistrationNativePlatformPublicAdapterInterface.compile PqxdhDeploymentInterface.Mode.P (first initial.public))
      initial.created setup.hmac (ghostContinuation (second initial.public))
      (fun value before after frames => continuation_frame (second initial.public) value before after frames)
      (((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []),
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc), afterPrepared)
      (((RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial, []),
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc), afterPrepared)
      (ghost_fixed_initial_related previous initial afterPrepared)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The complete decorated hidden public-result/log/inFlight law is insensitive to the unused seed halves of a fixed output table with the same material. Concrete overflow remains coupled literally. -/
theorem ghost_fixed_client_public_law
    (world : QueryImpl (WorldSpec n) (StateT World ProbComp))
    (firstTable secondTable : RegistrationNativeG3FirstTouch.Table n)
    (materials : ∀ slot, (PqxdhDeploymentHiddenLayout.splitOutput (firstTable slot)).1 =
      (PqxdhDeploymentHiddenLayout.splitOutput (secondTable slot)).1)
    (target : Fin budget.accept × Fin budget.capacity) (physical : World) :
    LazyOracleDiscard.LawEq
      ((fun result => decoratedPublic result.1.1) <$> fixedWorldRun world firstTable
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical)
      ((fun result => decoratedPublic result.1.1) <$> fixedWorldRun world secondTable
        (ghostPointWorkWith (n := n) configuration bounds first second budget previous ensureInit identityIndex serverKeyId true target)
        PqxdhRegistrationJointKemSecondEntry.emptyAlloc physical) := by
  have actual := ghost_fixed_client_relation configuration bounds first second budget previous ensureInit identityIndex serverKeyId
    world firstTable secondTable materials target physical
  have mapped := evalDistEq_map_of_relTriple (relTriple_post_mono actual (fun {_ _} related => ghost_outcome_public _ _ related))
  intro B inst next
  exact (mapped.bind_left next).evalDist_eq

end Client
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixedWorldRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixedWorldRun

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.fixedWorldRun includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryWorldFixed]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostOutcomeRelated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostOutcomeRelated

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.GhostOutcomeRelated excludes [BeaconcryptCore.Computational.PqxdhRecordLiftWorld.effects]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_gated_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_gated_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_gated_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_native_program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_outcome_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_outcome_public

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_outcome_public includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.decoratedPublic]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_relation

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_relation includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_initial_related]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_public_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_public_law

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_public_law includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.ghost_fixed_client_relation]
