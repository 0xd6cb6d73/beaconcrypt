-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealStepsWord
/-! Ordinary public callbacks keep the same mode-P reply and commit the same-view native ledger on the actual reached client. Raw receive bytes are retained only in the two privately stored transcripts and are erased by their original public views. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps

/-- Pointwise agreement on actual supported results identifies two deterministic observations. -/
theorem map_support_congr {A B : Type} (work : ProbComp A) (f g : A → B)
    (agree : ∀ a ∈ support work, f a = g a) : f <$> work = g <$> work := by
  simp only [map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support work fun a present => by
    rw [Function.comp_apply, Function.comp_apply, agree a present]

/-- A common joint projected law supplies one proof-local fiber representative for support-respecting equivalent continuations. -/
theorem joint_fiber_factor {A B V Z : Type} (x : ProbComp A) (y : ProbComp B)
    (L : A → V) (R : B → V) (f : A → Z) (g : B → Z) (fallback : Z)
    (related : Z → Z → Prop) (equivalent : Equivalence related)
    (common : L <$> x =ᵈ R <$> y)
    (agree : ∀ a ∈ support x, ∀ b ∈ support y, L a = R b → related (f a) (g b)) :
    ∃ factor : V → Z, (∀ a ∈ support x, related (f a) (factor (L a))) ∧
      (∀ b ∈ support y, related (g b) (factor (R b))) := by
  classical
  have images := OracleComp.support_eq_of_evalDistEq common
  let factor (view : V) := if fiber : ∃ b, b ∈ support y ∧ R b = view then g fiber.choose else fallback
  refine ⟨factor, ?_, ?_⟩
  · intro a present
    have seen : L a ∈ support (L <$> x) := by
      rw [support_map]
      exact ⟨a, present, rfl⟩
    rw [images] at seen
    obtain ⟨b, found, viewed⟩ := (show ∃ b, b ∈ support y ∧ R b = L a by
      simpa only [support_map, Set.mem_image] using seen)
    have fiber : ∃ b, b ∈ support y ∧ R b = L a := ⟨b, found, viewed⟩
    dsimp only [factor]
    rw [dite_eq_left fiber]
    exact agree a present fiber.choose fiber.choose_spec.1 fiber.choose_spec.2.symm
  · intro b present
    have seen : R b ∈ support (R <$> y) := by
      rw [support_map]
      exact ⟨b, present, rfl⟩
    rw [← images] at seen
    obtain ⟨a, found, viewed⟩ := (show ∃ a, a ∈ support x ∧ L a = R b by
      simpa only [support_map, Set.mem_image] using seen)
    have fiber : ∃ b', b' ∈ support y ∧ R b' = R b := ⟨b, present, rfl⟩
    dsimp only [factor]
    rw [dite_eq_left fiber]
    exact equivalent.trans (equivalent.symm (agree a found b present viewed))
      (agree a found fiber.choose fiber.choose_spec.1 (viewed.trans fiber.choose_spec.2.symm))

/-- Joint projected distributional equality transfers to any two observations that agree on matching actual fibers. -/
theorem fiber_map_congr {A B V Z : Type} (x : ProbComp A) (y : ProbComp B)
    (L : A → V) (R : B → V) (f : A → Z) (g : B → Z) (fallback : Z)
    (common : L <$> x =ᵈ R <$> y)
    (agree : ∀ a ∈ support x, ∀ b ∈ support y, L a = R b → f a = g b) : f <$> x =ᵈ g <$> y := by
  obtain ⟨factor, left, right⟩ := joint_fiber_factor x y L R f g fallback Eq
    ⟨Eq.refl, Eq.symm, Eq.trans⟩ common agree
  rw [map_support_congr x f (factor ∘ L) left, map_support_congr y g (factor ∘ R) right]
  have mapped := common.map factor
  simpa only [Functor.map_map, Function.comp_def] using mapped

/-- Actual supported prefixes may continue through different raw states whenever their full joint projections give the same continuation law. -/
theorem fiber_bind_congr {A B V Z : Type} (x : ProbComp A) (y : ProbComp B)
    (L : A → V) (R : B → V) (f : A → ProbComp Z) (g : B → ProbComp Z) (fallback : ProbComp Z)
    (common : L <$> x =ᵈ R <$> y)
    (agree : ∀ a ∈ support x, ∀ b ∈ support y, L a = R b → f a =ᵈ g b) : x >>= f =ᵈ y >>= g := by
  have equivalent : Equivalence (fun left right : ProbComp Z => left =ᵈ right) :=
    ⟨fun _ => EvalDistEq.rfl, fun {_ _} held => held.symm, fun {_ _ _} first second => first.trans second⟩
  obtain ⟨factor, left, right⟩ := joint_fiber_factor x y L R f g fallback _ equivalent common agree
  have first := OracleComp.EvalDistEq.bind_congr_of_support x left
  have last := OracleComp.EvalDistEq.bind_congr_of_support y right
  have middle : (x >>= fun a => factor (L a)) =ᵈ (y >>= fun b => factor (R b)) := by
    simpa only [bind_map_left] using common.bind (fun view => (EvalDistEq.rfl (mx := factor view)))
  exact first.trans (middle.trans last.symm)


/-- A masked joint law transfers through observations that are absent on masked results and agree on every retained actual fiber. -/
theorem masked_fiber_map_congr {A B V Z : Type} (x : ProbComp A) (y : ProbComp B)
    (L : A → Option V) (R : B → Option V) (f : A → Option Z) (g : B → Option Z)
    (common : L <$> x =ᵈ R <$> y)
    (leftNone : ∀ a ∈ support x, L a = none → f a = none)
    (rightNone : ∀ b ∈ support y, R b = none → g b = none)
    (agree : ∀ a ∈ support x, ∀ b ∈ support y, ∀ view, L a = some view → R b = some view → f a = g b) :
    f <$> x =ᵈ g <$> y := by
  apply fiber_map_congr x y L R f g none common
  intro a present b found same
  cases tagged : L a with
  | none => exact (leftNone a present tagged).trans (rightNone b found (same.symm.trans tagged)).symm
  | some view => exact agree a present b found view tagged (same.symm.trans tagged)

/-- A masked joint prefix law also transports actual continuations; masked fibers abort and retained fibers keep their complete continuation law. -/
theorem masked_fiber_bind_congr {A B V Z : Type} (x : ProbComp A) (y : ProbComp B)
    (L : A → Option V) (R : B → Option V) (f : A → ProbComp (Option Z)) (g : B → ProbComp (Option Z))
    (common : L <$> x =ᵈ R <$> y)
    (leftNone : ∀ a ∈ support x, L a = none → f a =ᵈ (pure none : ProbComp (Option Z)))
    (rightNone : ∀ b ∈ support y, R b = none → g b =ᵈ (pure none : ProbComp (Option Z)))
    (agree : ∀ a ∈ support x, ∀ b ∈ support y, ∀ view, L a = some view → R b = some view → f a =ᵈ g b) :
    x >>= f =ᵈ y >>= g := by
  apply fiber_bind_congr x y L R f g (pure none) common
  intro a present b found same
  cases tagged : L a with
  | none => exact (leftNone a present tagged).trans (rightNone b found (same.symm.trans tagged)).symm
  | some view => exact agree a present b found view tagged (same.symm.trans tagged)


open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG afterLowG VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- The public and native reply carriers agree at each original ordinary query constructor. -/
def publicNativeReply : (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) →
    RegistrationNativePlatformPublicAdapterInterface.Spec.Range query →
      RegistrationNativeInterface.FullSpec.Range (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query))
  | .inl _, reply => reply
  | .inr _, reply => reply

/-- Equality of the actual public ordinary reply is exactly the existing native reply relation, including raw success bits. -/
theorem public_full_rel (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (left right : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (same : publicProject query left = publicProject query right) :
    RegistrationNativeLedgerHiding.FullRel (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query)) (publicNativeReply query left) (publicNativeReply query right) := by
  cases query with
  | inl coin => exact same
  | inr command => cases command <;> exact same

/-- Both actual stored entry views depend only on the ordinary public reply, even for raw receives. -/
theorem public_entry_views (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (left right : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (same : publicProject query left = publicProject query right) :
    RegistrationNativeLedgerHiding.view ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query left⟩ =
      RegistrationNativeLedgerHiding.view ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query right⟩ ∧
    PqxdhDeploymentInterface.Entry.view .P (RegistrationNativeInterface.Entry.erase ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query left⟩) =
      PqxdhDeploymentInterface.Entry.view .P (RegistrationNativeInterface.Entry.erase ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query right⟩) := by
  have replies := public_full_rel query left right same
  have prior : RegistrationNativeLedgerHiding.StateRel RegistrationNativeLedger.empty RegistrationNativeLedger.empty :=
    ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  have recorded := RegistrationNativeLedgerHiding.record_related RegistrationNativeLedger.empty RegistrationNativeLedger.empty prior
    (.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query)) (publicNativeReply query left) (publicNativeReply query right) replies
  refine ⟨RegistrationNativeLedgerHiding.view_equal _ (publicNativeReply query left) (publicNativeReply query right) replies, ?_⟩
  have legacy := recorded.1.1
  simpa only [PqxdhDeploymentTranscript.SameView, RegistrationNativeLedger.record, RegistrationNativeLedger.empty,
    PqxdhDeploymentSecrecy.Ledger.empty, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true] using legacy

/-- Committing actual native entries preserves the bit-erasing client projection without requiring stored bits to agree. -/
theorem client_record_public_view (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (leftReply rightReply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (replies : publicProject query leftReply = publicProject query rightReply)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    clientView {left with ledger := (RegistrationNativeLedger.record left.ledger
      ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query leftReply⟩)} =
    clientView {right with ledger := (RegistrationNativeLedger.record right.ledger
      ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query rightReply⟩)} := by
  obtain ⟨flag, tests, native, legacy, fresh, roots, snapshots, history⟩ := client_fields left right same
  change left.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) =
    right.ledger.ledger.transcript.map (PqxdhDeploymentInterface.Entry.view .P) at legacy
  obtain ⟨nativeEntry, legacyEntry⟩ := public_entry_views query leftReply rightReply replies
  simp only [clientView, RegistrationNativeLedger.record, List.map_append, List.map_cons, List.map_nil,
    flag, tests, native, legacy, fresh, roots, snapshots, history, nativeEntry, legacyEntry]

/-- The actual ordinary callback commits its returned native entry over the same reached private-client update. -/
noncomputable def coreClientNext
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (reply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (before : StateG CellService.Handle source KemSK) : StateG CellService.Handle source KemSK :=
  let reached := afterLowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last none (.inl query) reply observations view before
  {reached with ledger := (RegistrationNativeLedger.record before.ledger
    ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query reply⟩)}

/-- Public replies, actual observations and kept entering fields determine the complete projected private-client commit. -/
theorem core_client_view (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (leftReply rightReply : RegistrationNativePlatformPublicAdapterInterface.Spec.Range query)
    (replies : publicProject query leftReply = publicProject query rightReply)
    (observations : List (Option CellService.Handle))
    (view : RegistrationNativePlatformPublicAdapterLiveFsHandleClient.View CellService.Handle)
    (left right : StateG CellService.Handle source KemSK) (same : clientView left = clientView right) :
    clientView (coreClientNext query leftReply observations view left) =
      clientView (coreClientNext query rightReply observations view right) := by
  exact client_record_public_view query leftReply rightReply replies _ _
    (after_low_public_view RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last none query
      leftReply rightReply replies observations view left right same)


/-- The actual public ordinary ledger source is one original low query followed by its exact returned native entry commit. -/
theorem public_core_source {Reader Response : Type}
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain) (before : RegistrationNativeLedger.State) :
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.originalHandlerWith draw crypto codec serverKid bounds .P (.inl query)).run before =
      (fun reply => (publicProject query reply, RegistrationNativeLedger.record before
        ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query reply⟩)) <$>
        RegistrationNativePlatformPublicAdapterLowSpec.publicQuery query := by
  have mapped := congrArg (fun work => (fun reply => (publicProject query reply, RegistrationNativeLedger.record before
      ⟨.inl (RegistrationNativePlatformPublicAdapterInterface.nativeCore query), publicNativeReply query reply⟩)) <$> work)
    (RegistrationNativePlatformPublicAdapterLedgerCompile.original query)
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run]
  cases query <;>
    simp only [RegistrationNativePlatformPublicAdapterInterface.adapter,
      RegistrationNativePlatformPublicAdapterInterface.nativeCore, publicProject, publicNativeReply,
      RegistrationNativeInterface.project] at mapped ⊢ <;>
    convert mapped using 1 <;> rfl


/-- The actual public ordinary callback executes the original view and low query and commits that same reached native result. -/
theorem core_client_run {T : Type}
    (implementation : QueryImpl (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK) (StateT T ProbComp))
    (draw : OracleComp PqxdhDeploymentInterface.Spec Bool) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (before : StateG CellService.Handle source KemSK × T) :
    (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
      (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith draw
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last crypto serverKid bounds)
      implementation (.inl query)).run before = (do
      let seen ← (implementation .view).run before.2
      let actual ← (implementation (.low seen.1.parsed (.inl query))).run seen.2
      pure (publicProject query actual.1.1, (coreClientNext query actual.1.1 actual.1.2 seen.1 before.1, actual.2))) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run, public_core_source]
  simp only [simulateQ_map, StateT.run_map, RegistrationNativePlatformPublicAdapterLowSpec.publicQuery, simulateQ_spec_query,
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.scopeG]
  rw [RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]
  simp only [map_bind, map_pure]
  rfl

section Record
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (StateG VQuery VSpec)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatReady (FlatState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (AdversarySpec wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
variable {n : Nat} {P E J : Type} {base : OracleSpec J}
variable [primitive : AdapterSealPrimitive.Operations] {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World) (stop : Direction → Nat)
variable (direction : Direction) (position : Nat) (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

/-- The actual counted Word handler, without altering any native, Known, receive or counter coordinate. -/
noncomputable abbrev countedWord := wordWith cfg rootIndex target world stop direction position
  (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto)

/-- An original ordinary callback is one view and one low call followed by its actual native-ledger/private-client commit; it does not mark first-test escape. -/
theorem record_core_run (bit : Bool) (query : RegistrationNativePlatformPublicAdapterInterface.Spec.Domain)
    (before : FlatState n source P KemSK) :
    (recordFamily cfg rootIndex target world stop direction position serverKid bounds bit (.inl (.inl query))).run before = (do
      let seen ← (countedWord cfg rootIndex target world stop direction position .view).run before.1.2
      let actual ← (countedWord cfg rootIndex target world stop direction position (.low seen.1.parsed (.inl query))).run seen.2
      pure (publicProject query actual.1.1,
        ((coreClientNext query actual.1.1 actual.1.2 seen.1 before.1.1, actual.2), before.2))) := by
  have body := core_client_run (countedWord cfg rootIndex target world stop direction position)
    (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit) cfg.setup.source.crypto serverKid bounds query before.1
  change (fun actual => (actual.1, (actual.2, before.2 ||
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape (.inl (.inl query)) before.1 actual.2))) <$>
      (RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack
        (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.ledgerLowGWith
          (RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger.drawConst bit)
          RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto serverKid bounds)
        (countedWord cfg rootIndex target world stop direction position) (.inl query)).run before.1 = _
  rw [body]
  simp only [map_bind, map_pure, RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.escape,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis.escapeStep,
    RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.trigger, Bool.and_false, Bool.false_and, Bool.or_false]

end Record

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.map_support_congr' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.map_support_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.map_support_congr includes [
  OracleComp.bind_congr_of_forall_mem_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.joint_fiber_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.joint_fiber_factor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.joint_fiber_factor includes [
  OracleComp.support_eq_of_evalDistEq]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.joint_fiber_factor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.map_support_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.joint_fiber_factor,
  OracleComp.EvalDistEq.bind_congr_of_support]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_map_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_map_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_map_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_map_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_bind_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_bind_congr

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.masked_fiber_bind_congr includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.fiber_bind_congr]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicNativeReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.publicNativeReply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_full_rel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_full_rel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_entry_views' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_entry_views

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_entry_views includes [
  BeaconcryptCore.Computational.RegistrationNativeLedgerHiding.record_related,
  BeaconcryptCore.Computational.RegistrationNativeLedgerHiding.view_equal]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_record_public_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_record_public_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_record_public_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_fields,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_entry_views]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreClientNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreClientNext

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.coreClientNext includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG,
  BeaconcryptCore.Computational.RegistrationNativeLedger.record]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_view

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_view includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.client_record_public_view,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.after_low_public_view]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_core_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_core_source

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_core_source includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.core_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLedgerCompile.original]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.ledger_low_run,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.public_core_source,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealTestSlotSnapshot.low_run]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.countedWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.countedWord

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.countedWord includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore.wordWith,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun.countedCtx]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_core_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_core_run

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.record_core_run includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealSteps.core_client_run]
