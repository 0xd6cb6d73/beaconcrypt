-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw

/-! The actual counted record client supplies every local after/quiet/fire law internally. Its whole-query escape stamp is the same deterministic map in the lazy and fixed-bit families, so the fair bit can be hoisted across arbitrary adaptive programs while retaining the entire reached counted state and escape flag. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore
  (CoreState AdversarySpec wordWith innerFlat recordFlat first trigger escape)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escapeHandler escape_result)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatLedger (drawConst)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase (publicAdmitted)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open CtxRomAuth
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
local notation "S" => CoreState n source P KemSK (RandomState × Counts)

/-- The actual public callback admission bit is exactly the recorded whole-adversary-query trigger. -/
theorem trigger_agrees (query : (AdversarySpec source KemSK).Domain) (before : S) :
    (match query with | .inl publicQuery => publicAdmitted publicQuery | .inr _ => false) = trigger query before := by
  cases query with
  | inr request => rfl
  | inl publicQuery =>
      cases publicQuery with
      | inl core => rfl
      | inr secrecy => cases secrecy <;> rfl

variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (world : CellService.World) (stop : Direction → Nat) (direction : Direction) (ordinal : Nat)

/-- Every supported actual counted callback preserves precisely the original tested-phase equation. -/
theorem inner_phase (draw : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S)
    (result : (AdversarySpec source KemSK).Range query × S)
    (reached : result ∈ support
      ((innerFlat cfg rootIndex target world stop direction ordinal draw serverKid bounds query).run before)) :
    first result.2 = (first before && !trigger query before) := by
  have law := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_phase draw
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
    serverKid bounds (some target.2.val)
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
    query before result reached
  cases query with
  | inl publicQuery =>
      exact law.trans (congrArg (fun fired => first before && !fired)
        (trigger_agrees (.inl publicQuery) before))
  | inr request => exact law

/-- The actual counted callback does not use a new-test draw after its stored session exists. -/
theorem inner_after (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S) (done : first before = false) :
    (innerFlat cfg rootIndex target world stop direction ordinal left serverKid bounds query).run before =
      (innerFlat cfg rootIndex target world stop direction ordinal right serverKid bounds query).run before := by
  cases phase : before.1.ledger.ledger.test with
  | none =>
      simp only [first, phase, Option.isNone_none] at done
      cases done
  | some session =>
      exact RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_after left right
        RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
        serverKid bounds (some target.2.val)
        (wordWith cfg rootIndex target world stop direction ordinal
          (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
        query before session phase

/-- Every actual nontriggering counted callback is independent of the supplied test draw. -/
theorem inner_quiet (left right : OracleComp PqxdhDeploymentInterface.Spec Bool)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S) (quiet : trigger query before = false) :
    (innerFlat cfg rootIndex target world stop direction ordinal left serverKid bounds query).run before =
      (innerFlat cfg rootIndex target world stop direction ordinal right serverKid bounds query).run before := by
  exact RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_quiet left right
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last cfg.setup.source.crypto
    serverKid bounds (some target.2.val)
    (wordWith cfg rootIndex target world stop direction ordinal
      (countedCtx RegistrationNativePlatformPublicAdapterLiveFsCtxRoute.ctxDecode cfg.setup.source.crypto))
    query before ((trigger_agrees query before).trans quiet)

/-- The actual outer stamp preserves equality and the absorbing tested phase after the first test. -/
theorem record_after (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S × Bool)
    (done : first before.1 = false) (bit : Bool) :
    (recordFlat cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit
      serverKid bounds query).run before =
      (recordFlat cfg rootIndex target world stop direction ordinal (drawConst bit) serverKid bounds query).run before ∧
    ∀ result ∈ support ((recordFlat cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds query).run before), first result.2.1 = false := by
  constructor
  · exact congrArg (fun work : ProbComp ((AdversarySpec source KemSK).Range query × S) =>
      (fun result => (result.1, (result.2, before.2 || escape query before.1 result.2))) <$> work)
      (inner_after cfg rootIndex target world stop direction ordinal
        PqxdhDeploymentSecrecy.drawBit (drawConst bit) serverKid bounds query before.1 done)
  · intro result reached
    have actual := (escape_result (innerFlat cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds) escape query before result reached).1
    have phase := inner_phase cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds query before.1 (result.1, result.2.1) actual
    simpa only [done, Bool.false_and] using phase

/-- The actual quiet callback retains its first phase and ignores the fixed bit through the same escape stamp. -/
theorem record_quiet (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S × Bool)
    (waiting : first before.1 = true) (quiet : trigger query before.1 = false) (bit : Bool) :
    (recordFlat cfg rootIndex target world stop direction ordinal (drawConst bit) serverKid bounds query).run before =
      (recordFlat cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit
        serverKid bounds query).run before ∧
    ∀ result ∈ support ((recordFlat cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds query).run before), first result.2.1 = true := by
  constructor
  · exact congrArg (fun work : ProbComp ((AdversarySpec source KemSK).Range query × S) =>
      (fun result => (result.1, (result.2, before.2 || escape query before.1 result.2))) <$> work)
      (inner_quiet cfg rootIndex target world stop direction ordinal
        (drawConst bit) PqxdhDeploymentSecrecy.drawBit serverKid bounds query before.1 quiet)
  · intro result reached
    have actual := (escape_result (innerFlat cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds) escape query before result reached).1
    have phase := inner_phase cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds query before.1 (result.1, result.2.1) actual
    simpa only [waiting, quiet, Bool.not_false, Bool.true_and] using phase

/-- The same deterministic whole-query stamp lifts the actual fair first-trigger distribution and its terminal phase. -/
theorem record_fire (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (AdversarySpec source KemSK).Domain) (before : S × Bool)
    (waiting : first before.1 = true) (fired : trigger query before.1 = true) :
    (recordFlat cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit
      serverKid bounds query).run before =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        (recordFlat cfg rootIndex target world stop direction ordinal (drawConst bit) serverKid bounds query).run before) ∧
    ∀ bit, ∀ result ∈ support ((recordFlat cfg rootIndex target world stop direction ordinal
      (drawConst bit) serverKid bounds query).run before), first result.2.1 = false := by
  constructor
  · have step := RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_fire
      cfg rootIndex target world stop direction ordinal serverKid bounds query before.1 waiting fired
    have mapped := step.bind_left (fun result => pure
      (result.1, (result.2, before.2 || escape query before.1 result.2)))
    simp only [bind_pure_comp, map_bind] at mapped
    exact mapped
  · intro bit result reached
    have actual := (escape_result (innerFlat cfg rootIndex target world stop direction ordinal
      (drawConst bit) serverKid bounds) escape query before result reached).1
    have phase := inner_phase cfg rootIndex target world stop direction ordinal
      (drawConst bit) serverKid bounds query before.1 (result.1, result.2.1) actual
    simpa only [waiting, fired, Bool.not_true, Bool.and_false] using phase

/-- Every local premise is supplied by the actual counted/stamped client before hoisting across the whole adaptive program. -/
theorem record_hoist {A : Type} (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (program : OracleComp (AdversarySpec source KemSK) A) (before : S × Bool)
    (waiting : first before.1 = true) :
    (simulateQ (recordFlat cfg rootIndex target world stop direction ordinal
      PqxdhDeploymentSecrecy.drawBit serverKid bounds) program).run before =ᵈ
      (($ᵗ Bool : ProbComp Bool) >>= fun bit =>
        (simulateQ (recordFlat cfg rootIndex target world stop direction ordinal
          (drawConst bit) serverKid bounds) program).run before) :=
  RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.hoist_first
    (recordFlat cfg rootIndex target world stop direction ordinal PqxdhDeploymentSecrecy.drawBit serverKid bounds)
    (fun bit => recordFlat cfg rootIndex target world stop direction ordinal (drawConst bit) serverKid bounds)
    (fun state => first state.1) (fun query state => trigger query state.1)
    (record_after cfg rootIndex target world stop direction ordinal serverKid bounds)
    (record_quiet cfg rootIndex target world stop direction ordinal serverKid bounds)
    (record_fire cfg rootIndex target world stop direction ordinal serverKid bounds)
    program before waiting

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.trigger_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.trigger_agrees

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_phase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_fire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_fire

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_hoist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_hoist

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.trigger_agrees excludes [simulateQ]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_phase includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_phase, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.trigger_agrees]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_after includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_after]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_quiet includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatClientPhase.client_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.trigger_agrees]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_after, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_phase]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_phase]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_fire includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatFirstDraw.inner_fire, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.inner_phase]
#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_hoist includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatHoist.hoist_first, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_after, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_quiet, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRecordHoist.record_fire]
