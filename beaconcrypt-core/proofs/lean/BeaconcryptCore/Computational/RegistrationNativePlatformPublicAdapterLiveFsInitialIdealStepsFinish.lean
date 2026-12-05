-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongr

/-! Congruence of the flattened initial handler under the projection for the Finish query. Finish is one view query followed by one low Finish query. The client stores the returned application privately and the projection keeps only its length; the public reply is whether an application was returned, and the root table changes only through that bit and the last observed root. The erasure step's Finish reply view keeps either the whole application or its length, the observations verbatim, and the reached Word state through the slot view, so the reply length, the success bit and the observations are functions of the reply view. Two states with the same projection therefore give the same masked projected Finish law. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.Component
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery View)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts)
open RegistrationNativePlatformPublicAdapterLiveFsIdealErasure (payloadKeep slotView FixedVReply fixedVResultView)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsProject (wordProjection piI badT clientView TauI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsChallenge (wordC)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)
open RegistrationNativePlatformPublicAdapterInitialPayloadInterface (project Entry)
open RegistrationNativePlatformPublicAdapterInitialPayloadRuntime (applicationReply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (afterLowG finishG)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatStateI initialFlat)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorMaskedProjection (maskOut)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsCongrWord

/-- The length of the application in a Finish reply view: the whole application or its recorded length. -/
def finishLen : Option (Pqxdh.Bytes ⊕ Nat) → Option Nat
  | none => none
  | some (.inl bytes) => some bytes.length
  | some (.inr length) => some length

/-- The Finish reply view determines the length of the returned application, whether or not it was erased. -/
theorem finish_len (erase : Bool) (reply : Option Pqxdh.Bytes) :
    finishLen (reply.map fun bytes => if erase then .inr bytes.length else .inl bytes) = reply.map List.length := by
  cases reply <;> cases erase <;> rfl

/-- The public part of a Finish reply read off the erasure step's reply view: the application length and the observations. -/
noncomputable def decodeF {source : RegistrationNativeMldsa.Source} {KemSK : Type} (parsed owner : Nat) (raw : Slice U8)
    (σ : FixedVReply (source := source) (KemSK := KemSK) (Nat × Pqxdh.Bytes) (.low parsed (.inl (.inr (.finish owner raw))))) :
    Option Nat × List (Option CellService.Handle) :=
  (finishLen σ.2.1, σ.2.2)

/-- The masked projected outcome of a Finish query from the application length, the observations and the reached Word projection. -/
noncomputable def finOut {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (g : StateGI CellService.Handle source KemSK) (e : Bool) (owner : Nat) (raw : Slice U8)
    (pub : Option Nat × List (Option CellService.Handle))
    (wp : RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.ViewType (wordProjection (n := n) (source := source) (P := P) (KemSK := KemSK))) :
    Option (Bool × TauI n source P KemSK) :=
  maskOut badT (pub.1.isSome, ((⟨g.core.ledger, finishG owner (pub.1.map fun _ => []) (last pub.2) g.core.roots,
      g.core.snapshots, RegistrationNativePlatformPublicAdapterLiveDisclosure.tick g.core.history, g.core.flag⟩,
    g.selected, g.transcript ++ [Entry.mk (.inl (.inr (.finish owner raw))) pub.1.isSome],
    g.application.map (fun entry => (entry.1, entry.2.map List.length)) ++ [(owner, pub.1)], g.sourceOrdinal + 1), wp, e))

/-- The masked projected outcome of a Finish query factors through the application length and the observations. -/
theorem fin_out {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}
    (g : StateGI CellService.Handle source KemSK) (e : Bool) (owner : Nat) (raw : Slice U8)
    (view : View CellService.Handle)
    (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range (.inl (.inr (.finish owner raw))))
    (obs : List (Option CellService.Handle)) (l2 : State n source P KemSK × (Nat × (RandomState × Counts))) :
    maskOut badT (Prod.map id piI (project (.inr (.finish owner raw)) reply,
        ((ordClient g (.inr (.finish owner raw)) view reply obs, l2), e))) =
      finOut g e owner raw (reply.map List.length, obs) (wordProjection l2) := by
  rcases reply with _ | bytes
  all_goals simp [ordClient, finOut, piI, clientView, afterLowG, RegistrationNativePlatformPublicAdapterLiveFsHandleClient.updateG,
    finishG, applicationReply, RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessSnapshot.note, project]

section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)

/-- The erasure step's reply view of a low Finish query determines the application length and keeps the observations, and its reached view is the slot view of the reached Word state. -/
theorem finish_view (parsed owner : Nat) (raw : Slice U8) (before : State n source P KemSK)
    (r : (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).Range
      (.low parsed (.inl (.inr (.finish owner raw)))))
    (w' : State n source P KemSK) :
    decodeF parsed owner raw (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl (.inr (.finish owner raw)))) (r, w')).1 =
        (r.1.map List.length, r.2) ∧
    (fixedVResultView payloadKeep cfg.setup.source world .serverToBeacon 0 cfg.route
      (RegistrationNativeWire.ledgerCodec cfg.wire).frameRead before (.low parsed (.inl (.inr (.finish owner raw)))) (r, w')).2 =
      slotView .serverToBeacon 0 w' :=
  ⟨Prod.ext (finish_len _ r.1) rfl, rfl⟩

/-- The masked projected law of a Finish query, through the application length and the observations. -/
theorem finish_masked (bit : Bool) (owner : Nat) (raw : Slice U8) (g : StateGI CellService.Handle source KemSK)
    (l : State n source P KemSK × (Nat × (RandomState × Counts))) (e : Bool) :
    maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world bit (.inl (.inl (.inr (.finish owner raw))))).run ((g, l), e) =
      (wordC cfg rootIndex target world .view).run l >>= fun a =>
        (fun r => finOut g e owner raw (r.1.1.map List.length, r.1.2) (wordProjection r.2)) <$>
          (wordC cfg rootIndex target world (.low a.1.parsed (.inl (.inr (.finish owner raw))))).run a.2 := by
  rw [ordinary_run]
  simp only [map_bind, map_pure, ordinary_quiet, Bool.or_false]
  refine bind_congr fun a => ?_
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  exact congrArg pure (fin_out g e owner raw a.1 r.1.1 r.1.2 r.2)

/-- Finish congruence: two states with the same projection give the same masked projected Finish law. -/
theorem finish_congr (b : Bool) (owner : Nat) (raw : Slice U8) (s s' : FlatStateI n source P KemSK) (same : piI s = piI s') :
    maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world b (.inl (.inl (.inr (.finish owner raw))))).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world b (.inl (.inl (.inr (.finish owner raw))))).run s' := by
  obtain ⟨⟨g, w, next, rs, c⟩, e⟩ := s
  obtain ⟨⟨g', w', next', rs', c'⟩, e'⟩ := s'
  have hc : clientView g = clientView g' := congrArg (fun t => t.1) same
  have hw : wordProjection (w, (next, (rs, c))) = wordProjection (w', (next', (rs', c'))) :=
    congrArg (fun t => t.2.1) same
  have he : e = e' := congrArg (fun t => t.2.2) same
  have hcore : g.core = g'.core := congrArg (fun t => t.1) hc
  have htr : g.transcript = g'.transcript := congrArg (fun t => t.2.2.1) hc
  have hsel : g.selected = g'.selected := congrArg (fun t => t.2.1) hc
  have happ : g.application.map (fun entry => (entry.1, entry.2.map List.length)) =
      g'.application.map (fun entry => (entry.1, entry.2.map List.length)) := congrArg (fun t => t.2.2.2.1) hc
  have hord : g.sourceOrdinal = g'.sourceOrdinal := congrArg (fun t => t.2.2.2.2) hc
  rw [finish_masked cfg rootIndex target world b owner raw g _ e,
    finish_masked cfg rootIndex target world b owner raw g' _ e']
  refine EvalDistEq.trans (my := (wordC cfg rootIndex target world .view).run (w', (next', (rs', c'))) >>= _)
    (proj_bind_congr wordProjection _ _ _ ?_ ?_) (eq_dist ?_)
  rotate_left 2
  · congr 1
    funext a
    congr 1
    funext r
    simp only [finOut, hcore, htr, hsel, happ, hord, he]
  · exact verbatim_congr cfg rootIndex target world .view (fun _ _ _ => rfl) (fun σ => σ.2) (fun _ _ _ => rfl)
      (fun r wp => (r, wp)) w w' next next' rs rs' c c' hw
  · rintro a ⟨w1, n1, rs1, c1⟩ ⟨w1', n1', rs1', c1'⟩ h1
    exact eq_dist (decoded_congr cfg rootIndex target world (.low a.parsed (.inl (.inr (.finish owner raw))))
      (decodeF a.parsed owner raw) (fun r => (r.1.map List.length, r.2))
      (fun before r w2 => (finish_view cfg world a.parsed owner raw before r w2).2)
      (fun before r w2 => (finish_view cfg world a.parsed owner raw before r w2).1)
      (fun pub wp => finOut g e owner raw pub wp) w1 w1' n1 n1' rs1 rs1' c1 c1' h1)

/-- Congruence premise of the masked projection for the Finish query, in the shape `masked_projection` consumes. -/
theorem flat_congr_finish (b : Bool) (owner : Nat) (raw : Slice U8) (s s' : FlatStateI n source P KemSK)
    (same : piI s = piI s') (_good : ¬ badT (piI s)) :
    maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world b (.inl (.inl (.inr (.finish owner raw))))).run s =ᵈ
      maskOut badT <$> Prod.map id piI <$>
        (initialFlat cfg rootIndex target world b (.inl (.inl (.inr (.finish owner raw))))).run s' :=
  finish_congr cfg rootIndex target world b owner raw s s' same

end Word

-- dependency guards
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finishLen' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finishLen
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_len' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_len
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.decodeF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.decodeF
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finOut
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.fin_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.fin_out
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_view
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_masked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_masked
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.finish_congr
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.flat_congr_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish.flat_congr_finish

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealStepsFinish
