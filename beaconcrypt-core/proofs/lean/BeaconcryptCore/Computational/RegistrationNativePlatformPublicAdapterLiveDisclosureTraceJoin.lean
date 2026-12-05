-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootSource
/-! Exact common projections of free oracle trees have a joint tree over the same oracle calls/replies. Both complete private outcomes are retained; this structural join introduces neither conditional resampling nor an additional random draw. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin
variable {I A B C : Type} {spec : OracleSpec.{0,0} I}

/-- A shared observation is implemented by one original oracle tree while retaining both unprojected outcomes. -/
theorem exists_program (left : A → C) (right : B → C)
    (first : OracleComp spec A) (second : OracleComp spec B)
    (same : left <$> first = right <$> second) :
    ∃ joint : OracleComp spec {pair : A × B // left pair.1 = right pair.2},
      (fun result => result.val.1) <$> joint = first ∧
      (fun result => result.val.2) <$> joint = second := by
  induction first using OracleComp.inductionOn generalizing second with
  | pure a =>
    cases second with
    | pure b =>
      have values : left a = right b := by
        change PFunctor.FreeM.pure (left a) = PFunctor.FreeM.pure (right b) at same
        injection same
      exact ⟨pure ⟨(a, b), values⟩, rfl, rfl⟩
    | queryBind query next =>
      change PFunctor.FreeM.pure (left a) = PFunctor.FreeM.liftBind query (fun reply => right <$> next reply) at same
      cases same
  | query_bind query next ih =>
    cases second with
    | pure b =>
      change PFunctor.FreeM.liftBind query (fun reply => left <$> next reply) = PFunctor.FreeM.pure (right b) at same
      cases same
    | queryBind selected following =>
      change PFunctor.FreeM.liftBind query (fun reply => left <$> next reply) =
        PFunctor.FreeM.liftBind selected (fun reply => right <$> following reply) at same
      injection same with queryEq continuationEq
      cases queryEq
      have agreeing (reply : spec.Range query) : left <$> next reply = right <$> following reply :=
        congrFun (eq_of_heq continuationEq) reply
      choose together leftEq rightEq using fun reply => ih reply (following reply) (agreeing reply)
      refine ⟨(spec.query query : OracleComp spec _) >>= together, ?_, ?_⟩
      · rw [map_bind]
        exact bind_congr leftEq
      · change (fun result => result.val.2) <$> ((spec.query query : OracleComp spec _) >>= together) = (spec.query query : OracleComp spec _) >>= following
        rw [map_bind]
        exact bind_congr rightEq

noncomputable def program (left : A → C) (right : B → C)
    (first : OracleComp spec A) (second : OracleComp spec B)
    (same : left <$> first = right <$> second) :
    OracleComp spec {pair : A × B // left pair.1 = right pair.2} :=
  (exists_program left right first second same).choose

/-- Erasing the second private outcome gives the identical complete first oracle program. -/
theorem first_map (left : A → C) (right : B → C)
    (first : OracleComp spec A) (second : OracleComp spec B)
    (same : left <$> first = right <$> second) :
    (fun result => result.val.1) <$> program left right first second same = first :=
  (exists_program left right first second same).choose_spec.1

/-- Erasing the first private outcome gives the identical complete second oracle program. -/
theorem second_map (left : A → C) (right : B → C)
    (first : OracleComp spec A) (second : OracleComp spec B)
    (same : left <$> first = right <$> second) :
    (fun result => result.val.2) <$> program left right first second same = second :=
  (exists_program left right first second same).choose_spec.2

/-- Every supported joint outcome is supported by both original complete computations, with the common observation equal by its subtype. -/
theorem supported (left : A → C) (right : B → C)
    (first : OracleComp spec A) (second : OracleComp spec B)
    (same : left <$> first = right <$> second)
    (result : {pair : A × B // left pair.1 = right pair.2})
    (reached : result ∈ support (program left right first second same)) :
    result.val.1 ∈ support first ∧ result.val.2 ∈ support second := by
  constructor
  · rw [← first_map left right first second same, support_map]
    exact ⟨result, reached, rfl⟩
  · rw [← second_map left right first second same, support_map]
    exact ⟨result, reached, rfl⟩


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.exists_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.exists_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.first_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.first_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.second_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.second_map

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureTraceJoin.supported
