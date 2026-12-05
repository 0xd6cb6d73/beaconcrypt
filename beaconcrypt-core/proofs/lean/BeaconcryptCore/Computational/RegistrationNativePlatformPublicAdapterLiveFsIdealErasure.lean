-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasureBuildStep
/-!
The client-generic Word/slot erasure interface exports the concrete closed-list projection and cast-free joint one-query laws.

The congruence laws cover every original query and challenge site under Fits, retaining the ordered observations, counters, provider, root cache and each saved read's own snapshot. Selected raw opening replies use keep and selected opened application suffixes use length.

The initial Build and record-send clauses compare payload-only inputs from projection-equal states. Their query-local known-key flag starts false and is paired with any approved class-dependent stamp. The complete result is masked exactly when a known-key seal occurs; the plain clauses forget the trivial stamp.

The lower countCtx/countStamp transport is the separate F-WP30c bridge. These exports retain the original Word × (Nat × lower-state) association consumed by knownWith and wordWith.
-/
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure

/-- The concrete layer-(a) projection on the full Word, counter and replay state. -/
abbrev projection := @stateProjection

/-- The same projection retains the approved stamp verbatim. -/
abbrev stampedProjection := @stampedStateProjection

/-- Every original query has a joint plain congruence in a fixed reply type. -/
abbrev plain_congruence := @per_query_congr

/-- Every original query retains the approved class-dependent stamp in the same fixed reply type. -/
abbrev stamped_congruence := @per_query_congr_stamped

/-- S1 is the initial-cell Build clause with its payload-only forall-key prefix premise. -/
abbrev initial_step := @initial_build_step

/-- Stamped S1 includes the same query-local known-key-seal mask. -/
abbrev initial_step_stamped := @initial_build_step_stamped

/-- S2 covers the original server and beacon sends at every selected record site. -/
abbrev record_step := @send_step

/-- Stamped S2 retains the full result, reached state, replay and counter stamp jointly. -/
abbrev record_step_stamped := @send_step_stamped

/-- Reads retain their literal original reply for every transcript and request. -/
abbrev read_congruence := @read_clause

/-- The read clause also retains the approved stamp. -/
abbrev read_congruence_stamped := @read_clause_stamped

#guard_full_output_values projection includes [stateProjection]
#guard_full_output_values stampedProjection includes [stampedStateProjection]
#guard_full_output_values plain_congruence includes [per_query_congr]
#guard_full_output_values stamped_congruence includes [per_query_congr_stamped]
#guard_full_output_values initial_step includes [initial_build_step]
#guard_full_output_values initial_step_stamped includes [initial_build_step_stamped]
#guard_full_output_values record_step includes [send_step]
#guard_full_output_values record_step_stamped includes [send_step_stamped]
#guard_full_output_values read_congruence includes [read_clause]
#guard_full_output_values read_congruence_stamped includes [read_clause_stamped]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms projection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stampedProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stampedProjection
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.plain_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms plain_congruence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.stamped_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stamped_congruence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms initial_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.initial_step_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms initial_step_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms record_step
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.record_step_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms record_step_stamped
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms read_congruence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure.read_congruence_stamped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms read_congruence_stamped
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealErasure
