-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenanceClientView
/-! The joint client invariant extends the original Word invariant with token coordinates, constructor provenance of every current root and ordered snapshot, and exact owner kinds. Actual low-query preservation uses the reached pre-view token and matched receipt from the same source execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativeSecretWord (Word Key)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (Low VSpec lowG afterLowG)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (Scope)

structure JointInvO (hmac : PqxdhSecretInputKdf.HmacSha512) (index : Nat)
    (state : ClientStateO n source P KemSK) : Prop where
  word : WordInvO hmac index state.2
  origins : ClientOrigins index (labelsH state.2.1.1.2.2) state.1
  kinds : ClientKinds state.1

variable {E I : Type} {base : OracleSpec I} [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

theorem joint_low_inv (currentScope : Option Scope) (query : Low.Domain)
    (before : ClientStateO n source P KemSK) (prior : JointInvO cfg.setup.hmac index before)
    (result : Low.Range query × ClientStateO n source P KemSK)
    (supported : result ∈ support ((stack (lowG lastO currentScope) (wordO cfg index target) query).run before)) :
    JointInvO cfg.setup.hmac index result.2 := by
  obtain ⟨sc, sw⟩ := before
  rw [stack_apply, support_map] at supported
  obtain ⟨x, actual, rfl⟩ := supported
  have unfolded : (lowG (source := source) (KemSK := KemSK) lastO currentScope query).run sc = (do
      let view ← (VSpec RootO ObsO source KemSK).query .view
      let reply ← (VSpec RootO ObsO source KemSK).query (.low view.parsed query)
      pure (reply.1, afterLowG lastO currentScope query reply.1 reply.2 view sc)) := rfl
  rw [unfolded] at actual
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at actual
  obtain ⟨a, viewSupport, b, lowSupport, rfl⟩ := actual
  rw [wordO_view_run cfg index target sw, mem_support_pure_iff] at viewSupport
  subst a
  have masked := maskWordO_inv cfg.setup.hmac index sw prior.word
  have wordAfter := wordO_source_inv cfg index target _ (maskWordO sw) masked b lowSupport
  simp only [wordO, StateT.run, support_map] at lowSupport
  obtain ⟨reached, actualLow, rfl⟩ := lowSupport
  have fields := low_facts cfg index _ query (maskWordO sw).1 sw.2 reached
    masked.original masked.chronology masked.tokens actualLow
  obtain ⟨suffix, appended, _observed⟩ := fields.1.appended
  change reached.2.1.2.2 = sw.1.1.2.2 ++ suffix at appended
  have logAppend : labelsH reached.2.1.2.2 = labelsH sw.1.1.2.2 ++ labelsH suffix := by
    simp only [labelsH, appended, List.filterMap_append]
  have extend (value : RootO) (held : Origin index (labelsH sw.1.1.2.2) value) :
      Origin index (labelsH reached.2.1.2.2) value := by
    rw [logAppend]
    exact origin_append index (labelsH sw.1.1.2.2) (labelsH suffix) value held
  have oldOrigins : ClientOrigins index (labelsH reached.2.1.2.2) sc := by
    rw [logAppend]
    exact clientOrigins_append index (labelsH sw.1.1.2.2) (labelsH suffix) sc prior.origins
  refine ⟨wordAfter, ?_, afterLow_kinds lastO currentScope query reached.1.1
    (reached.1.2, reportH (maskWordO sw).1.1.2.2 reached.2.1.2.2)
    (tagViewH sw.2 (viewH (maskWordO sw).1.1.1)) sc prior.kinds⟩
  apply afterLow_origins index (labelsH reached.2.1.2.2) currentScope query reached.1.1
    (reached.1.2, reportH (maskWordO sw).1.1.2.2 reached.2.1.2.2)
    (tagViewH sw.2 (viewH (maskWordO sw).1.1.1)) sc oldOrigins
  · intro token value found
    exact extend value (viewH_token_origin cfg.setup.hmac index (maskWordO sw).1 sw.2 masked token value found)
  · intro value chosen
    exact low_last_origin cfg index _ query (maskWordO sw) masked reached actualLow value chosen

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.JointInvO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.JointInvO
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_low_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.joint_low_inv
