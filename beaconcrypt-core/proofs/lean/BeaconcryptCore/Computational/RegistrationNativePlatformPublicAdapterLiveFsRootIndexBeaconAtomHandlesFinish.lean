-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomRosterFrame
import BeaconcryptCore.Computational.RegistrationNativeKemBirthInvariant
/-! Literal Beacon Finish preserves both stored KEM handle and public key for every owner, across every failure and successful callback. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles
open BeaconcryptCore.Refinement
open RegistrationNativeBeaconFrontend (M Owner)

section Generic
variable {J Auxiliary : Type} {spec : OracleSpec J} {source : RegistrationNativeMldsa.Source}
local notation "OwnerM" => StateT (RegistrationNativeBeaconFrontend.State source)
  (StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary) (OracleComp spec))

/-- Every supported outcome of an owner-state program keeps the ordered owner KEM public keys, for every oracle reply. -/
def KeepsHandles {Value : Type} (work : OwnerM Value) : Prop :=
  ∀ owners environment result, result ∈ support ((work.run owners).run environment) →
    result.1.2.map RegistrationNativeKemBirthInvariant.metadata = owners.map RegistrationNativeKemBirthInvariant.metadata

private theorem pure_keeps {Value : Type} (value : Value) : KeepsHandles (spec := spec) (source := source) (Auxiliary := Auxiliary) (pure value) := by
  intro owners environment result supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst supported
  rfl

private theorem bind_keeps {A B : Type} (work : OwnerM A) (next : A → OwnerM B)
    (first : KeepsHandles work) (rest : ∀ value, KeepsHandles (next value)) : KeepsHandles (work >>= next) := by
  intro owners environment result supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, reached, continued⟩ := supported
  exact (rest middle.1.1 middle.1.2 middle.2 result continued).trans (first owners environment middle reached)

private theorem get_keeps {Value : Type} (next : RegistrationNativeBeaconFrontend.State source → OwnerM Value)
    (rest : ∀ owners, KeepsHandles (next owners)) : KeepsHandles (get >>= next) := by
  intro owners environment result supported
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at supported
  exact rest owners owners environment result supported

end Generic

section Native
variable {n : Nat} {KemSK Auxiliary : Type} {source : RegistrationNativeMldsa.Source}

private theorem lift_keeps {Value : Type} (work : StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary)
    (OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK)) Value) :
    KeepsHandles (StateT.lift work : M n KemSK source Auxiliary Value) := by
  intro owners environment result supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨middle, _, returned⟩ := supported
  cases returned
  rfl

private theorem simulate_keeps {Query Value : Type} {spec : OracleSpec Query}
    (implementation : QueryImpl spec (M n KemSK source Auxiliary))
    (law : ∀ query, KeepsHandles (implementation query)) (work : OracleComp spec Value) :
    KeepsHandles (simulateQ implementation work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_keeps value
  | query_bind query next ih =>
      rw [simulateQ_bind, simulateQ_spec_query]
      exact bind_keeps _ _ (law query) ih

private theorem set_kems (owners : RegistrationNativeBeaconFrontend.State source) (index : Nat) (current next : Owner source)
    (found : owners[index]? = some current) (same : RegistrationNativeKemBirthInvariant.metadata next = RegistrationNativeKemBirthInvariant.metadata current) :
    (owners.set index next).map RegistrationNativeKemBirthInvariant.metadata = owners.map RegistrationNativeKemBirthInvariant.metadata := by
  apply List.ext_getElem?
  intro position
  simp only [List.getElem?_map, List.getElem?_set']
  by_cases here : index = position
  · subst here
    simp [found, same]
  · simp [here]

private theorem updatePhase_keeps (index : Nat) (phase : RegistrationNativeBeaconFrontend.Phase) :
    KeepsHandles (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) index phase) := by
  intro owners environment result supported
  simp only [RegistrationNativeBeaconFrontend.updatePhase, modify, modifyGet, StateT.run] at supported
  subst supported
  dsimp only
  cases found : owners[index]? with
  | none => rfl
  | some current => exact set_kems owners index current { current with phase := phase } found rfl

private theorem effect_keeps (query : (PqxdhRecordLiftInterface.EnvEffects n).Domain) :
    KeepsHandles (RegistrationNativeBeaconFrontend.effect (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) query) := lift_keeps _

private theorem sample_keeps {Value : Type} (work : ProbComp Value) :
    KeepsHandles (RegistrationNativeBeaconFrontend.sample (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary)
      (mldsaSource := source) work) := by
  unfold RegistrationNativeBeaconFrontend.sample
  exact simulate_keeps (spec := unifSpec) (fun query => RegistrationNativeBeaconFrontend.effect (.inl query)) (fun _ => effect_keeps _) work

private theorem abort_keeps (owner : Owner source) :
    KeepsHandles (RegistrationNativeBeaconFrontend.abort (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) owner) :=
  bind_keeps _ _ (effect_keeps _) (fun _ => pure_keeps _)

private theorem readonly_keeps {Value : Type} (work : M n KemSK source Auxiliary Value)
    (readonly : RegistrationNativeBeaconFootprint.ReadOnly work) : KeepsHandles work := by
  intro owners environment result supported
  rw [readonly owners environment result supported]

private theorem abort_pure_keeps {Value : Type} (owner : Owner source) (value : Value) :
    KeepsHandles ((RegistrationNativeBeaconFrontend.abort owner *> pure value) : M n KemSK source Auxiliary Value) := by
  rw [seqRight_eq_bind]
  exact bind_keeps _ _ (abort_keeps owner) (fun _ => pure_keeps value)

/-- The pre-verification rejection write-back (c5ed42a8) changes only one owner's phase. -/
private theorem restored_keeps {Value : Type} (index : Nat) (owner : Owner source) (value : Value) :
    KeepsHandles ((RegistrationNativeBeaconFrontend.updatePhase index owner.phase *> pure value) : M n KemSK source Auxiliary Value) := by
  rw [seqRight_eq_bind]
  exact bind_keeps _ _ (updatePhase_keeps index _) (fun _ => pure_keeps value)

private theorem install_keeps (index : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    KeepsHandles (RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index owner completed) := by
  unfold RegistrationNativePlatformBeaconFinish.install
  split
  · exact pure_keeps _
  · exact pure_keeps _
  · apply bind_keeps _ _ (effect_keeps _)
    intro installed
    cases installed with
    | false => exact abort_pure_keeps owner _
    | true => exact bind_keeps _ _ (updatePhase_keeps index _) (fun _ => pure_keeps _)

variable {I : Type} {base : OracleSpec I}

private theorem prepare_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket) :
    KeepsHandles (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n) (Auxiliary := Auxiliary) (source := source)
      setup index pending aborted packet) :=
  bind_keeps _ _ (updatePhase_keeps index _) (fun _ => readonly_keeps _
    (RegistrationNativeBeaconFootprint.program_readonly _ (RegistrationNativeBeaconFootprint.authentication_readonly setup) _))

private theorem afterAgreement_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (agreed : RustM agreement.AgreementEffect) :
    KeepsHandles (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement (n := n) (KemSK := KemSK)
      (Auxiliary := Auxiliary) setup wire index owner agreed) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement
  cases agreed with
  | fail error | div => exact abort_pure_keeps owner _
  | ok effect =>
    cases effect
    all_goals first
      | exact abort_pure_keeps owner _
      | apply bind_keeps _ _ (readonly_keeps _
          (RegistrationNativeBeaconFootprint.program_readonly _ (RegistrationNativeBeaconFootprint.record_readonly setup wire) _))
        intro opened
        cases opened with
        | fail error | div => exact abort_pure_keeps owner _
        | ok reply => cases reply with
          | Err previous => exact abort_pure_keeps owner _
          | Ok established => exact install_keeps index owner established

end Native

section Word
variable {n : Nat} {I KemSK E Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (restrict wordWorld frontend OnlyWorld Quiet)

private theorem restrict_query {Value : Type} (request : (PqxdhRecordLiftInterface.EnvEffects n).Domain)
    (next : (PqxdhRecordLiftInterface.EnvEffects n).Range request → OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl request)) >>= next).AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) :
    restrict (liftM ((RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl request)) >>= next) allowed =
      liftM ((PqxdhRecordLiftInterface.EnvEffects n).query request) >>= fun reply => restrict (next reply)
        (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply) := rfl

private theorem restrict_support {Value : Type} (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (allowed : work.AllQueriesSatisfy (OnlyWorld (KemSK := KemSK))) (value : Value)
    (present : value ∈ support (simulateQ (wordWorld (n := n) (source := source) (E := E) (KemSK := KemSK)) (restrict work allowed))) :
    value ∈ support work := by
  induction work using OracleComp.inductionOn with
  | pure result =>
    have same : restrict (pure result : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value) allowed = pure result := rfl
    rw [same, simulateQ_pure, mem_support_pure_iff] at present
    rw [present, mem_support_pure_iff]
  | query_bind query next ih =>
    rcases query with request | kemQuery
    · rw [restrict_query] at present
      simp only [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at present
      obtain ⟨reply, _, rest⟩ := present
      simp only [mem_support_bind_iff]
      exact ⟨reply, by simp, ih reply _ rest⟩
    · exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)

private theorem frontend_keeps {Value : Type} (work : M n KemSK source Auxiliary Value) (quiet : Quiet work) (law : KeepsHandles work) :
    KeepsHandles (frontend (E := E) work quiet) := by
  intro owners environment result supported
  exact law owners environment result (restrict_support _ _ result supported)

private theorem choice_keeps (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) :
    KeepsHandles (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice (n := n) (E := E) (Auxiliary := Auxiliary)
      setup wire index owner oneTime reply) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice
  cases reply with
  | fail error | div => exact frontend_keeps _ _ (abort_pure_keeps owner _)
  | ok result => cases result with
    | Err previous =>
      cases previous with
      | Rejected _ => exact frontend_keeps _ _ (restored_keeps index owner _)
      | Aborted _ => exact frontend_keeps _ _ (abort_pure_keeps owner _)
    | Ok authenticated =>
      intro owners environment final supported
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication, StateT.run,
        mem_support_bind_iff] at supported
      obtain ⟨agreed, _, continued⟩ := supported
      exact frontend_keeps _ _ (afterAgreement_keeps setup wire index owner _) owners agreed.2 final continued

/-- The candidate-free Word Beacon Finish body keeps the ordered owner KEM public keys on every owner, phase, authentication, agreement, opening, installation and abort branch, for every oracle reply. -/
theorem finish_keeps_handles (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index : Nat) (packet : Option registration.ResponsePacket) :
    KeepsHandles (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) (Auxiliary := Auxiliary)
      (source := source) setup wire index packet) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish
  apply get_keeps
  intro owners
  split
  · exact pure_keeps _
  · split
    · split
      · exact pure_keeps _
      · exact pure_keeps _
      · exact bind_keeps _ _ (frontend_keeps _ _ (prepare_keeps setup index _ _ packet))
          (fun reply => choice_keeps setup wire index _ _ reply)
    · exact pure_keeps _

end Word

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.KeepsHandles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.KeepsHandles

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.finish_keeps_handles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomHandles.finish_keeps_handles
