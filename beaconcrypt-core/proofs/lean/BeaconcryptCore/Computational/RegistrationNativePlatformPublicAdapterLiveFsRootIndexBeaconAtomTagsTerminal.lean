-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeSecretWordLifecycleOwnerPhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishWorld
/-! The actual moved Finish prefix consumes InitSent and every continuation keeps the owner terminal. These source support laws apply before interpreting any private root reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open RegistrationNativeBeaconFrontend (M Owner Phase Trusted)
open RegistrationWorldAgreementCompiler (EnvState)
open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone Terminal)
open PqxdhServerAuthExperiment (Setup)
variable {n : Nat} {ι KemSK Auxiliary Value Next : Type} {base : OracleSpec ι} {source : RegistrationNativeMldsa.Source}
private def Keeps (index : Nat) (work : M n KemSK source Auxiliary Value) : Prop :=
  ∀ owners env result, NativeDone index owners → result ∈ support ((work.run owners).run env) → NativeDone index result.1.2

private theorem pure_keeps (index : Nat) (value : Value) : Keeps index (pure value : M n KemSK source Auxiliary Value) := by
  intro owners env result valid supported
  simp only [StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  exact valid

private theorem bind_keeps (index : Nat) (work : M n KemSK source Auxiliary Value)
    (next : Value → M n KemSK source Auxiliary Next) (first : Keeps index work)
    (later : ∀ value, Keeps index (next value)) : Keeps index (work >>= next) := by
  intro owners env result valid supported
  simp only [StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨middle, stepped, continued⟩ := supported
  exact later middle.1.1 middle.1.2 middle.2 result (first owners env middle valid stepped) continued

private theorem lift_keeps (index : Nat) (work : StateT (EnvState Auxiliary) (OracleComp (Trusted n KemSK)) Value) :
    Keeps index (StateT.lift work : M n KemSK source Auxiliary Value) := by
  intro owners env result valid supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨middle, _stepped, equal⟩ := supported
  cases equal
  exact valid


private theorem readonly_keeps (index : Nat) (work : M n KemSK source Auxiliary Value)
    (readonly : RegistrationNativeBeaconFootprint.ReadOnly work) : Keeps index work := by
  intro owners env result valid supported
  rw [readonly owners env result supported]
  exact valid

private theorem terminal_phase_keeps (index target : Nat) (phase : Phase) (terminal : Terminal phase) :
    Keeps index (RegistrationNativeBeaconFrontend.updatePhase (n := n) (KemSK := KemSK) (mldsaSource := source) (Auxiliary := Auxiliary) target phase) := by
  intro owners env result valid supported
  simp only [RegistrationNativeBeaconFrontend.updatePhase, StateT.run_modify, StateT.run_pure, mem_support_pure_iff] at supported
  cases supported
  cases found : owners[target]? with
  | none => simpa only [found] using valid
  | some current =>
    by_cases same : index = target
    · subst target
      refine ⟨{current with phase}, ?_, terminal⟩
      simpa only [found] using (List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1 (a := {current with phase}))
    · obtain ⟨earlier, atIndex, done⟩ := valid
      refine ⟨earlier, ?_, done⟩
      simpa only [found, List.getElem?_set_ne (Ne.symm same)] using atIndex

private theorem abort_return_keeps (index : Nat) (owner : Owner source) (value : Value) :
    Keeps index (RegistrationNativeBeaconFrontend.abort owner *> pure value : M n KemSK source Auxiliary Value) := by
  rw [seqRight_eq_bind]
  exact bind_keeps index _ _ (readonly_keeps index _ (RegistrationNativeBeaconFootprint.abort_readonly owner))
    (fun _ => pure_keeps index value)

private theorem install_keeps (index target : Nat) (owner : Owner source) (completed : registration.CompletedBeacon) :
    Keeps index (RegistrationNativePlatformBeaconFinish.install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) target owner completed) := by
  unfold RegistrationNativePlatformBeaconFinish.install
  split
  · exact pure_keeps index _
  · exact pure_keeps index _
  · apply bind_keeps index _ _ (lift_keeps index _)
    intro installed
    cases installed with
    | false => exact abort_return_keeps index owner _
    | true => exact bind_keeps index _ _ (terminal_phase_keeps index target _ trivial) (fun _ => pure_keeps index _)

private theorem afterAgreement_keeps (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index target : Nat) (owner : Owner source) (agreed : RustM agreement.AgreementEffect) :
    Keeps index (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement (n := n) (KemSK := KemSK)
      (Auxiliary := Auxiliary) setup wire target owner agreed) := by
  unfold RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement
  cases agreed with
  | fail error | div => exact abort_return_keeps index owner _
  | ok effect =>
    cases effect
    all_goals first
      | exact abort_return_keeps index owner _
      | apply bind_keeps index _ _ (readonly_keeps index _
          (RegistrationNativeBeaconFootprint.program_readonly _ (RegistrationNativeBeaconFootprint.record_readonly setup wire) _))
        intro opened
        cases opened with
        | fail error | div => exact abort_return_keeps index owner _
        | ok reply => cases reply with
          | Err previous => exact abort_return_keeps index owner _
          | Ok established => exact install_keeps index target owner established

theorem afterAgreement_done (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (index target : Nat) (owner : Owner source) (agreed : RustM agreement.AgreementEffect)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvState Auxiliary)
    (result : (RustM (Option Pqxdh.Bytes) × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary)
    (valid : NativeDone index owners)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement (n := n)
      setup wire target owner agreed).run owners).run env)) : NativeDone index result.1.2 :=
  afterAgreement_keeps setup wire index target owner agreed owners env result valid supported

theorem rejected_done (index : Nat) (owner : Owner source) (value : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvState Auxiliary)
    (result : (Value × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary)
    (valid : NativeDone index owners)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner value :
      M n KemSK source Auxiliary Value).run owners).run env)) : NativeDone index result.1.2 :=
  abort_return_keeps index owner value owners env result valid supported

/-- A pre-verification rejection (c5ed42a8) writes back the stored phase of `target` only, so every other terminal owner position stays terminal. -/
theorem restored_done (index target : Nat) (different : index ≠ target) (owner : Owner source) (value : Value)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvState Auxiliary)
    (result : (Value × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary)
    (valid : NativeDone index owners)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored target owner value :
      M n KemSK source Auxiliary Value).run owners).run env)) : NativeDone index result.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
    seqRight_eq_bind, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, mem_support_pure_iff] at supported
  subst supported
  obtain ⟨earlier, present, terminal⟩ := valid
  cases found : owners[target]? with
  | none =>
    dsimp only
    exact ⟨earlier, present, terminal⟩
  | some current =>
    dsimp only
    exact ⟨earlier, by simpa only [List.getElem?_set_ne (Ne.symm different)] using present, terminal⟩

theorem prepare_done (setup : Setup base KemSK) (index target : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (env : EnvState Auxiliary)
    (result : (RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary)
    (valid : NativeDone index owners)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n)
      setup target pending aborted packet).run owners).run env)) : NativeDone index result.1.2 := by
  exact (bind_keeps index _ _ (terminal_phase_keeps index target (.aborted aborted) trivial) (fun _ => readonly_keeps index _
    (RegistrationNativeBeaconFootprint.program_readonly _ (RegistrationNativeBeaconFootprint.authentication_readonly setup) _)))
    owners env result valid supported

theorem prepare_consumes (setup : Setup base KemSK) (index : Nat)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source) (owner : Owner source) (found : owners[index]? = some owner)
    (env : EnvState Auxiliary)
    (result : (RustM RegistrationResponseExecutor.ResponseResult × RegistrationNativeBeaconFrontend.State source) × EnvState Auxiliary)
    (supported : result ∈ support (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare (n := n)
      setup index pending aborted packet).run owners).run env)) : NativeDone index result.1.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare, RegistrationNativeBeaconFrontend.updatePhase,
    StateT.run_bind, StateT.run_modify, pure_bind, found] at supported
  have unchanged := RegistrationNativeBeaconFootprint.program_readonly
    (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := Auxiliary) setup source)
    (RegistrationNativeBeaconFootprint.authentication_readonly setup) (RegistrationResponseExecutor.begin pending
      (match packet with | none => .None | some value => .Some value))
  cases packet <;> rw [unchanged _ env result supported]
  all_goals exact ⟨{owner with phase := .aborted aborted}, List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1, trivial⟩
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.afterAgreement_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.afterAgreement_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.rejected_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.rejected_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.prepare_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.prepare_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.prepare_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.prepare_consumes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.restored_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.restored_done
