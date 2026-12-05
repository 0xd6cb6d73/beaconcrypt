-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTagsTerminal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishWorld
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishEntry
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishDriver
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishCompletion
import BeaconcryptCore.Computational.RegistrationResponseNormal
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishRoot
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelWordModelHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishGetter
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishTail
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinishKeys
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomLink
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement
/-! The actual Word Finish consumes its pending owner and preserves all terminal owner positions under every root and cache outcome. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativeSecretWord (Word)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache Auxiliary : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (ambient : QueryImpl (Ambient (n := n) (source := source) (E := E)) (StateT (Native (n := n) (source := source) (P := P)) ProbComp))
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
    (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp)) (exposed : Bool)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK) (Cache := Cache)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup ambient selected pairs publicKey challenge candidate root exposed

open RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly (frontend)
local notation "Env" => RegistrationWorldAgreementCompiler.EnvState Auxiliary
local notation "Owners" => RegistrationNativeBeaconFrontend.State source
local notation "Read" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead (Native (n := n) (source := source) (P := P)) KemSK

open RegistrationNativeSecretWordLifecycleOwnerPhase (NativeDone)
local notation "sourceSupport" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.frontend_support setup ambient selected pairs publicKey challenge candidate root exposed

private theorem model_rejected_done {Value : Type} (index : Nat) (owner : RegistrationNativeBeaconFrontend.Owner source) (value : Value)
    (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState) (reply : Value)
    (prior : NativeDone index owners)
    (called : (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((frontend (E := E) (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected owner value)
        (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.rejected_quiet owner value)).run owners).run environment)).run before)) :
    NativeDone index finalOwners :=
  rejected_done index owner value owners environment ((reply, finalOwners), finalEnv) prior
    (sourceSupport _ _ owners environment before after ((reply, finalOwners), finalEnv) called)

private theorem after_authentication_done (wire : RegistrationNativeWire.Wire) (index target : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (reply : RustM (Option Pqxdh.Bytes))
    (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState) (prior : NativeDone index owners)
    (called : (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication setup wire target owner oneTime authenticated).run owners).run environment)).run before)) :
    NativeDone index finalOwners := by
  change (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire target owner agreed.1).run owners).run agreed.2)).run before) at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨⟨agreed, middleEnv⟩, middle⟩, _agreementCall, continued⟩ := called
  exact afterAgreement_done setup wire index target owner
    (RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame.skeleton <$> agreed) owners middleEnv ((reply, finalOwners), finalEnv) prior
    (sourceSupport _ _ owners middleEnv middle after ((reply, finalOwners), finalEnv) continued)

private theorem choice_done (wire : RegistrationNativeWire.Wire) (index target : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (checked : RustM RegistrationResponseExecutor.ResponseResult) (reply : RustM (Option Pqxdh.Bytes))
    (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState) (prior : NativeDone index owners)
    (guard : index ≠ target ∨ reply ≠ .ok none)
    (called : (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.choice setup wire target owner oneTime checked).run owners).run environment)).run before)) :
    NativeDone index finalOwners := by
  cases checked with
  | fail error =>
    exact model_rejected_done setup ambient selected pairs publicKey challenge candidate root exposed index owner
      (.fail error : RustM (Option Pqxdh.Bytes)) owners finalOwners environment finalEnv before after reply prior called
  | div =>
    exact model_rejected_done setup ambient selected pairs publicKey challenge candidate root exposed index owner
      (.div : RustM (Option Pqxdh.Bytes)) owners finalOwners environment finalEnv before after reply prior called
  | ok checked => cases checked with
    | Err previous =>
      cases previous with
      | Rejected _ =>
        have reached := sourceSupport _ _ owners environment before after ((reply, finalOwners), finalEnv) called
        rcases guard with different | success
        · exact restored_done index target different owner (.ok none : RustM (Option Pqxdh.Bytes)) owners environment
            ((reply, finalOwners), finalEnv) prior reached
        · simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.restored, RegistrationNativeBeaconFrontend.updatePhase,
            seqRight_eq_bind, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, mem_support_pure_iff] at reached
          exact (success (congrArg (fun result => result.1.1) reached)).elim
      | Aborted _ =>
        exact model_rejected_done setup ambient selected pairs publicKey challenge candidate root exposed index owner
          (.ok none : RustM (Option Pqxdh.Bytes)) owners finalOwners environment finalEnv before after reply prior called
    | Ok authenticated =>
      exact after_authentication_done setup ambient selected pairs publicKey challenge candidate root exposed wire index target owner
        oneTime authenticated reply owners finalOwners environment finalEnv before after prior called

private theorem active_done (wire : RegistrationNativeWire.Wire) (index target : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (reply : RustM (Option Pqxdh.Bytes)) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (prior : NativeDone index owners) (found : owners[target]? = some owner) (sent : owner.phase = .initSent pending oneTime)
    (called : (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active setup wire target owner oneTime pending aborted packet).run owners).run environment)).run before)) :
    NativeDone index finalOwners := by
  have different : index ≠ target := by
    intro same
    subst same
    obtain ⟨earlier, present, terminal⟩ := prior
    have equal : earlier = owner := Option.some.inj (present.symm.trans found)
    subst equal
    rw [sent] at terminal
    exact terminal
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at called
  obtain ⟨⟨⟨⟨checked, checkedOwners⟩, checkedEnv⟩, middle⟩, prepared, continued⟩ := called
  have done := prepare_done setup index target pending aborted packet owners environment ((checked, checkedOwners), checkedEnv) prior
    (sourceSupport _ _ owners environment before middle ((checked, checkedOwners), checkedEnv) prepared)
  exact choice_done setup ambient selected pairs publicKey challenge candidate root exposed wire index target owner oneTime checked reply
    checkedOwners finalOwners checkedEnv finalEnv middle after done (.inl different) continued

private theorem active_consumes (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : Option registration.ResponsePacket)
    (reply : RustM (Option Pqxdh.Bytes)) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (found : owners[index]? = some owner) (success : reply ≠ .ok none)
    (called : (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active setup wire index owner oneTime pending aborted packet).run owners).run environment)).run before)) :
    NativeDone index finalOwners := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at called
  obtain ⟨⟨⟨⟨checked, checkedOwners⟩, checkedEnv⟩, middle⟩, prepared, continued⟩ := called
  have done := prepare_consumes setup index pending aborted packet owners owner found environment ((checked, checkedOwners), checkedEnv)
    (sourceSupport _ _ owners environment before middle ((checked, checkedOwners), checkedEnv) prepared)
  exact choice_done setup ambient selected pairs publicKey challenge candidate root exposed wire index index owner oneTime checked reply
    checkedOwners finalOwners checkedEnv finalEnv middle after done (.inr success) continued

theorem finish_body_done (wire : RegistrationNativeWire.Wire) (index target : Nat) (packet : Option registration.ResponsePacket)
    (reply : RustM (Option Pqxdh.Bytes)) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (prior : NativeDone index owners)
    (called : (((reply, finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire target packet).run owners).run environment)).run before)) :
    NativeDone index finalOwners := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind] at called
  cases found : owners[target]? with
  | none =>
    simp only [found, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at called
    cases called
    exact prior
  | some owner =>
    simp only [found] at called
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control =>
      simp only [phase, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at called
      cases called
      exact prior
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error | div =>
        simp only [phase, aborted, StateT.run_pure, simulateQ_pure, mem_support_pure_iff] at called
        cases called
        exact prior
      | ok control =>
        simp only [phase, aborted] at called
        exact active_done setup ambient selected pairs publicKey challenge candidate root exposed wire index target owner oneTime pending control packet
          reply owners finalOwners environment finalEnv before after prior found phase called

theorem finish_body_consumes (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (application : Pqxdh.Bytes) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (called : (((.ok (some application), finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index packet).run owners).run environment)).run before)) :
    NativeDone index finalOwners := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind] at called
  cases found : owners[index]? with
  | none => simp [found, StateT.run_pure, simulateQ_pure] at called
  | some owner =>
    simp only [found] at called
    cases phase : owner.phase with
    | fresh | freshWithCoins oneTime | established completed | aborted control => simp [phase, StateT.run_pure, simulateQ_pure] at called
    | initSent pending oneTime =>
      cases aborted : pending.aborted_state with
      | fail error | div => simp [phase, aborted, StateT.run_pure, simulateQ_pure] at called
      | ok control =>
        simp only [phase, aborted] at called
        exact active_consumes setup ambient selected pairs publicKey challenge candidate root exposed wire index owner oneTime pending control packet
          (.ok (some application)) owners finalOwners environment finalEnv before after found (fun same => by cases same) called

theorem finish_body_refuses (wire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : Owners) (environment : Env) (prior : NativeDone index owners) :
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish (n := n) (E := E) (KemSK := KemSK)
      setup wire index packet).run owners).run environment = pure ((.ok none, owners), environment) := by
  obtain ⟨owner, found, terminal⟩ := prior
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind, found]
  cases phase : owner.phase <;> simp_all [RegistrationNativeSecretWordLifecycleOwnerPhase.Terminal, StateT.run_pure]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_done' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_done

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_consumes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_consumes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomTags.finish_body_refuses
