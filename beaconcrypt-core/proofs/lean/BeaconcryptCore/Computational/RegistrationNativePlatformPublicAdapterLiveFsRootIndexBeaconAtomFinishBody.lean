-- SPDX-License-Identifier: 0BSD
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
/-! The complete Beacon Finish body authenticates the supplied response and retains the same-run selected atom root read. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish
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

theorem after_authentication_read (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (authenticated : registration.AuthenticatedResponse) (handle : owner.kemHandle = selected)
    (target : PqxdhPhase2InputBytes.ciphertext authenticated.packet.public.kem_cipher_text = challenge)
    (application : Pqxdh.Bytes) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (called : (((.ok (some application), finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.afterAuthentication setup wire index owner oneTime authenticated).run owners).run environment)).run before)) :
    ∃ read ∈ after.1.2.2.drop before.1.2.2.length, read.word = .atom ∧ ∃ value, read.reply = .Some value := by
  change (((.ok (some application), finalOwners), finalEnv), after) ∈ support ((simulateQ modelService (do
    let agreed ← (simulateQ (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeAgreement.agreement setup owner oneTime)
      (RegistrationNativePlatformPublicAdapterArchivalWordEntry.beacon authenticated)).run environment
    ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.word setup wire index owner agreed.1).run owners).run agreed.2)).run before) at called
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
  obtain ⟨⟨⟨agreed, middleEnv⟩, middle⟩, agreementCall, continued⟩ := called
  obtain ⟨completed, word, same⟩ := continuation_completed setup ambient selected pairs publicKey challenge candidate root exposed wire index owner
    agreed application owners finalOwners middleEnv finalEnv middle after continued
  cases same
  obtain ⟨read, readPresent, readWord, readReply⟩ := entry_read setup ambient selected pairs publicKey challenge candidate root exposed owner oneTime
    authenticated handle target completed word environment middleEnv before middle pair present agreementCall
  have framed := frontend_frame setup ambient selected pairs publicKey challenge candidate root exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.afterAgreement setup wire index owner (.ok (.BeaconComplete completed)))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconContinuation.quiet setup wire index owner _)
    owners middleEnv middle after (((.ok (some application), finalOwners), finalEnv)) continued
  exact ⟨read, by simpa only [framed.1] using readPresent, readWord, completed.root.bytes, readReply⟩

theorem active_read (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (pending : registration.BeaconPending) (aborted : pqxdh.BeaconAborted) (packet : registration.ResponsePacket)
    (handle : owner.kemHandle = selected) (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge)
    (application : Pqxdh.Bytes) (owners finalOwners : Owners) (environment finalEnv : Env) (before after : ModelState)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (called : (((.ok (some application), finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active setup wire index owner oneTime pending aborted (some packet)).run owners).run environment)).run before)) :
    ∃ read ∈ after.1.2.2.drop before.1.2.2.length, read.word = .atom ∧ ∃ value, read.reply = .Some value := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.active,
    StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at called
  obtain ⟨⟨⟨⟨checked, checkedOwners⟩, checkedEnv⟩, middle⟩, prepared, continued⟩ := called
  have shape := prepare_shape setup ambient selected pairs publicKey challenge candidate root exposed index pending aborted (some packet)
    owners environment before middle ((checked, checkedOwners), checkedEnv) prepared
  have framed := frontend_frame setup ambient selected pairs publicKey challenge candidate root exposed
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prepare setup index pending aborted (some packet))
    (RegistrationNativePlatformPublicAdapterArchivalWordBeaconPrefix.prefix_quiet setup index pending aborted (some packet))
    owners environment before middle ((checked, checkedOwners), checkedEnv) prepared
  rcases shape with rejected | accepted
  · dsimp only at rejected
    rcases rejected with rejected | rejected
    · rw [rejected] at continued
      have same := restored_result setup ambient selected pairs publicKey challenge candidate root exposed index owner
        (.ok none : RustM (Option Pqxdh.Bytes)) checkedOwners checkedEnv middle after _ continued
      cases same
    · rw [rejected] at continued
      have same := rejected_result setup ambient selected pairs publicKey challenge candidate root exposed owner
        (.ok none : RustM (Option Pqxdh.Bytes)) checkedOwners checkedEnv middle after _ continued
      cases same
  · obtain ⟨supplied, authenticated, offered, packetEq, _metadata, accepted⟩ := accepted
    have suppliedEq : supplied = packet := (Option.some.inj offered).symm
    have authPacket : authenticated.packet = packet := packetEq.trans suppliedEq
    dsimp only at accepted
    rw [accepted] at continued
    have row : middle.1.2.1.1.keys[selected]? = some pair := by rw [framed.2]; exact present
    have read := after_authentication_read setup ambient selected pairs publicKey challenge candidate root exposed wire index owner oneTime
      authenticated handle (by simpa only [authPacket] using target) application checkedOwners finalOwners checkedEnv finalEnv middle after pair row continued
    simpa only [framed.1] using read

theorem body_read (wire : RegistrationNativeWire.Wire) (index : Nat)
    (owner : RegistrationNativeBeaconFrontend.Owner source) (packet : registration.ResponsePacket)
    (owners finalOwners : Owners) (found : owners[index]? = some owner)
    (handle : owner.kemHandle = selected) (target : PqxdhPhase2InputBytes.ciphertext packet.public.kem_cipher_text = challenge)
    (application : Pqxdh.Bytes) (environment finalEnv : Env) (before after : ModelState)
    (pair : MlKem768PublicKey × KemSK) (present : before.1.2.1.1.keys[selected]? = some pair)
    (called : (((.ok (some application), finalOwners), finalEnv), after) ∈ support ((simulateQ modelService
      (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup wire index (some packet)).run owners).run environment)).run before)) :
    ∃ read ∈ after.1.2.2.drop before.1.2.2.length, read.word = .atom ∧ ∃ value, read.reply = .Some value := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish,
    StateT.run_bind, StateT.run_get, pure_bind, found] at called
  cases phase : owner.phase with
  | fresh | freshWithCoins oneTime | established completed | aborted control =>
    simp [phase, StateT.run_pure, simulateQ_pure] at called
  | initSent pending oneTime =>
    cases aborted : pending.aborted_state with
    | fail error | div => simp [phase, aborted, StateT.run_pure, simulateQ_pure] at called
    | ok control =>
      simp only [phase, aborted] at called
      exact active_read setup ambient selected pairs publicKey challenge candidate root exposed wire index owner oneTime pending control packet
        handle target application owners finalOwners environment finalEnv before after pair present called

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.after_authentication_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.after_authentication_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.active_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.active_read

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.body_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexBeaconAtomFinish.body_read
