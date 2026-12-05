-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordRootKey
import BeaconcryptCore.Computational.RegistrationBoundGate
import BeaconcryptCore.Refinement.KeyAgreement
/-! The actual root-resumption boundary can retain a symbolic descriptor and cleared public agreement fields instead of root32 bytes. The private service alone records each real optional root reply. Reference construction does not receive that reply; mathematical interpretation recovers the literal actual Server/Beacon completion or rejection. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference
open BeaconcryptCore.Refinement
open RegistrationNativeSecretWord (Word Key)

structure Server where
  agreement : RegistrationBoundGate.PublicAgreement
  reference : Key

structure Beacon where
  candidate : pqxdh.BeaconRegistrationCandidate
  binding : session.CompletedRegistrationBinding
  applicationCiphertext : Slice U8
  reference : Key

inductive Completion where
  | rejected (aborted : core.option.Option pqxdh.BeaconAborted)
  | server (ready : Server)
  | beacon (ready : Beacon)

abbrev Roots := Key → Array U8 32#usize

def request (pending : agreement.RootKdfPending) : agreement.RootKdfRequest :=
  ⟨KeyAgreement.candidateInput pending.candidate, pqxdh.PQXDH_INFO⟩

def key (pending : agreement.RootKdfPending) (word : Word) : Key :=
  RegistrationNativePlatformPublicAdapterArchivalWordRootKey.key (request pending) word

/-- The reference is formed from the literal reached source getter and its symbolic KEM word, before input clearing. -/
theorem requested (pending : agreement.RootKdfPending) : pending.request = .ok (request pending) := by
  obtain ⟨actual, queried, input, info⟩ := KeyAgreement.root_request_refines pending
  have same : actual = request pending := by cases actual; simp_all only [request]
  exact queried.trans (congrArg RustM.ok same)

def resume (pending : agreement.RootKdfPending) (word : Word) (present : Bool) : Completion :=
  if present then match pending.candidate with
    | .Server candidate binding => .server ⟨⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, binding⟩, key pending word⟩
    | .Beacon candidate binding ciphertext => .beacon
        ⟨{candidate with root_key_input := ⟨Array.repeat 192#usize 0#u8⟩}, binding, ciphertext, key pending word⟩
  else match pending.candidate with
    | .Server _ _ => .rejected .None
    | .Beacon candidate _ _ => .rejected (.Some ⟨candidate.server_binding.identity_key_id⟩)

def interpret (roots : Roots) : Completion → agreement.AgreementEffect
  | .rejected aborted => .Rejected aborted
  | .server ready => .ServerComplete ⟨ready.agreement.pending, ready.agreement.binding, ⟨roots ready.reference⟩⟩
  | .beacon ready => .BeaconComplete ⟨ready.candidate, ready.binding, ⟨roots ready.reference⟩, ready.applicationCiphertext⟩

def record (pending : agreement.RootKdfPending) (word : Word)
    (reply : core.option.Option (Array U8 32#usize)) (roots : Roots) : Roots :=
  match reply with
  | .None => roots
  | .Some root => Function.update roots (key pending word) root

/-- The complete actual successful source resumption clears the original preimage and retains every public Server/Beacon field under private root-reference interpretation. -/
theorem resume_some (pending : agreement.RootKdfPending) (word : Word)
    (reply : Array U8 32#usize) (roots : Roots) :
    pending.resume (.Some reply) = .ok (interpret (record pending word (.Some reply) roots) (resume pending word true)) := by
  rw [KeyAgreement.root_success_refines]
  cases candidate : pending.candidate <;>
    simp only [resume, interpret, record, candidate, ite_true, Function.update_self]

/-- Root refusal remains the literal actual source rejection and stores no fabricated root or successful capability. -/
theorem resume_none (pending : agreement.RootKdfPending) (word : Word) (roots : Roots) :
    pending.resume .None = .ok (interpret (record pending word .None roots) (resume pending word false)) := by
  rw [KeyAgreement.root_failure_refines]
  cases candidate : pending.candidate <;> simp only [resume, interpret, candidate, Bool.false_eq_true, ite_false]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference.requested' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference.requested

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_some

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReference.resume_none
