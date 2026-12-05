-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformServerPublication
/-! The complete source response publication controller never inspects its carried ratchet kernel. Replacing that private kernel changes only the successful published kernel; the exact hash/sign/write requests, errors, divergence, rollback and arbitrary effectful interpreter/writer poststates are preserved. This is an operational omission seam for later hidden-chain clients, not a confidentiality theorem. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel
open RegistrationNativePlatformServerPublication
open RegistrationSigningShared (Spec)
open RegistrationWorldServerPublication (Result)
abbrev Kernel := ratchet.concrete.ConcreteRatchetKernel
variable {A B X Encoded : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

def successful (change : A → B) : core.result.Result A pqxdh.ServerState → core.result.Result B pqxdh.ServerState
  | .Ok value => .Ok (change value)
  | .Err previous => .Err previous

def rust (change : A → B) : RustM (core.result.Result A pqxdh.ServerState) → RustM (core.result.Result B pqxdh.ServerState)
  | .ok value => .ok (successful change value)
  | .fail error => .fail error
  | .div => .div

def result (kernel : Kernel) : RustM (Result Encoded) → RustM (Result Encoded) :=
  rust (fun published => { published with kernel := kernel })

/-- Mapping only a successful response preserves every preceding Rust failure and divergence. -/
theorem rust_bind (change : A → B) (action : RustM X) (next : X → RustM (core.result.Result A pqxdh.ServerState)) :
    rust change (do let value ← action; next value) = (do let value ← action; rust change (next value)) := by
  cases action <;> rfl

theorem hash_request (pending : registration.ServerResponseHash) (kernel : Kernel) :
    ({ pending with kernel := kernel } : registration.ServerResponseHash).request = pending.request := rfl

theorem signing_request (pending : registration.ServerResponseSigning) (kernel : Kernel) :
    ({ pending with kernel := kernel } : registration.ServerResponseSigning).request = pending.request := rfl

theorem message (pending : registration.ServerResponseReady) (kernel : Kernel) :
    ({ pending with kernel := kernel } : registration.ServerResponseReady).message = pending.message := rfl

/-- Hash resume retains the exact previous candidate and changes only the carried kernel on success. -/
theorem hash_resume (pending : registration.ServerResponseHash) (kernel : Kernel)
    (digest : core.option.Option (Std.Array U8 64#usize)) :
    ({ pending with kernel := kernel } : registration.ServerResponseHash).resume digest =
      rust (fun next : registration.ServerResponseSigning => { next with kernel := kernel }) (pending.resume digest) := by
  unfold registration.ServerResponseHash.resume
  rw [rust_bind]
  congr 1
  funext previous
  cases digest with
  | none => rfl
  | some bytes =>
    rw [rust_bind]
    rfl

/-- Signature resume retains rejection and checked-length behavior with only the successful carried kernel changed. -/
theorem signing_resume (pending : registration.ServerResponseSigning) (kernel : Kernel)
    (signature : core.option.Option (Slice U8)) :
    ({ pending with kernel := kernel } : registration.ServerResponseSigning).resume signature =
      rust (fun next : registration.ServerResponseReady => { next with kernel := kernel }) (pending.resume signature) := by
  unfold registration.ServerResponseSigning.resume
  rw [rust_bind]
  congr 1
  funext previous
  cases signature with
  | none => rfl
  | some bytes =>
    rw [rust_bind]
    dsimp only
    congr 1
    funext parsed
    cases parsed <;> rfl

/-- Source publication changes only the successful response kernel, preserving all commit and rollback gates. -/
theorem publish (pending : registration.ServerResponseReady) (kernel : Kernel)
    (encoded : core.option.Option Encoded) :
    ({ pending with kernel := kernel } : registration.ServerResponseReady).publish encoded =
      result kernel (pending.publish encoded) := by
  unfold registration.ServerResponseReady.publish result
  rw [rust_bind]
  congr 1
  funext previous
  cases encoded with
  | none => rfl
  | some value =>
    rw [rust_bind]
    congr 1

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.rust_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.hash_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.hash_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.signing_request' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.signing_request
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.message' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.message
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.hash_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.hash_resume
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.signing_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.signing_resume
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.publish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.publish
