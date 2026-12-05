-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationGate
/-! A resumable exact preparation cut for the actual Server frontend. It executes the literal one-use take, pin, length/identifier preflight, occupancy, owned transcript hashing and reservation, then either returns the original result/state or one admitted service descriptor. Key/material lookup, sealing and publication belong to the resumption. This compiler introduces no source or service-secrecy contract. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore
open RegistrationNativePlatformServerFrontendProgram (Spec adHash pin present reserve service)
open RegistrationNativePlatformServerMaterialFrontend (Result)
open RegistrationServerMaterialFrontend (State take token)
open RegistrationServerReferenceRoot (Ready)

inductive Prepared where
  | finished (reply : Result (alloc.vec.Vec U8)) (before : State)
  | demand (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
      (message : RegistrationNativeRelatedFamily.Message) (before : State)

def resume : Prepared → OracleComp Spec (Result (alloc.vec.Vec U8) × State)
  | .finished reply before => pure (reply, before)
  | .demand control initial message before =>
      (fun published => RegistrationNativePlatformServerMaterialFrontend.finish published before) <$>
        service control initial message

def afterResult (control : pqxdh.ServerState) (message : RegistrationNativeRelatedFamily.Message)
    (result : RustM (core.result.Result RegistrationBoundKeySchedule.PublicInitial pqxdh.ServerState))
    (before : State) : OracleComp Spec Prepared :=
  match result with
  | .fail error => pure (.finished (.fail error) before)
  | .div => pure (.finished .div before)
  | .ok (.Err _) => pure (.finished (.ok none) before)
  | .ok (.Ok initial) => do
      let admitted ← reserve
      if admitted then pure (.demand control initial message before)
      else pure (.finished (.ok none) before)

def afterOccupancy (control : pqxdh.ServerState) (lookup : peer.CompletionLookup)
    (message : RegistrationNativeRelatedFamily.Message) (occupied : Bool) (before : State) : OracleComp Spec Prepared :=
  match lookup.resume occupied with
  | .fail error => pure (.finished (.fail error) before)
  | .div => pure (.finished .div before)
  | .ok (.Err _) => pure (.finished (.ok none) before)
  | .ok (.Ok pending) => do
      let hashed ← adHash pending
      afterResult control message
        (RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicInitial <$> hashed) before

def afterPin (control : pqxdh.ServerState) (ready : Ready) (application : Slice U8)
    (current : RustM (core.option.Option session.ServerAuthenticationPin)) (before : State) : OracleComp Spec Prepared :=
  match current with
  | .fail error => pure (.finished (.fail error) before)
  | .div => pure (.finished .div before)
  | .ok .None => pure (.finished (.ok none) before)
  | .ok (.Some pin) => match peer.begin_completion_lookup control pin (token ready) application with
    | .fail error => pure (.finished (.fail error) before)
    | .div => pure (.finished .div before)
    | .ok (.Err _) => pure (.finished (.ok none) before)
    | .ok (.Ok lookup) => match lookup.request with
      | .fail error => pure (.finished (.fail error) before)
      | .div => pure (.finished .div before)
      | .ok keyId => if RegistrationServerSdkSource.preflight application keyId then do
          let occupied ← present keyId
          afterOccupancy control lookup ready.reference occupied before
        else pure (.finished (.ok none) before)

def complete (ready : Ready) (application : Slice U8) (before : State) : OracleComp Spec Prepared := do
  let current ← pin before.pin
  afterPin before.control ready application current before

/-- The option at this normalized frontend is conversion/cancellation; original API default-witness handling remains in its existing caller. -/
def prepare (handle : Nat) (application : Option (Slice U8)) (before : State) : OracleComp Spec Prepared :=
  match take handle before with
  | (none, current) => pure (.finished (.ok none) current)
  | (some ready, current) => match application with
    | none => pure (.finished (.ok none) current)
    | some application => complete ready application current

/-- Resuming a finished preparation returns exactly its original native result and current state. -/
theorem finished_source (reply : Result (alloc.vec.Vec U8)) (before : State) :
    resume (.finished reply before) = pure (reply, before) := rfl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.finished_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore.finished_source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadFrontendPreparationCore
