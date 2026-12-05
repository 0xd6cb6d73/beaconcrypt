-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealStageCompiler
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld
/-! The literal current restricted World effects issue only public coins and hashes to the selected initial component. The same lazy two-chain table and all owner/peer/refusal effects stay in the exact World poststate. This certificate is derived from each actual World body and supplies no root or key independence claim. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface
open RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld (State resolve Unused markUsed installServer installBeacon capability chargeEffect effects)
open RegistrationNativePlatformPublicAdapterInitialPayloadIdealRecordCompiler (Allowed coin_safe compile)
variable {n : Nat} {A : Type}

/-- Actual role-specific hidden installation samples only its original persistent two-chain source coins. -/
theorem resolve_safe (role : Role) (reference : KernelRef n) (before : State n) :
    AllQueriesSatisfy ((resolve role reference).run before) Allowed := by
  cases reference with
  | known kernel => trivial
  | hidden slot =>
    unfold resolve
    exact allQueriesSatisfy_bind (coin_safe _) (fun _ => by trivial)

/-- Occupied or reused Server slots reject before the same source table work; no private initial opening or known-key request is introduced. -/
theorem server_safe (keyId : U64) (identity : PeerBinding) (reference : KernelRef n) (before : State n) :
    AllQueriesSatisfy ((installServer keyId identity reference).run before) Allowed := by
  simp only [installServer, StateT.run]
  cases before.server with
  | none => trivial
  | some server =>
    dsimp only
    split_ifs
    · exact allQueriesSatisfy_bind (resolve_safe .server reference before) (fun _ => by trivial)
    · trivial

/-- The actual pending-phase/role gate precedes its unchanged table resolution and Beacon installation. -/
theorem beacon_safe (owner : Nat) (shell : BeaconShell) (reference : KernelRef n) (before : State n) :
    AllQueriesSatisfy ((installBeacon owner shell reference).run before) Allowed := by
  simp only [installBeacon, StateT.run]
  split_ifs
  · exact allQueriesSatisfy_bind (resolve_safe .beacon reference before) (fun _ => by trivial)
  · trivial

/-- Every literal restricted World capability has the closed public-component request certificate. -/
theorem capability_safe (query : (CapabilitySpec n).Domain) (before : State n) :
    AllQueriesSatisfy ((capability query).run before) Allowed := by
  cases query with
  | installServer keyId identity reference => exact server_safe keyId identity reference before
  | installBeacon owner shell reference => exact beacon_safe owner shell reference before
  | peerPresent keyId | ownerPresent owner | appendOwner key identity phase => trivial
  | advanceOwner owner phase =>
    simp only [capability, StateT.run]
    cases before.owners[owner]? with
    | none => trivial
    | some previous => cases previous with
      | established shell kernel => trivial
      | inactive previous => dsimp only; split_ifs <;> trivial
  | hash bytes =>
    exact allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).mpr trivial) (fun _ => by trivial)

/-- Original World coins, public hash accounting and every refused administrative command preserve the exact internally certified public source tree. -/
theorem effects_safe (query : (EnvEffects n).Domain) (before : State n) :
    AllQueriesSatisfy ((effects query).run before) Allowed := by
  cases query with
  | inl coin => exact allQueriesSatisfy_bind (coin_safe _) (fun _ => by trivial)
  | inr request => exact capability_safe request (chargeEffect (.inr request) before)

noncomputable def publicEffects : QueryImpl (EnvEffects n) (StateT (State n)
    (OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadIdealPublic.Spec)) := fun query before =>
  compile ((effects query).run before) (effects_safe query before)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.resolve_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.resolve_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.server_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.server_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.beacon_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.beacon_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.capability_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.capability_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.effects_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadIdealWorldCompiler.effects_safe
