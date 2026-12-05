-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax
/-! Direct field frames for the changed-root source model. Its root/cache interface cannot alter the actual Native coordinate. Concrete native get/put and Current services keep their literal source semantics; later controller proofs discharge all use of put and known-only installation internally. No invariant is transported by a security distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Native Ambient)
open RegistrationNativePlatformPublicAdapterArchivalWordRootHistory (Spec TraceState)
open RegistrationNativePlatformPublicAdapterArchivalWordRootModel (RootSpec State)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E Cache A B : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

variable (setup : Setup base KemSK)
    (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)
    (candidate : MlKemSharedSecret) (root : QueryImpl RootSpec (StateT Cache ProbComp)) (exposed : Bool)

variable [primitive : AdapterSealPrimitive.Operations]
variable (checks : Checks) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "actualAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer
local notation "service" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup actualAmbient selected pairs publicKey challenge candidate root exposed

open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase (Keeps fields pure_keeps bind_keeps map_keeps)
open RegistrationNativePlatformPublicAdapterArchivalWordAmbient (wordAmbient)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax (Allowed)
private theorem get_keeps : Keeps (simulateQ service RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get) := by
  intro before result supported
  change result ∈ support ((service (.inl (.inl .get))).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run] at supported
  rw [mem_support_pure_iff] at supported
  cases supported
  rfl


private theorem query_keeps (query : (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)).Domain)
    (allowed : Allowed (KemSK := KemSK) query) : Keeps (service query) := by
  rcases query with (nativeQuery | currentQuery) | (((otherQuery | kemQuery) | request) | hmacQuery)
  · cases nativeQuery with
    | world query =>
      apply RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.world_keeps
      cases query <;> exact allowed
    | primitive query =>
      exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.primitive_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query
    | _ => exact False.elim allowed
  · exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.current_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer currentQuery
  · exact False.elim allowed
  · exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.kem_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer kemQuery
  · exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.root_keeps setup actualAmbient selected pairs publicKey challenge candidate root exposed request
  · exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.hmac_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer hmacQuery

theorem program_keeps (work : OracleComp (Spec (n := n) (source := source) (E := E) (KemSK := KemSK)) A)
    (allowed : AllQueriesSatisfy work (Allowed (KemSK := KemSK))) : Keeps (simulateQ service work) := by
  induction work using OracleComp.inductionOn with
  | pure value => exact pure_keeps value
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_keeps _ _ (query_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query
      ((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).1)
      (fun reply => ih reply (((allQueriesSatisfy_query_bind_iff _ _ _).mp allowed).2 reply))

/-- The entire corrected Finish body frames both native fields directly for every owner, local environment and arbitrary changed-root service result. -/
theorem body_keeps (recordWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    Keeps (simulateQ service (((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup recordWire index packet).run owners).run environment)) :=
  program_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _
    (RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectSyntax.finish_safe setup recordWire index packet owners environment)

theorem commit_keeps (body : (A × RegistrationNativeBeaconFrontend.State source) ×
    RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    Keeps (simulateQ service (simulateQ wordAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body))) := by
  intro before result supported
  change result ∈ support ((service (.inl (.inl .get))).run before >>= fun current => do
    let after := {current.1 with
      beacons := body.1.2
      server := {current.1.server with world := RegistrationWorldAgreementCompiler.join body.2 current.1.server.world.world.1}}
    let stored ← (service (.inl (.inl (.put after)))).run current.2
    pure (body.1.1,stored.2)) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run] at supported
  simp only [pure_bind] at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.put_run] at supported
  simp only [pure_bind, mem_support_pure_iff] at supported
  cases supported
  rfl

/-- Literal complete changed-root Beacon Finish preserves the source seed/use fields through native opening, every inner branch and the actual final native commit. -/
theorem finish (recordWire : RegistrationNativeWire.Wire) (index : Nat) (packet : Option registration.ResponsePacket) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFree.finish setup recordWire index packet)) := by
  change Keeps (simulateQ service (do
    let opened ← wordAmbient (.inl .get)
    let body ← ((RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreeFinish.finish setup recordWire index packet).run opened.beacons).run
      (RegistrationWorldAgreementCompiler.erase opened.server.world)
    simulateQ wordAmbient (RegistrationNativePlatformPublicAdapterArchivalWordBeacon.commit body)))
  simp only [simulateQ_bind]
  refine bind_keeps _ _ ?_ ?_
  · simpa only [wordAmbient, RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get, simulateQ_spec_query] using get_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
  · intro opened
    exact bind_keeps _ _ (body_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer recordWire index packet
      opened.beacons (RegistrationWorldAgreementCompiler.erase opened.server.world))
      (commit_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.program_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.program_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.body_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.body_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.commit_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.commit_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBeacon.finish
