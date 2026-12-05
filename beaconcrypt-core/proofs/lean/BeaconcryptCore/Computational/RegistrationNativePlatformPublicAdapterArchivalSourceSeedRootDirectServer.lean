-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase
/-! Direct field frames for the changed-root source model. Its root/cache interface cannot alter the actual Native coordinate. Concrete native get/put and Current services keep their literal source semantics; later controller proofs discharge all use of put and known-only installation internally. No invariant is transported by a security distance. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer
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

open RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase (Keeps fields pure_keeps bind_keeps map_keeps program_keeps)

private theorem get_keeps : Keeps (simulateQ service RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.get) := by
  intro before result supported
  change result ∈ support ((service (.inl (.inl .get))).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run] at supported
  rw [mem_support_pure_iff] at supported
  cases supported
  rfl

/-- Concrete get/put modification has the source field frame whenever its literal update retains those fields. -/
theorem modify_keeps (change : RegistrationNativeKemServerState.State n source → RegistrationNativeKemServerState.State n source)
    (kept : ∀ before, clientFields (change before) = clientFields before) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.modify change)) := by
  intro before result supported
  change result ∈ support ((service (.inl (.inl .get))).run before >>= fun current =>
    (service (.inl (.inl (.put (change current.1))))).run current.2) at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.get_run] at supported
  simp only [pure_bind] at supported
  rw [RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.put_run, mem_support_pure_iff] at supported
  cases supported
  exact kept _

private theorem current_keeps (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current query)) := by
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.current, simulateQ_spec_query] using
    RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.current_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query

private theorem kernel_keeps (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel query)) := by
  rcases query with (otherQuery | kemQuery) | request
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.primitive_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer otherQuery
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.kem_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer kemQuery
  · simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel, simulateQ_spec_query] using RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectBase.root_keeps setup actualAmbient selected pairs publicKey challenge candidate root exposed request

private theorem agreement_keeps (query : RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Spec.Domain) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks query)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement, simulateQ_bind]
  refine bind_keeps _ _ ?_ ?_
  · apply modify_keeps
    intro _
    rfl
  intro _
  simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreementCore, QueryImpl.compose,
    QueryImpl.simulateQ_compose] using program_keeps (service ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.kernel)
      (kernel_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer) (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.server checks query)

private theorem begin_keeps (authenticated : registration.AuthenticatedInit) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServer.begin checks authenticated)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.begin, simulateQ_bind]
  apply bind_keeps _ _ (get_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
  intro before
  split
  · exact pure_keeps _
  · simpa only [QueryImpl.simulateQ_compose] using program_keeps
      (service ∘ₛ RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.agreement checks)
      (agreement_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer) _

private theorem finish_keeps (result : RustM RegistrationNativePlatformPublicAdapterArchivalWordAgreement.Frame) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord result)) := by
  cases result with
  | fail error | div => exact pure_keeps _
  | ok frame =>
    cases phase : frame.skeleton with
    | ServerComplete accepted =>
      simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finish, phase] using
          current_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
            representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.retain accepted)
    | _ => simpa only [RegistrationNativePlatformPublicAdapterArchivalWordServer.finishWord,
        RegistrationNativePlatformPublicAdapterArchivalWordServer.finish, phase, simulateQ_pure] using pure_keeps _

private theorem afterAuthentication_keeps (authenticated : registration.AuthenticatedInit) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication checks authenticated)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterAuthentication, simulateQ_bind]
  apply bind_keeps _ _ (get_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
  intro before
  split
  · exact pure_keeps _
  · simp only [simulateQ_bind]
    apply bind_keeps _ _ (current_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer .reserve)
    intro admitted
    split
    · simp only [simulateQ_bind]
      exact bind_keeps _ _ (begin_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer authenticated)
        (finish_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
          representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
    · exact pure_keeps _

private theorem afterPin_keeps (packet : registration.InitPacket) (pin : RustM (core.option.Option session.ServerAuthenticationPin)) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin checks packet pin)) := by
  cases pin with
  | fail error | div => exact pure_keeps _
  | ok optional => cases optional with
    | none => exact pure_keeps _
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.afterPin, simulateQ_bind]
      apply bind_keeps _ _ (current_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
        representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.authenticate pin packet))
      intro checked
      cases checked with
      | fail error | div => exact pure_keeps _
      | ok response =>
        rcases response with ⟨events, decision⟩
        cases decision
        all_goals first
          | exact pure_keeps _
          | exact afterAuthentication_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
              representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _

/-- Complete actual Server Accept preserves the seed table and all role-use bits under arbitrary root replies/cache state and both exposed modes. -/
theorem accept (packet : registration.InitPacket) :
    Keeps (simulateQ service (RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept checks packet)) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordServer.typedAccept,
    RegistrationNativePlatformPublicAdapterArchivalWordServer.accept, simulateQ_bind]
  refine bind_keeps _ _ ?_ ?_
  · apply modify_keeps
    intro _
    rfl
  intro _
  exact bind_keeps _ _ (current_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
    representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer .pin)
    (afterPin_keeps setup selected pairs publicKey challenge candidate root exposed checks wire route
      representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer packet)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer.modify_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer.modify_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer.accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedRootDirectServer.accept
