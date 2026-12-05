-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary

/-! Every actual pool-free current source callback preserves the hidden seed table and role-use bits. The callbacks retain their exact full Client/platform outcomes, including refusal and every dynamic writer result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary (clientFields)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Client" => RegistrationNativeKemServerState.State n source

def Frame (work : StateT Client (StateT P ProbComp) A) : Prop :=
  ∀ before previous result next, (result,next) ∈ support ((work.run before).run previous) → clientFields result.2 = clientFields before

private theorem map_apply {S X Y : Type} {M : Type → Type} [Monad M] [LawfulMonad M]
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

private theorem server (work : StateT (RegistrationServerFrontendCompiler.State n) (StateT P ProbComp) A)
    (safe : RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.Keeps RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.serverFields work) :
    Frame (RegistrationNativePlatformPublicAdapterArchivalKemInterface.server (source := source) work) := by
  intro before previous result next supported
  simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.server, StateT.run, map_apply, support_map] at supported
  obtain ⟨inner,called,same⟩ := supported
  cases same
  exact safe _ _ _ _ called

private theorem lift (work : StateT P ProbComp A) : Frame (StateT.lift work : StateT Client (StateT P ProbComp) A) := by
  intro before previous result next supported
  simp only [StateT.run_lift, bind_pure_comp, StateT.run_map, support_map] at supported
  obtain ⟨inner,_called,same⟩ := supported
  cases same
  rfl

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- All literal current callbacks preserve seeds/use internally, without a caller callback-shape or known-install premise. -/
theorem query (query : (RegistrationNativePlatformPublicAdapterArchivalKemInterface.Current E).Domain) :
    Frame (RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService (n := n) setup wire route created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer query) := by
  cases query with
  | pin => exact server _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.pin _ setup (RegistrationNativeWire.ledgerCodec wire))
  | authenticate pin packet => exact server _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.authenticate _ setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) route source.verify pin packet)
  | reserve => exact lift reserveRegistration
  | retain accepted => exact server _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedServer.retain _ created accepted)
  | build handle application => exact server _ (RegistrationNativePlatformPublicAdapterArchivalSourceSeedSdk.source _ setup
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation erased reservePeer
      (RegistrationNativeMldsa.owned source credential) helper writer handle application)
  | writer request => exact lift (writer request)
  | record query =>
    intro before previous result next supported
    simp only [RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService, StateT.run, map_apply, support_map] at supported
    obtain ⟨inner,called,same⟩ := supported
    cases same
    have kept := RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.record setup wire reserveFrame route query before previous inner.1 inner.2 called
    exact kept

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedCurrent.query
