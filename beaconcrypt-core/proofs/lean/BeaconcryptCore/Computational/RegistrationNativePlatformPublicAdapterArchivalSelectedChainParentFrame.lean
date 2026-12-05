-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCells
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame
/-! The actual attempted-frame journal commutes with private predecessor-table interpretation. Every native KDF charge and complete dynamic platform state is retained; writers still log their attempt on failure. Neither executable journal nor owner operation receives the hidden chain. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames note)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic (nativeBackend)
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
variable {P Value : Type}

noncomputable def backend
    (base : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp))) :
    QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT (P × Frames) ProbComp)) :=
  fun query primitive previous => (fun result => ((result.1.1, result.1.2), (result.2, note query previous.2))) <$>
    ((base query).run primitive).run previous.1

private theorem frame_query (query : RawCtxMixedOwner.NativeSpec.Domain) (past : Frames) :
    (PqxdhDeploymentNative.frameLog query).run past =
      (fun reply => (reply, note query past)) <$> (RawCtxMixedOwner.NativeSpec.query query : OracleComp RawCtxMixedOwner.NativeSpec _) := by
  rcases query with request | (request | (request | (request | frame))) <;>
    simp only [PqxdhDeploymentNative.frameLog, note, StateT.run_lift, bind_pure_comp]
  rfl

theorem program_source
    (base : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp)))
    (work : OracleComp RawCtxMixedOwner.NativeSpec Value)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) (past : Frames) :
    ((simulateQ (backend base) work).run primitive).run (previous, past) =
      (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
        ((simulateQ base ((simulateQ PqxdhDeploymentNative.frameLog work).run past)).run primitive).run previous := by
  induction work using OracleComp.inductionOn generalizing primitive previous past with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, frame_query, bind_map_left, map_bind]
      simp only [backend, StateT.run, bind_map_left]
      exact bind_congr fun result => ih result.1.1 result.1.2 result.2 (note query past)

theorem parent_commute
    (base : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp)))
    (prior : Prior) (entry : Entry) (target : RootOutput) :
    nativeBackend (backend base) prior entry target = backend (nativeBackend base prior entry target) := by
  funext query primitive previous
  cases query with
  | inr query => rfl
  | inl request =>
      simp only [nativeBackend, backend, StateT.run]
      rfl

theorem logged_owner_source {Metadata : Type}
    (base : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp)))
    (prior : Prior) (entry : Entry) (target : RootOutput) (sender : U64) (read : RawCtxReceive.FrameDecoder)
    (work : OracleComp RawCtxMixedOwner.SourceSpec Value)
    (before : RawCtxChainOwner.State RawCtxSelectedChain.Kernel Metadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (nativeBackend base prior entry target)
        (PqxdhDeploymentNative.logged ((simulateQ (RawCtxMixedOwner.ownerImpl sender read) work).run
          (RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1,
        RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.1.2),
          result.1.2), result.2)) <$>
        (((simulateQ (RawCtxChainOwner.ownerImpl
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.calls (backend base) prior entry
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target)) sender read) work).run before).run primitive).run (previous, []) := by
  have framed := program_source (nativeBackend base prior entry target)
    ((simulateQ (RawCtxMixedOwner.ownerImpl sender read) work).run
      (RawCtxChainOwner.nativeState (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun action => ((action.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.program_source
      (backend base) prior entry target sender read work before)
  rw [parent_commute] at joint
  simpa only [StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using joint

theorem logged_server_source {Metadata PeerMetadata : Type}
    (base : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp)))
    (prior : Prior) (entry : Entry) (target : RootOutput)
    (associated : PeerMetadata → Pqxdh.Bytes) (sender : Metadata → U64)
    (route : RawCtxServerRouting.SenderDecoder) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxServerMixed.SourceSpec.Domain)
    (before : RawCtxGenericRoleStorage.ServerState RawCtxSelectedChain.Kernel Metadata PeerMetadata)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (nativeBackend base prior entry target)
        (PqxdhDeploymentNative.logged ((MldsaServerRouting.handler associated sender route read query).run
          (RawCtxGenericRoleStorage.nativeServer
            (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1,
        RawCtxGenericRoleStorage.nativeServer (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.1.2),
          result.1.2), result.2)) <$>
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler
          (RawCtxChainOwner.ownerImpl
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.calls (backend base) prior entry
              (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target)))
          associated sender route read query).run before).run primitive).run (previous, []) := by
  have framed := program_source (nativeBackend base prior entry target)
    ((MldsaServerRouting.handler associated sender route read query).run
      (RawCtxGenericRoleStorage.nativeServer
        (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun action => ((action.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting.handler_native
      (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target))
      (backend (nativeBackend base prior entry target))
      (RawCtxChainOwner.ownerImpl
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.calls (backend base) prior entry
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target)))
      (fun ownerSender ownerRead ownerQuery ownerBefore => by
        have coupled := RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.owner_source
          (backend base) prior entry target ownerSender ownerRead ownerQuery ownerBefore
        rw [parent_commute] at coupled
        exact coupled)
      associated sender route read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using joint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.parent_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.parent_commute

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.logged_owner_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.logged_owner_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.logged_server_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame.logged_server_source
