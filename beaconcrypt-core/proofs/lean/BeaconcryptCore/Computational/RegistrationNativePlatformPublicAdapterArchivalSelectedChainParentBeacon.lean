-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
/-! Every inactive and established Beacon record callback retains the same dynamic attempted-frame journal and native/platform effects under the partial predecessor table. The unavailable chain is only a marker in executable owner state; complete source restoration remains private. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentBeacon
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame (Frames)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentDynamic (nativeBackend)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentFrame (backend program_source parent_commute)
open RawCtxSelectedParentEntry (Entry)
open RawCtxSelectedParentTable (Prior)
open PqxdhSecretInputKdf (RootOutput)
variable {P : Type}

theorem logged_source
    (base : QueryImpl RawCtxMixedOwner.NativeSpec (StateT PqxdhRecordLiftWorld.Primitive (StateT P ProbComp)))
    (prior : Prior) (entry : Entry) (target : RootOutput) (read : RawCtxReceive.FrameDecoder)
    (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.State RawCtxSelectedChain.Kernel)
    (primitive : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (nativeBackend base prior entry target)
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native
            (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)))).run primitive).run previous =
      (fun result => (((result.1.1.1,
        RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native
          (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) result.1.1.2),
          result.1.2), result.2)) <$>
        (((RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler
          (RawCtxChainOwner.ownerImpl
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.calls (backend base) prior entry
              (RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentCalls.response prior entry target)))
          read query).run before).run primitive).run (previous, []) := by
  have framed := program_source (nativeBackend base prior entry target)
    ((PqxdhRecordLiftBeacon.handler read query).run
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.native
        (RawCtxSelectedChain.nativeKernel (RawCtxFreshChainCut.concreteChain target)) before)) primitive previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun action => ((action.run primitive).run (previous, [])))
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler_native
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
      read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using joint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentBeacon.logged_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainParentBeacon.logged_source
