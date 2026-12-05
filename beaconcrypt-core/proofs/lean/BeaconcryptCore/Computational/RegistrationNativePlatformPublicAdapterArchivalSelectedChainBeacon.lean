-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeaconTypes
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame
/-! Kernel-parametric transport of the complete actual Beacon record controller. The opaque-chain specialization retains stored AD, sender, inactive phases and every attempted receive while preserving the original dynamic native/platform effects. No native chain is an executable callback argument. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting (OwnerOperation)
abbrev State (Kernel : Type) := Phase Kernel × Nat
variable {Kernel : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {A : Type}

private def selected (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : Kernel) (attempts : Nat) :
    RawCtxChainOwner.State Kernel Unit :=
  ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), attempts⟩

def native (interpret : Kernel → ConcreteRatchetKernel) (before : State Kernel) : PqxdhRecordLiftBeacon.State :=
  ⟨nativePhase interpret before.1, before.2⟩

noncomputable def handler (operation : OwnerOperation Kernel m) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec (StateT (State Kernel) m) := fun query before =>
  match before.1 with
  | .inactive _ => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, (before.1, before.2 + 1))
  | .established shell kernel => do
      let result ← (operation shell.identityKeyId read query).run (selected shell kernel before.2)
      pure (result.1, (.established shell result.2.kernel, result.2.rawAttempts))

variable (interpret : Kernel → ConcreteRatchetKernel) (primitive : QueryImpl RawCtxMixedOwner.NativeSpec m)
    (operation : OwnerOperation Kernel m)
    (realized : ∀ sender read query (before : RawCtxChainOwner.State Kernel Unit),
      simulateQ primitive ((RawCtxMixedOwner.ownerImpl sender read query).run
        (RawCtxChainOwner.nativeState (interpret) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (interpret)) <$>
        (operation sender read query).run before)
include realized

/-- Every literal inactive phase rejects exactly as the actual native Beacon, while established operations preserve shell, stored AD, raw attempts and the whole native kernel. -/
theorem handler_native (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State Kernel) :
    simulateQ primitive ((PqxdhRecordLiftBeacon.handler read query).run (native interpret before)) =
      Prod.map id (native interpret) <$> ((handler operation read query).run before) := by
  cases phase : before.1 with
  | inactive phase =>
    cases query <;> simp only [StateT.run, PqxdhRecordLiftBeacon.handler, native, nativePhase, phase,
      PqxdhRecordLiftBeacon.rejected, handler, simulateQ_pure, map_pure, Prod.map, id_eq]
  | established shell kernel =>
    simp only [StateT.run, PqxdhRecordLiftBeacon.handler, native, nativePhase, phase,
      handler, bind_pure_comp, simulateQ_map]
    have owner := realized shell.identityKeyId read query (selected shell kernel before.2)
    change simulateQ primitive ((RawCtxMixedOwner.ownerImpl shell.identityKeyId read query).run
      ⟨⟨interpret kernel, shell.control.server_binding.identity_key_id,
        PqxdhRefinement.absBytes shell.associatedData, ()⟩, before.2⟩) = _ at owner
    simp only [StateT.run] at owner
    rw [owner]
    simp only [Functor.map_map]
    rfl

/-- Arbitrary adaptive actual Beacon record programs retain the complete minimal phase/kernel/raw state and every primitive poststate under opaque interpretation. -/
theorem program_native (read : RawCtxReceive.FrameDecoder) (work : OracleComp RawCtxMixedOwner.SourceSpec A) (before : State Kernel) :
    simulateQ primitive ((simulateQ (PqxdhRecordLiftBeacon.handler read) work).run (native interpret before)) =
      Prod.map id (native interpret) <$> ((simulateQ (handler operation read) work).run before) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  apply Eq.symm
  apply map_run_simulateQ_eq_of_query_map_eq _ _ (native interpret) _ work before
  intro query current
  exact (handler_native interpret primitive operation realized read query current).symm

omit realized interpret primitive operation in
/-- The complete actual logged Beacon step is retained jointly with every native counter/CTX cell, failed-writer frame and original dynamic platform poststate. -/
theorem logged_source {I KemSK P E Reader Response : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
    (reserve : Nat → StateT P ProbComp (core.result.Result Unit E)) (target : RatchetChain)
    (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain)
    (before : State RawCtxSelectedChain.Kernel)
    (primitiveState : PqxdhRecordLiftWorld.Primitive) (previous : P) :
    (fun result => ((result.1.1.1, result.1.2), (result.2, result.1.1.2))) <$>
      ((simulateQ (RegistrationNativePlatformOrdinaryWorld.primitives setup codec reserve)
        (PqxdhDeploymentNative.logged ((PqxdhRecordLiftBeacon.handler read query).run
          (native (RawCtxSelectedChain.nativeKernel target) before)))).run primitiveState).run previous =
      (fun result => (((result.1.1.1, native (RawCtxSelectedChain.nativeKernel target) result.1.1.2),
        result.1.2), result.2)) <$>
        (((handler (RawCtxChainOwner.ownerImpl
          (RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.calls
            (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
            (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target)))) read query).run before).run primitiveState).run (previous, []) := by
  have framed := RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.program_source setup codec reserve
    ((PqxdhRecordLiftBeacon.handler read query).run (native (RawCtxSelectedChain.nativeKernel target) before)) primitiveState previous []
  unfold PqxdhDeploymentNative.logged
  rw [← framed]
  have joint := congrArg (fun work => ((work.run primitiveState).run (previous, [])))
    (handler_native (RawCtxSelectedChain.nativeKernel target)
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
      (RawCtxChainOwner.ownerImpl (RegistrationNativePlatformPublicAdapterArchivalSelectedChainDynamic.calls
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
        (RawCtxSourceHkdf.response setup.source.crypto (RawCtxChainSend.nativeRequest target))))
      (RegistrationNativePlatformPublicAdapterArchivalSelectedChainGeneric.owner_step_source setup.source
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.backend setup codec reserve)
        (RegistrationNativePlatformPublicAdapterArchivalSelectedChainFrame.kdf_source setup codec reserve) target)
      read query before)
  simpa only [StateT.run_map, Functor.map_map, Prod.map, id_eq] using joint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.handler_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.program_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.program_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.logged_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.logged_source
