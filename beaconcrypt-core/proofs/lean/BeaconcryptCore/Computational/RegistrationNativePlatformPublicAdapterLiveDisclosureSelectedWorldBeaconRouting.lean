-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
/-! The original Beacon record controller uses the opaque kernel's same established shell, stored AD, sender and attempted-receive count. Inactive phase tags remain literal. A complete owner operational law transports the actual native controller, without fabricating inactive registration fields or recomputing session metadata. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStoredRouting (OwnerOperation)
open PqxdhSecretInputKdf (RootOutput)
abbrev State := Phase × Nat
variable {m : Type → Type} [Monad m] [LawfulMonad m] {A : Type}

private def selected (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : Kernel) (attempts : Nat) :
    RawCtxChainOwner.State Kernel Unit :=
  ⟨kernel, shell.control.server_binding.identity_key_id, PqxdhRefinement.absBytes shell.associatedData, (), attempts⟩

def native (key : RootOutput) (before : State) : PqxdhRecordLiftBeacon.State :=
  ⟨nativePhase key before.1, before.2⟩

noncomputable def handler (operation : OwnerOperation Kernel m) (read : RawCtxReceive.FrameDecoder) :
    QueryImpl RawCtxMixedOwner.SourceSpec (StateT State m) := fun query before =>
  match before.1 with
  | .inactive _ => match query with
      | .inl _ => pure (none, before)
      | .inr _ => pure (.None, (before.1, before.2 + 1))
  | .established shell kernel => do
      let result ← (operation shell.identityKeyId read query).run (selected shell kernel before.2)
      pure (result.1, (.established shell result.2.kernel, result.2.rawAttempts))

variable (key : RootOutput) (primitive : QueryImpl RawCtxMixedOwner.NativeSpec m)
    (operation : OwnerOperation Kernel m)
    (realized : ∀ sender read query (before : RawCtxChainOwner.State Kernel Unit),
      simulateQ primitive ((RawCtxMixedOwner.ownerImpl sender read query).run
        (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key) before)) =
      Prod.map id (RawCtxChainOwner.nativeState (RawCtxSelectedMessageReveals.nativeKernel key)) <$>
        (operation sender read query).run before)
include realized

/-- Every literal inactive phase rejects exactly as the actual native Beacon, while established operations preserve shell, stored AD, raw attempts and the whole native kernel. -/
theorem handler_native (read : RawCtxReceive.FrameDecoder) (query : RawCtxMixedOwner.SourceSpec.Domain) (before : State) :
    simulateQ primitive ((PqxdhRecordLiftBeacon.handler read query).run (native key before)) =
      Prod.map id (native key) <$> ((handler operation read query).run before) := by
  cases phase : before.1 with
  | inactive phase =>
    cases query <;> simp only [StateT.run, PqxdhRecordLiftBeacon.handler, native, nativePhase, phase,
      PqxdhRecordLiftBeacon.rejected, handler, simulateQ_pure, map_pure, Prod.map, id_eq]
  | established shell kernel =>
    simp only [StateT.run, PqxdhRecordLiftBeacon.handler, native, nativePhase, phase,
      handler, bind_pure_comp, simulateQ_map]
    have owner := realized shell.identityKeyId read query (selected shell kernel before.2)
    change simulateQ primitive ((RawCtxMixedOwner.ownerImpl shell.identityKeyId read query).run
      ⟨⟨RawCtxSelectedMessageReveals.nativeKernel key kernel, shell.control.server_binding.identity_key_id,
        PqxdhRefinement.absBytes shell.associatedData, ()⟩, before.2⟩) = _ at owner
    simp only [StateT.run] at owner
    rw [owner]
    simp only [Functor.map_map]
    rfl

/-- Arbitrary adaptive actual Beacon record programs retain the complete minimal phase/kernel/raw state and every primitive poststate under opaque interpretation. -/
theorem program_native (read : RawCtxReceive.FrameDecoder) (work : OracleComp RawCtxMixedOwner.SourceSpec A) (before : State) :
    simulateQ primitive ((simulateQ (PqxdhRecordLiftBeacon.handler read) work).run (native key before)) =
      Prod.map id (native key) <$> ((simulateQ (handler operation read) work).run before) := by
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  apply Eq.symm
  apply map_run_simulateQ_eq_of_query_map_eq _ _ (native key) _ work before
  intro query current
  exact (handler_native key primitive operation realized read query current).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.handler_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.handler_native

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.program_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldBeaconRouting.program_native
