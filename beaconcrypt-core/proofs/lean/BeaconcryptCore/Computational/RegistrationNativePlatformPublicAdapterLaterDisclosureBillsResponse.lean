-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsFrontend
import BeaconcryptCore.Computational.RegistrationResponseHashBounds
/-! The actual mandatory response frontend issues only its response and AD transcript hashes. Local owner updates, verification and terminal errors add no shared hashes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
attribute [local irreducible] RegistrationResponseExecutor.begin

private theorem pure_apply {S X : Type} {m : Type → Type} [Monad m] (value : X) (state : S) :
    (pure value : StateT S m X) state = pure (value, state) := rfl
private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (observe : X → Y) (work : StateT S m X) (state : S) :
    (observe <$> work) state = Prod.map observe id <$> work state := StateT.run_map observe work state
private theorem bind_apply {S X Y : Type} {m : Type → Type} [Monad m]
    (work : StateT S m X) (next : X → StateT S m Y) (state : S) :
    (work >>= next) state = work state >>= fun result => next result.1 result.2 := rfl
private theorem lift_apply {S X : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (work : m X) (state : S) : (StateT.lift work : StateT S m X) state = (fun value => (value, state)) <$> work := by
  simp only [StateT.lift, bind_pure_comp]

/-- The actual stored-owner response frontend retains the two-hash source-syntax allowance on every response and verification reply. -/
theorem response_frontend_hash (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (pending : registration.BeaconPending) (packet : core.option.Option registration.ResponsePacket)
    (owners : RegistrationNativeBeaconFrontend.State source)
    (environment : RegistrationWorldAgreementCompiler.EnvState RegistrationServerRoleBackend.State) :
    (((simulateQ (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup source)
      (RegistrationResponseExecutor.begin pending packet)).run owners).run environment).IsQueryBoundP
        (TrustedHash (KemSK := KemSK)) 2 := by
  let impl := (RegistrationNativeBeaconFrontend.authentication (n := n) (Auxiliary := RegistrationServerRoleBackend.State) setup source).flattenStateT
  have bounded := (RegistrationResponseHashBounds.begin_hash_bound pending packet).simulateQ_run_of_step
    (impl := impl) (q := TrustedHash (n := n) (KemSK := KemSK))
    (fun query counted state => by
      cases query with
      | hash request =>
        simp only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run,
          RegistrationNativeBeaconFrontend.authentication, RegistrationNativeBeaconFrontend.hash,
          RegistrationNativeBeaconFrontend.effect, bind_apply, pure_apply, lift_apply, map_apply, bind_pure_comp, isQueryBoundP_map_iff]
        rw [isQueryBoundP_query_iff]
        exact fun _ => Nat.le_refl 1
      | mldsa request | ed25519 request => exact False.elim counted)
    (fun query uncounted state => by
      cases query with
      | hash request => exact False.elim (uncounted trivial)
      | mldsa request | ed25519 request =>
        simp only [impl, QueryImpl.flattenStateT, StateT.mk, StateT.run,
          RegistrationNativeBeaconFrontend.authentication, pure_apply, map_pure]
        trivial) (owners, environment)
  dsimp only [impl] at bounded
  rw [OracleComp.simulateQ_flattenStateT_run, bind_pure_comp, isQueryBoundP_map_iff] at bounded
  exact bounded

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.response_frontend_hash' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.response_frontend_hash
