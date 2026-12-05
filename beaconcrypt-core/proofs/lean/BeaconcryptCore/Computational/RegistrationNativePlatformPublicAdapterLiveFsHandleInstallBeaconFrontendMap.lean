-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconInstallLeaves
/-! Restricting a certified World-only frontend preserves pure results and adaptive binding. These structural equations retain local owners and journals when assembling the original opening and installation continuations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
variable {n : Nat} {KemSK E Auxiliary Value Next : Type} {source : RegistrationNativeMldsa.Source}

theorem restrict_frontend_bind
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (next : Value → OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Next)
    (quiet : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)))
    (quietNext : ∀ value, (next value).AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)))
    (quietAll : (work >>= next).AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK))) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (work >>= next) quietAll =
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict work quiet >>= fun value =>
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (next value) (quietNext value)) := by
  induction work using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind query continuation ih =>
    cases query with
    | inl worldQuery =>
      change (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query worldQuery) >>= fun reply =>
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (continuation reply >>= next) _) =
        ((liftM ((PqxdhRecordLiftInterface.EnvEffects n).query worldQuery) >>= fun reply =>
          RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (continuation reply) _) >>= fun value =>
            RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (next value) (quietNext value))
      rw [bind_assoc]
      exact bind_congr fun reply => ih reply _ _
    | inr kemQuery => exact False.elim (((allQueriesSatisfy_query_bind_iff _ _ _).mp quiet).1)

theorem frontend_bind
    (work : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)
    (next : Value → RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Next)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (quietNext : ∀ value, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (next value))
    (quietAll : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (work >>= next)) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) (work >>= next) quietAll =
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend work quiet >>= fun value =>
        RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (next value) (quietNext value)) := by
  funext owners environment
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend, StateT.run_bind]
  rw [restrict_frontend_bind _ _ (quiet owners environment)
    (fun result => quietNext result.1.1 result.1.2 result.2)]
  simp only [simulateQ_bind]
  rfl

theorem frontend_pure (value : Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet
      (pure value : RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary Value)) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) (pure value) quiet = pure value := by
  funext owners environment
  rfl

/-- Every adaptive source record program is the same original World-only frontend simulation. -/
theorem frontend_simulate {J : Type} (spec : OracleSpec J)
    (handler : QueryImpl spec (RegistrationNativeBeaconFrontend.M n KemSK source Auxiliary))
    (quiet : ∀ query, RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (handler query))
    (work : OracleComp spec Value)
    (quietAll : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet (simulateQ handler work)) :
    RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend (E := E) (simulateQ handler work) quietAll =
      simulateQ (fun query => RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend
        (handler query) (quiet query)) work := by
  induction work using OracleComp.inductionOn with
  | pure value => exact frontend_pure value quietAll
  | query_bind query next ih =>
    have unfolded : simulateQ handler (liftM (spec.query query) >>= next) =
        (handler query >>= fun reply => simulateQ handler (next reply)) := by
      rw [simulateQ_bind, simulateQ_spec_query]
    generalize actual : simulateQ handler (liftM (spec.query query) >>= next) = action at quietAll ⊢
    rw [actual] at unfolded
    cases unfolded
    rw [frontend_bind _ _ (quiet query)
      (fun reply => RegistrationNativePlatformPublicAdapterArchivalWordWorldFacts.simulate_quiet spec handler quiet (next reply))]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun reply => ih reply _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.restrict_frontend_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.restrict_frontend_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_bind
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_pure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_simulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_simulate
