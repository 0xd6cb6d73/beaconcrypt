-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallBeaconFrontendWorld
import BeaconcryptCore.Computational.RegistrationNativeBeaconPrefixSafe
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive
/-! Actual preparation and record source certificates restrict their frontend programs to the already compared World leaves. Complete owner and journal poststates remain part of the source result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (root : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)



omit primitives in
/-- Combining the original safe-prefix and World-only certificates excludes every unsupported frontend leaf. -/
theorem restrict_world_safe {Value : Type}
    (work : OracleComp (RegistrationNativeBeaconFrontend.Trusted n KemSK) Value)
    (quiet : work.AllQueriesSatisfy (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.OnlyWorld (KemSK := KemSK)))
    (safe : work.AllQueriesSatisfy (RegistrationNativeWorldOwnerFrame.Safe (n := n) (KemSK := KemSK))) :
    (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict work quiet).AllQueriesSatisfy FinishWorldAllowed := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
      obtain ⟨headQuiet, tailQuiet⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp quiet
      obtain ⟨headSafe, tailSafe⟩ := (allQueriesSatisfy_query_bind_iff _ _ _).mp safe
      cases query with
      | inl request =>
          change (liftM ((PqxdhRecordLiftInterface.EnvEffects n).query request) >>= fun reply =>
            RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict (next reply) (tailQuiet reply)).AllQueriesSatisfy FinishWorldAllowed
          rw [allQueriesSatisfy_query_bind_iff]
          refine ⟨?_, fun reply => ih reply (tailQuiet reply) (tailSafe reply)⟩
          cases request with
          | inl coin => trivial
          | inr capability => cases capability <;> trivial
      | inr request => exact False.elim headQuiet

/-- A concrete source-certified frontend keeps every returned local field and the complete observed projected state. -/
theorem frontend_source {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (allowed : ∀ owners environment,
      (RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.restrict
        ((work.run owners).run environment) (quiet owners environment)).AllQueriesSatisfy FinishWorldAllowed)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((frontendObservedH work quiet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend work quiet).run owners).run environment)).run
          (projectObserved cfg.setup.source root before) :=
  frontend_world_program_source cfg index root exposed _ (allowed owners environment) before

/-- The existing all-reply safe-prefix certificate discharges the concrete frontend source domain internally. -/
theorem frontend_source_of_safe {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (safe : RegistrationNativeBeaconPrefixSafe.Work work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK) :
    Prod.map id (projectObserved cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((((frontendObservedH work quiet).run owners).run environment).run before) =
      (simulateQ (observedWord cfg index root exposed)
        (((RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.frontend work quiet).run owners).run environment)).run
          (projectObserved cfg.setup.source root before) :=
  frontend_source cfg index root exposed work quiet
    (fun owners environment => restrict_world_safe _ (quiet owners environment) (safe owners environment)) owners environment before

omit primitives in
/-- Any actually World-only frontend retains the complete private reference frame before its local state is committed. -/
theorem frontend_frame {Value : Type}
    (work : RegistrationNativeBeaconFrontend.M n KemSK source RegistrationServerRoleBackend.State Value)
    (quiet : RegistrationNativePlatformPublicAdapterArchivalWordWorldOnly.Quiet work)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : EnvH)
    (before : List (Option Handle) × StateH n source P KemSK)
    (result : ((Value × RegistrationNativeBeaconFrontend.State source) × EnvH) ×
      (List (Option Handle) × StateH n source P KemSK))
    (supported : result ∈ support ((((frontendObservedH work quiet).run owners).run environment).run before)) :
    ReferenceFrame before.2 result.2.2 :=
  frontend_world_program_frame _ before result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.restrict_world_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.restrict_world_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_source_of_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_source_of_safe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.frontend_frame
