-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsRetainClientSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsSideSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsCurrent
/-! The complete actual Current controller projects to its original source while deriving the local invariant through each actual boundary prefix. Literal replay, reservation, authentication and parsed-attempt ordering is preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (toObs)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

variable {E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (index : Nat) (pinned : PqxdhSecretInputKdf.RootOutput) (exposed : Bool)
local notation "currentH" => acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index
local notation "retainedH" => currentH ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
local notation "retainedB" => sourceCurrent cfg index pinned exposed ∘ₛ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift

local notation "OState" => List (Option Handle) × StateH n source P KemSK
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent (Boundary boundary begin afterAuthentication afterPin accept typedAccept)
attribute [local irreducible] RegistrationAuthenticationExecutor.begin

private theorem pure_source {Value : Type} (value : Value) (before : OState) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (pure value)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (pure value)).run
        (projectReference cfg.setup.source pinned before) := by
  simp only [simulateQ_pure, StateT.run_pure, map_pure]
  rfl

private theorem boundary_bind_source {Value : Type} (query : Boundary.Domain)
    (next : Boundary.Range query → OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec Value)
    (next_source : ∀ (reply : Boundary.Range query) (reached : OState), InvW cfg.setup.hmac reached.2 →
      Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
        ((simulateQ currentH (next reply)).run reached) =
        (simulateQ (sourceCurrent cfg index pinned exposed) (next reply)).run
          (projectReference cfg.setup.source pinned reached))
    (before : OState) (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (boundary query >>= next)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (boundary query >>= next)).run
        (projectReference cfg.setup.source pinned before) := by
  simp only [simulateQ_bind, StateT.run_bind, map_bind, boundary, simulateQ_spec_query, acceptHandlerH]
  rw [← server_side_source cfg index pinned exposed query before]
  simp only [bind_map_left]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro actual supported
  exact next_source actual.1 actual.2 (server_side_inv cfg.setup cfg.reserveRegistration query before actual prior
    (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported))

/-- The literal second replay check and actual retained client preserve the complete original source execution. -/
theorem current_begin_source (authenticated : registration.AuthenticatedInit) (before : OState)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (begin authenticated)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (begin authenticated)).run
        (projectReference cfg.setup.source pinned before) := by
  unfold begin
  apply boundary_bind_source cfg index pinned exposed .view _ ?_ before prior
  intro view reached reached_inv
  split_ifs
  · exact pure_source cfg index pinned exposed _ reached
  · exact current_client_source cfg index pinned exposed view.control .Fresh authenticated reached reached_inv


/-- The first replay check and actual reservation keep both source replay tests in their original order. -/
theorem current_after_authentication_source (authenticated : registration.AuthenticatedInit) (before : OState)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (afterAuthentication authenticated)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (afterAuthentication authenticated)).run
        (projectReference cfg.setup.source pinned before) := by
  unfold afterAuthentication
  apply boundary_bind_source cfg index pinned exposed .view _ ?_ before prior
  intro view reached reached_inv
  split_ifs
  · exact pure_source cfg index pinned exposed _ reached
  · apply boundary_bind_source cfg index pinned exposed .reserve _ ?_ reached reached_inv
    intro reserved final final_inv
    cases reserved with
    | false => exact pure_source cfg index pinned exposed _ final
    | true => exact current_begin_source cfg index pinned exposed authenticated final final_inv


/-- Actual pin and authentication replies preserve every source failure, rejection and accepted continuation. -/
theorem current_after_pin_source (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin)) (before : OState)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (afterPin packet pin)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (afterPin packet pin)).run
        (projectReference cfg.setup.source pinned before) := by
  cases pin with
  | fail error => exact pure_source cfg index pinned exposed _ before
  | div => exact pure_source cfg index pinned exposed _ before
  | ok optional =>
      cases optional with
      | none => exact pure_source cfg index pinned exposed _ before
      | some pin =>
          unfold afterPin
          apply boundary_bind_source cfg index pinned exposed (.authenticate pin packet) _ ?_ before prior
          intro checked reached reached_inv
          cases checked with
          | fail error => exact pure_source cfg index pinned exposed _ reached
          | div => exact pure_source cfg index pinned exposed _ reached
          | ok pair =>
              rcases pair with ⟨events, authentication⟩
              cases authentication
              case Accepted authenticated =>
                exact current_after_authentication_source cfg index pinned exposed authenticated reached reached_inv
              all_goals exact pure_source cfg index pinned exposed _ reached


/-- The actual pin lookup and complete authentication controller project the original Current Accept. -/
theorem current_accept_source (packet : registration.InitPacket) (before : OState)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (accept packet)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (accept packet)).run
        (projectReference cfg.setup.source pinned before) := by
  unfold accept
  apply boundary_bind_source cfg index pinned exposed .pin _ ?_ before prior
  intro pin reached reached_inv
  exact current_after_pin_source cfg index pinned exposed packet pin reached reached_inv


/-- Complete typed Current Accept preserves its mandatory tick and every reached source field without a supplied method law. -/
theorem current_typed_accept_source (packet : registration.InitPacket) (before : OState)
    (prior : InvW cfg.setup.hmac before.2) :
    Prod.map id (projectReference cfg.setup.source pinned) <$> simulateQ (cells cfg pinned)
      ((simulateQ currentH (typedAccept packet)).run before) =
      (simulateQ (sourceCurrent cfg index pinned exposed) (typedAccept packet)).run
        (projectReference cfg.setup.source pinned before) := by
  unfold typedAccept
  apply boundary_bind_source cfg index pinned exposed .tick _ ?_ before prior
  intro tick reached reached_inv
  exact current_accept_source cfg index pinned exposed packet reached reached_inv

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_authentication_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_authentication_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_pin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_after_pin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_accept_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_typed_accept_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.current_typed_accept_source
