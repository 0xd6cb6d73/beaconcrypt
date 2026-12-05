-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkServer

/-! Actual typed Accept retains the original authentication, repeated replay checks, stateful reservation, nine-step agreement and one-use retention. Every continuation uses its actual reached full state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error : Type}
variable {base : OracleSpec I}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

section AcceptCost
attribute [local irreducible] cfgAt authenticateH

private noncomputable def currentImpl (exposed : Bool) (index : Nat) :
    QueryImpl RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Spec
      (OM (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  let cfg := cfgAt configuration target ready prepared
  acceptHandlerH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge exposed cfg.reserveRegistration index

/-- Actual side work charges authentication or the original registration reservation; getters and tick are pure. -/
def acceptBoundaryCost (caps : RegistrationNativePlatformPublicExternalCaps.Caps) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request → Nat
  | .authenticate _ _ => 320
  | .reserve => caps.registration
  | _ => 0

/-- Authentication, reservation and the literal bounded agreement give a public typed-Accept allowance. -/
def acceptCost (qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  320 + caps.registration + serverCost qKeygen qEncap

variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (registrationBound : ∀ previous,
  (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
include registrationBound

/-- The configured actual boundary is bounded at EVERY full observed state, without an admission promise. -/
theorem accept_boundary_cost
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.Request)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((serverSideH cfg.setup cfg.reserveRegistration query).run before).IsTotalQueryBound (acceptBoundaryCost caps query) := by
  let cfg := cfgAt configuration target ready prepared
  cases query with
  | view =>
    simp only [serverSideH, liftObservedH, getNativeH, StateT.run]
    trivial
  | tick =>
    simp only [serverSideH, liftObservedH, getNativeH, putNativeH, StateT.run]
    trivial
  | pin =>
    simp only [serverSideH, liftObservedH, getNativeH, StateT.run]
    trivial
  | authenticate pin packet =>
    dsimp only [serverSideH]
    exact lift_observed_cost _ 320
      (fun state => authentication_cost cfg.setup.source.crypto source.verify pin packet state) before
  | reserve =>
    dsimp only [serverSideH]
    have reserve : cfg.reserveRegistration = configuration.reserveRegistration := by
      unfold cfg cfgAt RegistrationNativePlatformPublicAdapterLiveFsHandleProvenance.sourceRuntime
      rfl
    rw [reserve]
    exact lift_observed_cost _ caps.registration
      (fun state => platform_work_cost configuration.reserveRegistration caps.registration registrationBound state) before

variable (qKeygen qEncap : Nat)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
include keygenBound encapBound functional
omit registrationBound in
private theorem retained_client_cost (exposed : Bool) (index : Nat)
    (control : pqxdh.ServerState) (status : pqxdh.RegistrationStatus)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((simulateQ (currentImpl configuration target ready prepared exposed index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client control status authenticated))).run before).IsTotalQueryBound
          (serverCost qKeygen qEncap) := by
  have lifted : simulateQ (currentImpl configuration target ready prepared exposed index)
      (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift
        (simulateQ RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated))) =
      let cfg := cfgAt configuration target ready prepared
      simulateQ (serverDriverH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs
        cfg.publicKey cfg.challenge exposed index)
          (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.server control status authenticated) := by
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    congr 1
    funext query state
    simp only [QueryImpl.compose, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.driverLift, simulateQ_spec_query,
      currentImpl, acceptHandlerH]
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.client, simulateQ_bind, StateT.run_bind]
  apply (isTotalQueryBound_bind (n₁ := serverCost qKeygen qEncap) (n₂ := 0) ?_ ?_).mono (by omega)
  · rw [lifted]
    exact server_agreement_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional
      exposed index control status authenticated before
  · intro result
    rcases result with ⟨result, current⟩
    cases result with
    | fail error => trivial
    | div => trivial
    | ok outcome =>
      cases outcome with
      | native frame => trivial
      | completed word completion =>
        cases completion with
        | rejected aborted => trivial
        | beacon completed => trivial
        | server completed =>
          simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.finish,
            simulateQ_spec_query, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.retainLift,
            currentImpl, acceptHandlerH]
          exact lift_observed_cost _ 0 (fun state => retention_cost completed state) current

private theorem current_begin_cost (exposed : Bool) (index : Nat)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((simulateQ (currentImpl configuration target ready prepared exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin authenticated)).run before).IsTotalQueryBound
        (serverCost qKeygen qEncap) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.begin, simulateQ_bind,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, StateT.run_bind]
  rw [← Nat.zero_add (serverCost qKeygen qEncap)]
  apply isTotalQueryBound_bind (n₁ := 0) (n₂ := serverCost qKeygen qEncap)
    (accept_boundary_cost configuration target ready prepared caps registrationBound .view before)
  intro previous
  split_ifs with consumed
  · trivial
  · exact retained_client_cost configuration target ready prepared qKeygen qEncap keygenBound encapBound functional
      exposed index previous.1.control .Fresh authenticated previous.2

private theorem current_after_authentication_cost (exposed : Bool) (index : Nat)
    (authenticated : registration.AuthenticatedInit)
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((simulateQ (currentImpl configuration target ready prepared exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication authenticated)).run before).IsTotalQueryBound
        (caps.registration + serverCost qKeygen qEncap) := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterAuthentication, simulateQ_bind,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, StateT.run_bind]
  rw [← Nat.zero_add (caps.registration + serverCost qKeygen qEncap)]
  apply isTotalQueryBound_bind (n₁ := 0) (n₂ := caps.registration + serverCost qKeygen qEncap)
    (accept_boundary_cost configuration target ready prepared caps registrationBound .view before)
  intro previous
  split_ifs with consumed
  · trivial
  · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    apply isTotalQueryBound_bind (n₁ := caps.registration) (n₂ := serverCost qKeygen qEncap)
      (accept_boundary_cost configuration target ready prepared caps registrationBound .reserve previous.2)
    intro reserved
    cases admitted : reserved.1 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · trivial
    · exact current_begin_cost configuration target ready prepared caps registrationBound qKeygen qEncap
        keygenBound encapBound functional exposed index authenticated reserved.2

private theorem current_after_pin_cost (exposed : Bool) (index : Nat) (packet : registration.InitPacket)
    (pin : RustM (core.option.Option session.ServerAuthenticationPin))
    (before : List (Option CellService.Handle) × StateH n source P KemSK) :
    ((simulateQ (currentImpl configuration target ready prepared exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin packet pin)).run before).IsTotalQueryBound
        (acceptCost qKeygen qEncap caps) := by
  cases pin with
  | fail error => trivial
  | div => trivial
  | ok pin =>
    cases pin with
    | none => trivial
    | some pin =>
      simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.afterPin, simulateQ_bind,
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, StateT.run_bind]
      unfold acceptCost
      rw [Nat.add_assoc]
      apply isTotalQueryBound_bind (n₁ := 320) (n₂ := caps.registration + serverCost qKeygen qEncap)
        (accept_boundary_cost configuration target ready prepared caps registrationBound (.authenticate pin packet) before)
      intro checked
      rcases checked with ⟨checked, current⟩
      cases checked with
      | fail error => trivial
      | div => trivial
      | ok checked =>
        rcases checked with ⟨events, authenticated⟩
        cases authenticated <;> first
          | trivial
          | exact current_after_authentication_cost configuration target ready prepared caps registrationBound
              qKeygen qEncap keygenBound encapBound functional exposed index _ current

/-- The literal typed Accept is bounded for every packet and complete starting state. -/
theorem accept_cost (exposed : Bool) (index : Nat) (packet : registration.InitPacket)
    (before : StateH n source P KemSK) :
    let cfg := cfgAt configuration target ready prepared
    ((acceptH cfg.setup cfg.checks cfg.representation cfg.created.seed cfg.selected cfg.pairs cfg.publicKey
      cfg.challenge exposed cfg.reserveRegistration index packet).run before).IsTotalQueryBound
        (acceptCost qKeygen qEncap caps) := by
  let initial : List (Option CellService.Handle) × StateH n source P KemSK := ([], before)
  have body : ((simulateQ (currentImpl configuration target ready prepared exposed index)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept packet)).run initial).IsTotalQueryBound
        (acceptCost qKeygen qEncap caps) := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.typedAccept,
      simulateQ_bind, RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary,
      simulateQ_spec_query, StateT.run_bind]
    rw [← Nat.zero_add (acceptCost qKeygen qEncap caps)]
    apply isTotalQueryBound_bind (n₁ := 0) (n₂ := acceptCost qKeygen qEncap caps)
      (accept_boundary_cost configuration target ready prepared caps registrationBound .tick initial)
    intro ticked
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.accept, simulateQ_bind,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceCurrent.boundary, simulateQ_spec_query, StateT.run_bind]
    rw [← Nat.zero_add (acceptCost qKeygen qEncap caps)]
    apply isTotalQueryBound_bind (n₁ := 0) (n₂ := acceptCost qKeygen qEncap caps)
      (accept_boundary_cost configuration target ready prepared caps registrationBound .pin ticked.2)
    intro pinned
    exact current_after_pin_cost configuration target ready prepared caps registrationBound qKeygen qEncap
      keygenBound encapBound functional exposed index packet pinned.1 pinned.2
  simpa only [acceptH, runObservedH, acceptObservedH, currentImpl, StateT.run,
    IsTotalQueryBound, isQueryBound_map_iff] using body

end AcceptCost
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.acceptBoundaryCost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.acceptBoundaryCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.acceptCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.acceptCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_boundary_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_boundary_cost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_cost

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.acceptCost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.serverCost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_boundary_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.authentication_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.platform_work_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_cost includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.server_agreement_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.retention_cost,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_boundary_cost]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWork.accept_cost excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderKernel,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.renderNative]
