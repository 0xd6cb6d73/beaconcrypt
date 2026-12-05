-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorAccept

/-! The original Beacon driver retains its local owners/environment and actual observed lower State. Every concrete classical/provider/word primitive preserves the Server floor, while original journals change only local metadata. New-root observations use the same checked root operation; no caller query restriction, source or frame certificate is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver
open CtxRomAuth AdaptiveCtxReceive PqxdhRecordLiftInterface PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsIdealFloorCore (ServerFloorH)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A B : Type} {base : OracleSpec I}

private theorem interpret_floor {J : Type} {spec : OracleSpec J} (work : OracleComp spec A)
    (impl : QueryImpl spec (ServiceM n source P KemSK))
    (body : ∀ query before, ServerFloorH before.1.1 →
      ∀ result ∈ support ((impl query).run before), ServerFloorH result.2.1.1)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : A × State n source P KemSK)
    (reached : result ∈ support ((simulateQ impl work).run before)) : ServerFloorH result.2.1.1 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      exact ih middle.1 middle.2 (body query before held middle called) result continued

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (exposed : Bool)
variable (owner : RegistrationNativeBeaconFrontend.Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)

/-- The actual Beacon primitive dictionary supplies its complete coin/provider/pure-word preservation internally. -/
theorem kernel_floor (query : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Domain)
    (before : State n source P KemSK) (held : ServerFloorH before.1.1)
    (result : (RegistrationNativePlatformPublicAdapterArchivalWordPrimitives.Spec KemSK).Range query × State n source P KemSK)
    (reached : result ∈ support ((Component.BeaconFinish.beaconKernel setup selected pairs publicKey challenge exposed
      owner oneTime query).run before)) : ServerFloorH result.2.1.1 := by
  rcases query with (query | query) | query
  · exact interpret_floor _ Component.BeaconFinish.beaconCoins
      (fun coin => RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_coins coin)
      before held result reached
  · exact RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem
      setup selected pairs publicKey challenge exposed (.inr query) before held result reached
  · change result ∈ support (pure (.None, before) : OracleComp ServiceSpec _) at reached
    simp only [support_pure, Set.mem_singleton_iff] at reached
    subst result
    exact held

private def Safe (work : Component.InitialOpening.BeaconM n source P KemSK A) : Prop :=
  ∀ owners environment before, ServerFloorH before.2.1.1 →
    ∀ result ∈ support (((work.run owners).run environment).run before), ServerFloorH result.2.2.1.1

private theorem safe_bind (work : Component.InitialOpening.BeaconM n source P KemSK A)
    (next : A → Component.InitialOpening.BeaconM n source P KemSK B)
    (body : Safe work) (tail : ∀ value, Safe (next value)) : Safe (work >>= next) := by
  intro owners environment before held result reached
  simp only [StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  exact tail middle.1.1.1 middle.1.1.2 middle.1.2 middle.2
    (body owners environment before held middle called) result continued

private theorem base_safe
    (work : StateT (List (Option CellService.Handle) × State n source P KemSK) (OracleComp ServiceSpec) A)
    (body : ∀ before, ServerFloorH before.2.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.2.1.1) :
    Safe (Component.BeaconFinish.beaconBase work) := by
  intro owners environment before held result reached
  simp only [Component.BeaconFinish.beaconBase, StateT.run, support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before held actual called

private theorem journal_safe (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Old.Domain) :
    Safe (Component.BeaconFinish.agreementJournal (n := n) (source := source) (P := P) (KemSK := KemSK) query) := by
  intro owners environment before held result reached
  change result ∈ support (pure ((((), owners),
    {environment with requests := environment.requests ++ RegistrationWorldAgreement.recorded query.1}), before) :
      OracleComp ServiceSpec _) at reached
  simp only [support_pure, Set.mem_singleton_iff] at reached
  subst result
  exact held

private theorem observe_floor (work : ServiceM n source P KemSK A)
    (body : ∀ before, ServerFloorH before.1.1 →
      ∀ result ∈ support (work.run before), ServerFloorH result.2.1.1)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : A × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((fun actual => (actual.1, (before.1, actual.2))) <$> work.run before.2)) :
    ServerFloorH result.2.2.1.1 := by
  rw [support_map] at reached
  obtain ⟨actual, called, rfl⟩ := reached
  exact body before.2 held actual called

/-- Every actual Beacon driver query retains the Server floor under its same local and observed state association. -/
theorem driver_floor (rootIndex : Nat)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Domain)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec.Range query ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed
      owner oneTime rootIndex query).run owners).run environment).run before)) : ServerFloorH result.2.2.1.1 := by
  have actual : Safe (n := n) (P := P) (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex query) := by
    rcases query with query | query
    · exact base_safe _ (RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_program setup.hmac rootIndex query)
    · apply safe_bind _ _ (journal_safe query)
      intro _
      apply base_safe
      intro state initial actual ran
      exact observe_floor _ (fun entered held result reached => interpret_floor _ _
        (kernel_floor setup selected pairs publicKey challenge exposed owner oneTime) entered held result reached)
        state initial actual ran
  exact actual owners environment before held result reached

private theorem driver_program (rootIndex : Nat)
    (work : OracleComp RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Spec A) :
    Safe (n := n) (P := P) (simulateQ (Component.BeaconFinish.beaconDriver setup selected pairs publicKey challenge exposed owner oneTime rootIndex) work) := by
  intro owners environment before held result reached
  induction work using OracleComp.inductionOn generalizing owners environment before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      exact held
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, called, continued⟩ := reached
      have actual := driver_floor setup selected pairs publicKey challenge exposed owner oneTime
        rootIndex query owners environment before held middle called
      exact ih middle.1.1.1 middle.1.1.2 middle.1.2 middle.2 actual result continued

/-- The unchanged actual Beacon agreement program supplies every driver preservation fact internally. -/
theorem agreement_floor (rootIndex : Nat) (authenticated : registration.AuthenticatedResponse)
    (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
    (before : List (Option CellService.Handle) × State n source P KemSK) (held : ServerFloorH before.2.1.1)
    (result : ((RustM RegistrationNativePlatformPublicAdapterArchivalRootReferenceDriver.Outcome ×
      RegistrationNativeBeaconFrontend.State source) × Env) × (List (Option CellService.Handle) × State n source P KemSK))
    (reached : result ∈ support ((((Component.BeaconFinish.agreement setup selected pairs publicKey challenge exposed
      owner oneTime rootIndex authenticated).run owners).run environment).run before)) : ServerFloorH result.2.2.1.1 := by
  exact driver_program setup selected pairs publicKey challenge exposed owner oneTime rootIndex
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceEntry.beacon authenticated)
    owners environment before held result reached

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.kernel_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.kernel_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.kernel_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.beacon_coins,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorLeaves.routed_kem]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.driver_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.driver_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.driver_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.kernel_floor,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorDriver.root_program]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.agreement_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.agreement_floor

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.agreement_floor includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorBeaconDriver.driver_floor]
