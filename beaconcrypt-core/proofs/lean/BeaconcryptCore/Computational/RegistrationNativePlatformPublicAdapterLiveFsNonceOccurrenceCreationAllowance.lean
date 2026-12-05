-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceAdministrativeAllowance

/-! Complete actual Create samples its original coins, allocates the real provider handle and appends the original inactive physical owner. That append contributes zero physical sender allowance. The same fresh reached-state rejoin and typed/compiled result preserve the shared lifetime potential without an owner-alignment or caller frame premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction)
open PqxdhKemIndCca
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I A E : Type} {base : OracleSpec I}
variable (direction : Direction) (ordinal : Nat)
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
variable (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
variable (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext)

private theorem create_coins_allowance (work : ProbComp A) (before : State n source P KemSK)
    (result : A × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (simulateQ (fun query => (RegistrationNativeBeaconFrontend.Trusted n KemSK).query (.inl (.inl query))) work)).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    subst result
    exact Nat.le_refl _
  | query_bind query rest ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
    obtain ⟨⟨reply, reached⟩, queried, continued⟩ := supported
    exact (ih reply reached result continued).trans
      (administrative_world_allowance direction ordinal (.inl query) rfl before (reply, reached) queried)

/-- The literal four-stage constructor pays allowance internally, including the actual inactive physical allocation. -/
theorem create_program_allowance (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (owners : RegistrationNativeBeaconFrontend.State source) (before : State n source P KemSK)
    (result : (RustM (Option Nat) × RegistrationNativeBeaconFrontend.State source) × State n source P KemSK)
    (supported : result ∈ support ((simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  simp only [Component.BeaconCreate.program, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨⟨identity, afterIdentity⟩, identitySupported,
    ⟨⟨prekey, afterPrekey⟩, prekeySupported,
    ⟨⟨born, afterBorn⟩, bornSupported,
    ⟨⟨worldOwner, afterWorld⟩, worldSupported, final⟩⟩⟩⟩ := supported
  subst result
  have identityPaid := create_coins_allowance direction ordinal setup checks representation created selected pairs publicKey challenge
    PqxdhJointIdentity.sampleSeed before (identity, afterIdentity) identitySupported
  have prekeyPaid := create_coins_allowance direction ordinal setup checks representation created selected pairs publicKey challenge
    PqxdhJointGapDh.sampleScalar afterIdentity (prekey, afterPrekey) prekeySupported
  have bornFrame := finish_routed_physical_frame setup selected pairs publicKey challenge false (.inr (.inl .create))
    afterPrekey (born, afterBorn) bornSupported
  have bornPaid := record_allowance_frame direction ordinal afterPrekey.1.1.server.world.world afterBorn.1.1.server.world.world
    (congrArg Prod.fst bornFrame) (congrArg Prod.snd bornFrame)
  have worldPaid := administrative_world_allowance direction ordinal (.inr (.appendOwner keyId edPin .fresh)) rfl
    afterBorn (worldOwner, afterWorld) worldSupported
  exact worldPaid.trans (bornPaid.le.trans (prekeyPaid.trans identityPaid))

/-- Complete actual Create commits its returned owner over the SAME reached state at no physical sender-allowance increase. -/
theorem create_allowance (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : State n source P KemSK) (result : RustM (Option Nat) × State n source P KemSK)
    (supported : result ∈ support ((Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge
      edPin mlPin keyId).run before)) :
    recordAllowance direction ordinal result.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.1.1.server.world.world := by
  let body : StateT (RegistrationNativeBeaconFrontend.State source) (StateT Env (ServiceM n source P KemSK))
      (RustM (Option Nat)) := fun owners environment =>
    (fun actual => (actual, environment)) <$> simulateQ
      (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
      (Component.BeaconCreate.program setup edPin mlPin keyId owners)
  have actual : Component.BeaconCreate.create setup checks representation created selected pairs publicKey challenge edPin mlPin keyId =
      beaconWork body := rfl
  have body_run (owners : RegistrationNativeBeaconFrontend.State source) (environment : Env)
      (initial : State n source P KemSK) :
      (((body.run owners).run environment).run initial) =
        (fun actual => ((actual.1, environment), actual.2)) <$>
          (simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
            (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run initial := by
    change ((fun actual => (actual, environment)) <$>
      simulateQ (Component.BeaconCreate.trusted setup checks representation created selected pairs publicKey challenge)
        (Component.BeaconCreate.program setup edPin mlPin keyId owners)).run initial = _
    simp only [StateT.run_map]
  rw [actual, beacon_work_run] at supported
  dsimp only at supported
  rw [body_run] at supported
  simp only [bind_pure_comp, Functor.map_map, support_map] at supported
  obtain ⟨original, originalSupported, rfl⟩ := supported
  exact create_program_allowance direction ordinal setup checks representation created selected pairs publicKey challenge edPin mlPin keyId
    (maskNative before.1.1).beacons ((maskNative before.1.1, before.1.2), before.2) original originalSupported

variable [AdapterSealPrimitive.Operations]
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (exposed : Bool)
variable (world : CellService.World) (stop : Direction → Nat)

private theorem typed_create_allowance (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : List (Option CellService.Handle) × State n source P KemSK)
    (result : RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.create edPin mlPin keyId)) ×
      (List (Option CellService.Handle) × State n source P KemSK))
    (supported : result ∈ support ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before)) :
    recordAllowance direction ordinal result.2.2.1.1.server.world.world ≤
      recordAllowance direction ordinal before.2.1.1.server.world.world := by
  change result ∈ support ((Component.Commands.liftObserved
    (Component.BeaconCreate.create cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
      edPin mlPin keyId)).run before) at supported
  simp only [Component.Commands.lift_observed_run, support_map] at supported
  obtain ⟨actual, entered, rfl⟩ := supported
  exact create_allowance direction ordinal cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs cfg.publicKey cfg.challenge
    edPin mlPin keyId before.2 actual entered

/-- Complete actual typed Create has zero selected sealing queries, retaining all original coin/provider/allocation behavior. -/
theorem compiled_typed_create_selected_seal_zero (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat) :
    ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before))).run counter).IsQueryBoundP
        (fun query => selectedSealQuery query = true) 0 := by
  apply compiled_service_selected_class_bound
  change ((Component.Commands.liftObserved (Component.BeaconCreate.create cfg.setup cfg.checks cfg.representation cfg.created cfg.selected cfg.pairs
    cfg.publicKey cfg.challenge edPin mlPin keyId)).run before).IsQueryBoundP _ _
  simp only [Component.Commands.lift_observed_run, isQueryBoundP_map_iff]
  exact RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class .seal cfg.setup cfg.checks cfg.representation cfg.created cfg.selected
    cfg.pairs cfg.publicKey cfg.challenge edPin mlPin keyId before.2

/-- The SAME actual compiled typed Create preserves the full shared physical/lifetime allowance, without an alignment premise. -/
theorem compiled_typed_create_lifetime_payment (edPin : Array U8 32#usize) (mlPin : Array U8 1952#usize) (keyId : U64)
    (before : List (Option CellService.Handle) × State n source P KemSK) (counter : Nat)
    (result : (RegistrationNativeRawAdapter.TypedSpec.Range (.inr (.create edPin mlPin keyId)) ×
      (List (Option CellService.Handle) × State n source P KemSK)) × Nat)
    (supported : result ∈ support ((simulateQ Known.compiler (simulateQ (evaluateCells cfg.setup.source world stop direction ordinal)
      ((Component.Commands.typedQueries cfg rootIndex exposed (.inr (.create edPin mlPin keyId))).run before))).run counter)) :
    lifetimeAllowance direction ordinal cfg.selected result.1.2.2 ≤ lifetimeAllowance direction ordinal cfg.selected before.2 := by
  have actual := compiled_service_forward_support cfg.setup.source world stop direction ordinal _ counter result supported
  have paid := typed_create_allowance direction ordinal cfg rootIndex exposed edPin mlPin keyId before result.1 actual
  have server := typed_query_server_remaining cfg rootIndex exposed direction (.inr (.create edPin mlPin keyId)) before result.1 actual
  have beacon := typed_query_beacon_remaining cfg rootIndex exposed direction (.inr (.create edPin mlPin keyId)) before result.1 actual
  unfold lifetimeAllowance
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.administrative_world_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.finish_routed_physical_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_allowance

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_allowance includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_program_allowance]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_create_selected_seal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_create_selected_seal_zero

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_create_selected_seal_zero includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_service_selected_class_bound, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxBounds.creation_class]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_create_lifetime_payment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_create_lifetime_payment

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.compiled_typed_create_lifetime_payment includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.create_allowance, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_server_remaining, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.typed_query_beacon_remaining]
