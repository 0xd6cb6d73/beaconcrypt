-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrenceClientAllowance

/-! Actual supported startup has a real imported Server with empty peer storage and no physical record owners. Cold representation maps those exact empty tables, so its physical sender allowance is zero. The directional Server and Beacon birth banks together contribute at most one. These are internal startup facts for the same packet Ready, rather than assumptions about arbitrary Ready values. -/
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
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I X : Type} {base : OracleSpec I}

private theorem startup_sampled_support (work : ProbComp X) (before : PqxdhRecordLiftWorld.State n)
    (result : X × PqxdhRecordLiftWorld.State n)
    (supported : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run before)) :
    result.1 ∈ support work ∧ result.2.server = before.server ∧ result.2.owners = before.owners := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, bind_pure_comp, support_map] at supported
  obtain ⟨actual, present, rfl⟩ := supported
  exact ⟨interpreted_full_result_support PqxdhRecordLiftWorld.countCoin work before.primitive.1.uniform actual present, rfl, rfl⟩

/-- Mapping the SAME empty peer and owner storage through both cold kernel representations retains zero physical allowance. -/
theorem cold_record_allowance_empty_storage (direction : Direction) (ordinal : Nat)
    (native : RegistrationNativeKemServerState.State n source) (previous : P)
    (owners : native.server.world.world.1.owners = [])
    (peers : ∀ server, native.server.world.world.1.server = some server →
      ∀ keyId, server.records.server.peers keyId = none) :
    recordAllowance direction ordinal
      (cold (KemSK := KemSK) (native, previous)).1.1.server.world.world = 0 := by
  cases present : native.server.world.world.1.server with
  | none =>
    simp [cold, knownNative, knownEnvironment, knownRecord,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldEnvironmentH,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld,
      present, owners, recordAllowance, serverAllowance]
  | some server =>
    have emptyPeers := peers server present
    simp [cold, knownNative, knownEnvironment, knownRecord,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldNativeH,
      RegistrationNativePlatformPublicAdapterLiveFsHandleWord.coldEnvironmentH,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromWorld,
      RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage.fromServer,
      RawCtxGenericRoleStorage.mapServer, RawCtxGenericRoleStorage.fromServer,
      present, owners, recordAllowance, serverAllowance, emptyPeers, peerAllowance]

/-- With actual physical storage allowance zero, the two disjoint directional lifetime banks together contribute at most one. -/
theorem lifetime_allowance_of_zero_physical (direction : Direction) (ordinal selected : Nat)
    (before : State n source P KemSK)
    (zero : recordAllowance direction ordinal before.1.1.server.world.world = 0) :
    lifetimeAllowance direction ordinal selected before ≤ 1 := by
  cases direction with
  | serverToBeacon =>
    simpa [lifetimeAllowance, zero, serverDirectionalRemaining, beaconDirectionCredit] using server_birth_remaining_le_one before
  | beaconToServer =>
    simpa [lifetimeAllowance, zero, serverDirectionalRemaining, beaconDirectionCredit] using beacon_owner_credit_le_one selected before.1.1.beacons

open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperLiftFunction

private def StartupRustFrame {Y : Type} (work : RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp) Y) : Prop :=
  ∀ before result, result ∈ support (work.run.run before) →
    result.2.server = before.server ∧ result.2.owners = before.owners

private theorem startup_lift_rust_frame {Y : Type} (value : RustM Y) :
    StartupRustFrame (n := n) (AdapterRecordRequestMonad.liftRust value) := by
  intro before result supported
  simp only [RustT.run_liftRust, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, rfl⟩

private theorem startup_pure_rust_frame {Y : Type} (value : Y) :
    StartupRustFrame (n := n) (pure value) := startup_lift_rust_frame (.ok value)

private theorem startup_bind_rust_frame {Y Z : Type}
    (work : RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp) Y)
    (next : Y → RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp) Z)
    (head : StartupRustFrame work) (tail : ∀ value, StartupRustFrame (next value)) :
    StartupRustFrame (work >>= next) := by
  intro before result supported
  simp only [RustT.run_bind, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨outcome, reached⟩, queried, continued⟩ := supported
  have first := head before (outcome, reached) queried
  cases outcome with
  | fail error | div =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    subst result
    exact first
  | ok value =>
    have last := tail value reached result continued
    exact ⟨last.1.trans first.1, last.2.trans first.2⟩

private theorem startup_observed_rust_frame {Y : Type} (work : RustT ProbComp Y) :
    StartupRustFrame (n := n) (RegistrationNativePlatformPublicAdapterUniformObserver.observe
      (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n)) work) := by
  intro before result supported
  change result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n)) work.run).run before) at supported
  rw [RegistrationNativePlatformPublicAdapterStartupGeneration.sampled] at supported
  exact (startup_sampled_support work.run before result supported).2

section Actual
variable {R Error : Type}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
noncomputable local instance startupGenerators : AdapterBeaconConstructorRequestMonad.Operations
    (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
  RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)

omit originalGenerators in
private theorem startup_assemble_frame (identifier : U64) (signing : beaconcrypt_crypto.crypto_sign.KeyPair)
    (identity : beaconcrypt_public_wrapper.auth.MldsaIdentity) :
    StartupRustFrame (n := n) (AdapterServerConstructorBody.assemble identifier signing identity) := by
  unfold AdapterServerConstructorBody.assemble
  repeat' (refine startup_bind_rust_frame _ _ (startup_lift_rust_frame _) (fun _ => ?_))
  exact startup_pure_rust_frame _

private theorem startup_constructor_call_frame (generator : rand_core.TryCryptoRng R Error) (identifier : U64) (rng : R) :
    StartupRustFrame (n := n) (beaconcrypt_server_constructor_request.server.Server.try_new_with_rng
      (m := RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) generator identifier .None .None rng) := by
  rw [AdapterServerConstructorBody.honest]
  unfold AdapterServerConstructorBody.source
  refine startup_bind_rust_frame _ _ (startup_observed_rust_frame _) ?_
  rintro ⟨signing, nextRng⟩
  cases signing with
  | Err error => exact startup_pure_rust_frame _
  | Ok signing =>
    refine startup_bind_rust_frame _ _ (startup_observed_rust_frame _) ?_
    rintro ⟨identity, finalRng⟩
    cases identity with
    | Err error => exact startup_pure_rust_frame _
    | Ok identity =>
      exact startup_bind_rust_frame _ _ (startup_assemble_frame identifier signing identity)
        (fun _ => startup_pure_rust_frame _)
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
noncomputable local instance startupCrypto : CryptoOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) :=
  RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)

omit material platform ed originalCrypto originalGenerators [AdapterServerConstructorPrimitive.Standard] in
private theorem startup_auth_pin_call_frame (binding : pqxdh.ServerBinding) (publicKey : Array U8 1952#usize) :
    StartupRustFrame (n := n) (beaconcrypt_public_request.auth.server_pin binding publicKey) := by
  intro before result supported
  rw [AdapterPublicWrapperPin.pin_program] at supported
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
  subst result
  exact ⟨rfl, rfl⟩

omit originalGenerators [AdapterServerConstructorPrimitive.Standard] in
private theorem startup_authentication_pin_frame (previous : P) (self : beaconcrypt_public_wrapper.server.Server) :
    letI : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
    StartupRustFrame (n := n) (beaconcrypt_public_request.server.Server.authentication_pin self) := by
  let : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  unfold beaconcrypt_public_request.server.Server.authentication_pin
  simp only [beaconcrypt_public_request.server.Server.identity_pk,
    beaconcrypt_public_request.server.Server.identity_key_kid,
    beaconcrypt_public_request.server.Server.mldsa_public_key]
  dsimp only [call, LiftFunction.lift, AdapterPublicWrapperLiftFunction.function,
    AdapterPublicWrapperLiftFunction.result, AdapterRecordRequestMonad.liftRust,
    CoreModels.alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  refine startup_bind_rust_frame _ _ ?_ ?_
  · exact startup_bind_rust_frame _ _ (startup_pure_rust_frame _) (fun _ => startup_pure_rust_frame _)
  · intro pk
    refine startup_bind_rust_frame _ _ ?_ ?_
    · exact startup_observed_rust_frame (originalCrypto.edPublicBytes pk)
    · intro publicBytes
      refine startup_bind_rust_frame _ _ ?_ ?_
      · exact startup_bind_rust_frame _ _ (startup_pure_rust_frame _) (fun _ => startup_pure_rust_frame _)
      · intro keyId
        refine startup_bind_rust_frame _ _ ?_ ?_
        · refine startup_bind_rust_frame _ _ (startup_pure_rust_frame _) ?_
          intro identity
          exact startup_observed_rust_frame
            ⟨Prod.fst <$> (originalLocal.auth_MldsaIdentity_public_key identity.mldsa_identity).run.run previous⟩
        · intro publicKey
          exact startup_auth_pin_call_frame ⟨publicBytes, keyId⟩ publicKey

omit originalGenerators [AdapterServerConstructorPrimitive.Standard] in
private theorem startup_finish_empty_storage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (identityIndex : Nat) (identifier : U64)
    (previous : P) (self : beaconcrypt_public_wrapper.server.Server) (rng : R)
    (before : PqxdhRecordLiftWorld.State n)
    (result : Option (AdapterServerConstructorInitialized.Ready n KemSK R source) × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (serverEmpty : before.server = none) (ownersEmpty : before.owners = []) :
    letI : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
    result ∈ support ((AdapterServerConstructorInitialized.finish setup view identityIndex identifier self rng).run before) →
    result.1 = some ready →
    ready.initial.state.server.world.world.1.owners = [] ∧
      ∀ server, ready.initial.state.server.world.world.1.server = some server →
        ∀ keyId, server.records.server.peers keyId = none := by
  let : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  intro supported returned
  simp only [AdapterServerConstructorInitialized.finish, StateT.run, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at supported
  obtain ⟨installed, installedSupport, ⟨outcome, reached⟩, pinnedSupport, rfl⟩ := supported
  simp only [PqxdhRecordLiftWorld.initializeServer, serverEmpty,
    support_pure, Set.mem_singleton_iff] at installedSupport
  subst installed
  have framed := startup_authentication_pin_frame previous self _ (outcome, reached) pinnedSupport
  cases outcome with
  | fail error | div => cases returned
  | ok optional =>
    cases optional with
    | none => cases returned
    | some pin =>
      simp only [Option.some.injEq] at returned
      subst ready
      refine ⟨framed.2.trans ownersEmpty, ?_⟩
      intro server found keyId
      change reached.server = some server at found
      rw [framed.1] at found
      cases Option.some.inj found.symm
      rfl

/-- The SAME actual raw packet Ready has empty physical peer/owner storage, using the original contract-free constructor and pin computations. -/
theorem physical_ready_empty_record_storage (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (result : AdapterServerConstructorRunner.Receipt n KemSK R source × PqxdhRecordLiftWorld.State n)
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (supported : result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng))
    (returned : result.1.ready = some ready) :
    ready.initial.state.server.world.world.1.owners = [] ∧
      ∀ server, ready.initial.state.server.world.world.1.server = some server →
        ∀ keyId, server.records.server.peers keyId = none := by
  let : LocalOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) := RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  let : ChildOperations (RustT (StateT (PqxdhRecordLiftWorld.State n) ProbComp)) := RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  change result ∈ support ((AdapterServerConstructorRunner.run setup view identityIndex identifier generator rng).run
    PqxdhRecordLiftWorld.initial) at supported
  simp only [AdapterServerConstructorRunner.run, StateT.run_bind, mem_support_bind_iff] at supported
  obtain ⟨⟨called, current⟩, generated, continued⟩ := supported
  have framed := startup_constructor_call_frame generator identifier rng PqxdhRecordLiftWorld.initial (called, current) generated
  cases called with
  | fail error | div =>
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
    cases continued
    cases returned
  | ok outcome =>
    rcases outcome with ⟨chosen, nextRng⟩
    cases chosen with
    | Err error =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      cases continued
      cases returned
    | Ok self =>
      simp only [StateT.run_bind, mem_support_bind_iff, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      obtain ⟨⟨actualReady, afterFinish⟩, finished, rfl⟩ := continued
      exact startup_finish_empty_storage setup view identityIndex identifier previous self nextRng current
        (actualReady, afterFinish) ready framed.1 framed.2 finished returned

/-- Literal packet support internally supplies both the complete cold invariant and the SAME directional unit allowance. -/
theorem physical_packet_lifetime_start (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {result // result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      (n := n) setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (rootIndex selected : Nat) (direction : Direction) (ordinal : Nat) :
    LifetimeInvariant rootIndex (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)) ∧
      lifetimeAllowance direction ordinal selected (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)) ≤ 1 := by
  have ⟨owners, peers⟩ := physical_ready_empty_record_storage setup generator view previous identityIndex identifier rng
    packet.val ready packet.property returned
  refine ⟨⟨root_state_cold rootIndex _, atom_session_cold _,
    physical_packet_owner_handles setup generator view previous identityIndex identifier rng packet ready returned⟩, ?_⟩
  exact lifetime_allowance_of_zero_physical direction ordinal selected _
    (cold_record_allowance_empty_storage direction ordinal (RegistrationNativeKemServerState.project ready.initial.state) previous owners peers)

end Actual

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_record_allowance_empty_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_record_allowance_empty_storage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.cold_record_allowance_empty_storage excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lifetime_allowance_of_zero_physical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lifetime_allowance_of_zero_physical

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.lifetime_allowance_of_zero_physical excludes [BeaconcryptCore.Computational.RawCtxSelectedMessageKey.interpret]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_empty_record_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_empty_record_storage

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_empty_record_storage includes [BeaconcryptCore.Refinement.AdapterServerConstructorBody.honest, BeaconcryptCore.Refinement.AdapterPublicWrapperPin.pin_program, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterStartupGeneration.sampled]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_lifetime_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_lifetime_start

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_lifetime_start includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_ready_empty_record_storage, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.root_state_cold, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.atom_session_cold, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.physical_packet_owner_handles]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.startupGenerators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.startupGenerators

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.startupGenerators includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialization.generators]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.startupCrypto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.startupCrypto

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsNonceOccurrence.startupCrypto includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialization.cryptography]
