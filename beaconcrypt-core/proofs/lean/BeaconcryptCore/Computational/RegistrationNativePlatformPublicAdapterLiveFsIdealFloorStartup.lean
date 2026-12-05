-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret

/-! Actual uniform observation, the original unseeded Ed-then-ML Server constructor and actual pin getter program retain the physical optional Server through every original outcome. The complete physical startup therefore returns an empty Server peer table: its reached pre-initialization Server is internally none, its literal created table is empty, and pin effects retain that installed table. No caller getter, object, source or startup certificate is needed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup
open AdapterPublicWrapperRustT (RustT)
variable {n : Nat} {A B R Error : Type}
local notation "World" => PqxdhRecordLiftWorld.State n
local notation "WorldM" => StateT World ProbComp

private def Keeps (work : WorldM A) : Prop :=
  ∀ before result, result ∈ support (work.run before) → result.2.server = before.server

/-- Actual counted uniform observation retains the same physical optional Server. -/
theorem sampled_frame (work : ProbComp A) (before : World) (result : A × World)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.sampled work).run before)) : result.2.server = before.server := by
  simp only [PqxdhRecordLiftWorld.sampled, StateT.run, mem_support_bind_iff] at reached
  obtain ⟨actual, _, returned⟩ := reached
  simp only [support_pure, Set.mem_singleton_iff] at returned
  subst result
  rfl

/-- Every original probabilistic program observed through the actual startup dictionary retains the optional Server. -/
theorem uniform_frame (work : ProbComp A) (before : World) (result : A × World)
    (reached : result ∈ support ((simulateQ RegistrationNativePlatformPublicAdapterStartupGeneration.uniform work).run before)) :
    result.2.server = before.server := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
      subst result
      rfl
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at reached
      obtain ⟨middle, asked, continued⟩ := reached
      have preserved := sampled_frame _ before middle asked
      exact (ih middle.1 middle.2 result continued).trans preserved

private theorem rust_pure (value : A) : Keeps (Pure.pure value : RustT WorldM A).run := by
  intro before result reached
  simp only [RustT.run_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  rfl

private theorem rust_lift (value : RustM A) : Keeps (AdapterRecordRequestMonad.liftRust value : RustT WorldM A).run := by
  intro before result reached
  simp only [RustT.run_liftRust, StateT.run_pure, support_pure, Set.mem_singleton_iff] at reached
  subst result
  rfl

private theorem rust_bind (work : RustT WorldM A) (next : A → RustT WorldM B)
    (body : Keeps work.run) (tail : ∀ value, Keeps (next value).run) : Keeps (work >>= next).run := by
  intro before result reached
  simp only [RustT.run_bind, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨middle, called, continued⟩ := reached
  have actual := body before middle called
  cases outcome : middle.1 with
  | fail error =>
      simp only [outcome, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact actual
  | div =>
      simp only [outcome, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      exact actual
  | ok value =>
      simp only [outcome] at continued
      exact (tail value middle.2 result continued).trans actual

private theorem observed (work : RustT ProbComp A) :
    Keeps (n := n) (RegistrationNativePlatformPublicAdapterUniformObserver.observe
      (RegistrationNativePlatformPublicAdapterStartupGeneration.uniform (n := n)) work).run := by
  intro before result reached
  exact uniform_frame work.run before result reached

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [primitive : AdapterInitEdPrimitive.Operations] [standard : AdapterServerConstructorPrimitive.Standard]

private theorem assembled (identifier : U64) (signing : beaconcrypt_crypto.crypto_sign.KeyPair)
    (identity : beaconcrypt_public_wrapper.auth.MldsaIdentity) :
    Keeps (AdapterServerConstructorBody.assemble (m := WorldM) identifier signing identity).run := by
  unfold AdapterServerConstructorBody.assemble
  apply rust_bind _ _ (rust_lift _)
  intro bytes
  apply rust_bind _ _ (rust_lift _)
  intro slice
  apply rust_bind _ _ (rust_lift _)
  intro known
  apply rust_bind _ _ (rust_lift _)
  intro secondSlice
  apply rust_bind _ _ (rust_lift _)
  intro consumed
  apply rust_bind _ _ (rust_lift _)
  intro shared
  apply rust_bind _ _ (rust_lift _)
  intro control
  exact rust_pure _

section Constructor
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]

/-- The actual original unseeded constructor preserves the reached physical Server before initialization. -/
theorem constructor_frame (generator : rand_core.TryCryptoRng R Error) (identifier : U64) (rng : R)
    (before : World) (result : RustM (AdapterServerConstructorBody.Outcome R) × World)
    (reached : result ∈ support ((letI : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
      (beaconcrypt_server_constructor_request.server.Server.try_new_with_rng (m := RustT WorldM)
        generator identifier .None .None rng).run).run before)) : result.2.server = before.server := by
  let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  change result ∈ support (((beaconcrypt_server_constructor_request.server.Server.try_new_with_rng (m := RustT WorldM)
    generator identifier .None .None rng).run).run before) at reached
  rw [AdapterServerConstructorBody.honest] at reached
  have safe : Keeps (AdapterServerConstructorBody.source (m := WorldM) generator identifier rng).run := by
    unfold AdapterServerConstructorBody.source
    apply rust_bind _ _ (observed (originalGenerators.edGenerate generator rng))
    rintro ⟨signing, nextRng⟩
    cases signing with
    | Err error => exact rust_pure _
    | Ok signing =>
        apply rust_bind _ _ (observed (originalGenerators.mldsaGenerate generator nextRng))
        rintro ⟨identity, finalRng⟩
        cases identity with
        | Err error => exact rust_pure _
        | Ok identity =>
            apply rust_bind _ _ (assembled identifier signing identity)
            intro self
            exact rust_pure _
  exact safe before result reached

end Constructor

omit standard in
private theorem identity_public (self : beaconcrypt_public_wrapper.server.Server) :
    Keeps (n := n) (beaconcrypt_public_request.server.Server.identity_pk (m := RustT WorldM) self).run := by
  unfold beaconcrypt_public_request.server.Server.identity_pk
  apply rust_bind _ _ (rust_lift _)
  intro identity
  exact rust_lift _

omit standard in
private theorem identity_index (self : beaconcrypt_public_wrapper.server.Server) :
    Keeps (n := n) (beaconcrypt_public_request.server.Server.identity_key_kid (m := RustT WorldM) self).run := by
  unfold beaconcrypt_public_request.server.Server.identity_key_kid
  apply rust_bind _ _ (rust_lift _)
  intro identity
  exact rust_lift _

variable {P : Type} [originalLocal : AdapterPublicWrapperRequestMonad.LocalOperations (RustT (StateT P ProbComp))]

omit standard in
private theorem identity_mldsa (previous : P) (self : beaconcrypt_public_wrapper.server.Server) :
    Keeps (n := n) ((letI : AdapterPublicWrapperRequestMonad.LocalOperations (RustT WorldM) :=
      RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
      beaconcrypt_public_request.server.Server.mldsa_public_key (m := RustT WorldM) self).run) := by
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  unfold beaconcrypt_public_request.server.Server.mldsa_public_key
  apply rust_bind _ _ (rust_lift _)
  intro identity
  exact observed ⟨Prod.fst <$> (originalLocal.auth_MldsaIdentity_public_key identity.mldsa_identity).run.run previous⟩

variable [originalCrypto : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT ProbComp)]

omit standard in
/-- The actual pin getter program retains the physical Server through arbitrary observed getter outcomes. -/
theorem pin_frame (previous : P) (self : beaconcrypt_public_wrapper.server.Server)
    (before : World) (result : RustM (core.option.Option session.ServerAuthenticationPin) × World)
    (reached : result ∈ support ((letI : AdapterPublicWrapperRequestMonad.LocalOperations (RustT WorldM) :=
        RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
      letI : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT WorldM) :=
        RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
      (beaconcrypt_public_request.server.Server.authentication_pin (m := RustT WorldM) self).run).run before)) :
    result.2.server = before.server := by
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  have safe : Keeps (beaconcrypt_public_request.server.Server.authentication_pin (m := RustT WorldM) self).run := by
    unfold beaconcrypt_public_request.server.Server.authentication_pin
    apply rust_bind _ _ (identity_public self)
    intro key
    apply rust_bind _ _ (observed (originalCrypto.edPublicBytes key))
    intro publicBytes
    apply rust_bind _ _ (identity_index self)
    intro identifier
    apply rust_bind _ _ (identity_mldsa previous self)
    intro mldsaPublic
    unfold beaconcrypt_public_request.auth.server_pin
    apply rust_bind _ _ (rust_lift _)
    intro pin
    exact rust_pure _
  exact safe before result reached

variable {I KemSK : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

omit standard originalCrypto in
private theorem install_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (view : AdapterPublicWrapperState.MaterialView source KemSK) (identityIndex : Nat) (identifier : U64)
    (self : beaconcrypt_public_wrapper.server.Server) (before : World) (empty : before.server = none)
    (result : Unit × World)
    (reached : result ∈ support ((PqxdhRecordLiftWorld.initializeServer
      (AdapterServerConstructorInitialized.created setup view identityIndex identifier self)).run before)) :
    ∀ server, result.2.server = some server → ∀ peer, server.records.server.peers peer = none := by
  simp only [PqxdhRecordLiftWorld.initializeServer, empty, StateT.run, support_pure, Set.mem_singleton_iff] at reached
  subst result
  intro server present peer
  cases Option.some.inj present
  rfl

variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]

/-- Every actual physical startup result has an empty Server peer table, including every constructor/pin failure outcome. -/
theorem raw_empty (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (result : AdapterServerConstructorRunner.Receipt n KemSK R source × World)
    (reached : result ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw
      setup generator view previous identityIndex identifier rng)) :
    ∀ server, result.2.server = some server → ∀ peer, server.records.server.peers peer = none := by
  let _ : AdapterPublicWrapperRequestMonad.LocalOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.localOperations (n := n) previous
  let _ : AdapterPublicWrapperRequestMonad.CryptoOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.cryptography (n := n)
  let _ : AdapterBeaconConstructorRequestMonad.Operations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.generators (n := n)
  let _ : AdapterPublicWrapperRequestMonad.ChildOperations (RustT WorldM) :=
    RegistrationNativePlatformPublicAdapterInitialization.children (n := n)
  change result ∈ support ((AdapterServerConstructorRunner.run setup view identityIndex identifier generator rng).run
    PqxdhRecordLiftWorld.initial) at reached
  simp only [AdapterServerConstructorRunner.run, StateT.run_bind, mem_support_bind_iff] at reached
  obtain ⟨called, constructorRun, continued⟩ := reached
  have beforeNone : called.2.server = none := constructor_frame generator identifier rng _ called constructorRun
  cases outcome : called.1 with
  | fail error =>
      simp only [outcome, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      intro server present
      rw [beforeNone] at present
      cases present
  | div =>
      simp only [outcome, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
      subst result
      intro server present
      rw [beforeNone] at present
      cases present
  | ok pair =>
      rcases pair with ⟨constructor, nextRng⟩
      cases constructor with
      | Err error =>
          simp only [outcome, StateT.run_pure, support_pure, Set.mem_singleton_iff] at continued
          subst result
          intro server present
          rw [beforeNone] at present
          cases present
      | Ok self =>
          simp only [outcome, StateT.run_bind, mem_support_bind_iff] at continued
          obtain ⟨finished, finishRun, returned⟩ := continued
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
          subst result
          simp only [AdapterServerConstructorInitialized.finish, StateT.run, mem_support_bind_iff] at finishRun
          obtain ⟨installed, installedRun, pinned, pinnedRun, returned⟩ := finishRun
          simp only [support_pure, Set.mem_singleton_iff] at returned
          subst finished
          have installedEmpty := install_empty setup view identityIndex identifier self called.2 beforeNone installed installedRun
          have retained := pin_frame previous self installed.2 pinned pinnedRun
          intro server present peer
          exact installedEmpty server (by simpa only [retained] using present) peer

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.sampled_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.sampled_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.sampled_frame excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorInterpret.floor_step]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.uniform_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.uniform_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.uniform_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.sampled_frame]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.constructor_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.constructor_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.constructor_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.uniform_frame]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.pin_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.pin_frame

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.pin_frame includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.uniform_frame]


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.raw_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.raw_empty

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.raw_empty includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.constructor_frame,
  BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIdealFloorStartup.pin_frame]
