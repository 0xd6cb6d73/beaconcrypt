-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCoverReceiptVerify
/-! Original verification follows the SAME actual retained authentication contexts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhKemIndCca
variable {n : Nat} {KemSK E : Type} {source : RegistrationNativeMldsa.Source}
local notation "Receipts" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State
local notation "Context" => RegistrationNativePlatformPublicAdapterArchivalWordReceipts.Context
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)

private def context_verified (crypto : Pqxdh.Crypto) (context : Context) : Prop :=
  PqxdhDeploymentTranscript.acceptedKeys crypto (RegistrationRootInput.candidate context.packet) =
    some (RegistrationRootInput.identity context.authenticated.registration,
      RegistrationRootInput.keys context.authenticated.registration)

private def receipts_verified (crypto : Pqxdh.Crypto) (before : Receipts) : Prop :=
  (∀ context, before.context = some context → context_verified crypto context) ∧
    ∀ binding ∈ before.retained, context_verified crypto binding.context

private def reply_verified (crypto : Pqxdh.Crypto) (query : (WordSpec).Domain) (reply : (WordSpec).Range query) : Prop :=
  match query with
  | .inl (.inr (.authenticate _ packet)) =>
    ∀ events authenticated, reply = .ok (events, .Accepted authenticated) → context_verified crypto ⟨packet, authenticated⟩
  | _ => True

private theorem receipts_verified_clear (crypto : Pqxdh.Crypto) (before : Receipts)
    (prior : receipts_verified crypto before) :
    receipts_verified crypto {before with context := none, pending := none} :=
  ⟨(fun _ impossible => nomatch impossible), prior.2⟩

private theorem receipts_verified_auth (crypto : Pqxdh.Crypto) (before : Receipts)
    (pin : session.ServerAuthenticationPin) (packet : registration.InitPacket)
    (events : List RegistrationAuthenticationFlow.Event) (authenticated : registration.AuthenticatedInit)
    (prior : receipts_verified crypto before) (actual : context_verified crypto ⟨packet, authenticated⟩) :
    receipts_verified crypto (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step
      (n := n) (source := source) (E := E) (KemSK := KemSK)
      (.inl (.inr (.authenticate pin packet))) (.ok (events, .Accepted authenticated)) before) := by
  refine ⟨?_, prior.2⟩
  intro context same
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step, Option.some.injEq] at same
  subst context
  exact actual

private theorem receipts_verified_retain (crypto : Pqxdh.Crypto) (before : Receipts)
    (accepted : agreement.ServerAgreement) (handle : Nat) (prior : receipts_verified crypto before) :
    receipts_verified crypto (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step
      (n := n) (source := source) (E := E) (KemSK := KemSK)
      (.inl (.inr (.retain accepted))) (.ok (some handle)) before) := by
  rcases before with ⟨context, pending, retained⟩
  cases context with
  | none => exact prior
  | some context =>
    cases pending with
    | none => exact prior
    | some root =>
      refine ⟨prior.1, ?_⟩
      intro binding present
      simp only [RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step, List.mem_append,
        List.mem_singleton] at present
      rcases present with old | rfl
      · exact prior.2 binding old
      · exact prior.1 context rfl

private theorem receipts_verified_step (crypto : Pqxdh.Crypto) (before : Receipts)
    (query : (WordSpec).Domain) (reply : (WordSpec).Range query)
    (prior : receipts_verified crypto before) (actual : reply_verified crypto query reply) :
    receipts_verified crypto (RegistrationNativePlatformPublicAdapterArchivalWordReceipts.step query reply before) := by
  cases query with
  | inl ambient =>
    cases ambient with
    | inl native => exact prior
    | inr request =>
      cases request with
      | authenticate pin packet =>
        cases reply with
        | ok value =>
          rcases value with ⟨events, authentication⟩
          cases authentication with
          | Accepted authenticated => exact receipts_verified_auth crypto before pin packet events authenticated prior (actual events authenticated rfl)
          | _ => exact receipts_verified_clear crypto before prior
        | _ => exact receipts_verified_clear crypto before prior
      | retain accepted =>
        cases reply with
        | ok value =>
          cases value with
          | none => exact prior
          | some handle => exact receipts_verified_retain crypto before accepted handle prior
        | _ => exact prior
      | _ => exact prior
  | inr request =>
    cases request with
    | inl kernel => cases kernel <;> exact prior
    | inr hash => exact prior

variable {I : Type} {base : OracleSpec I}
variable {P R Error : Type}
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
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source)
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
variable (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)
local notation "ModelState" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace)
local notation "ModelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
  (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
  selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
attribute [local irreducible] RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service

private theorem model_reply_verified (exposed : Bool) (query : (WordSpec).Domain)
    (before : ModelState) (actual : (WordSpec).Range query × ModelState)
    (called : actual ∈ support ((ModelService exposed query).run before)) :
    reply_verified setup.source.crypto query actual.1 := by
  cases query with
  | inl ambient =>
    cases ambient with
    | inl native => trivial
    | inr request =>
      cases request with
      | authenticate pin packet =>
        rcases actual with ⟨answer, after⟩
        intro events authenticated same
        change answer = .ok (events, .Accepted authenticated) at same
        subst answer
        exact model_authentication_verified configuration created credential selected pairs publicKey challenge candidate
          exposed pin packet before after events authenticated called
      | _ => trivial
  | inr request => trivial

private theorem retained_query_verified (exposed : Bool) (query : (WordSpec).Domain)
    (before : ModelState × Receipts) (actual : (WordSpec).Range query × (ModelState × Receipts))
    (prior : receipts_verified setup.source.crypto before.2)
    (called : actual ∈ support ((RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation
      (ModelService exposed) query).run before)) :
    receipts_verified setup.source.crypto actual.2.2 := by
  simp only [RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation, StateT.run] at called
  obtain ⟨point, supported, rfl⟩ := mem_support_map_peel _ _ called
  exact receipts_verified_step setup.source.crypto before.2 query point.1 prior
    (model_reply_verified configuration created credential selected pairs publicKey challenge candidate exposed query before.1 point supported)

private theorem retained_program_verified (exposed : Bool) {Value : Type}
    (work : OracleComp WordSpec Value) (before : ModelState × Receipts)
    (actual : Value × (ModelState × Receipts)) (prior : receipts_verified setup.source.crypto before.2)
    (called : actual ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (ModelService exposed)) work).run before)) :
    receipts_verified setup.source.crypto actual.2.2 := by
  exact OracleComp.simulateQ_run_preserves_inv_of_query
    (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (ModelService exposed))
    (fun state => receipts_verified setup.source.crypto state.2)
    (by
      intro query current prior reached supported
      exact retained_query_verified configuration created credential selected pairs publicKey challenge candidate
        exposed query current reached prior supported)
    work before prior actual called

/-- The SAME actual retained program preserves original verification of its current and retained contexts. -/
theorem retained_program_verification (exposed : Bool) {Value : Type}
    (work : OracleComp WordSpec Value) (before : ModelState × Receipts) (actual : Value × (ModelState × Receipts))
    (prior : (∀ context, before.2.context = some context →
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
          some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
      ∀ binding ∈ before.2.retained,
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
          some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration))
    (called : actual ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (ModelService exposed)) work).run before)) :
    (∀ context, actual.2.2.context = some context →
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
          some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
      ∀ binding ∈ actual.2.2.retained,
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
          some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration) := by
  exact retained_program_verified configuration created credential selected pairs publicKey challenge candidate exposed work before actual prior called

/-- Empty actual receipts initialize verification internally for the SAME retained adaptive program. -/
theorem retained_cold_verification (exposed : Bool) {Value : Type}
    (work : OracleComp WordSpec Value) (before : ModelState) (actual : Value × (ModelState × Receipts))
    (called : actual ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalWordRetained.implementation (ModelService exposed)) work).run
        (before, ⟨none, none, []⟩))) :
    (∀ context, actual.2.2.context = some context →
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate context.packet) =
          some (RegistrationRootInput.identity context.authenticated.registration, RegistrationRootInput.keys context.authenticated.registration)) ∧
      ∀ binding ∈ actual.2.2.retained,
        PqxdhDeploymentTranscript.acceptedKeys setup.source.crypto (RegistrationRootInput.candidate binding.context.packet) =
          some (RegistrationRootInput.identity binding.context.authenticated.registration, RegistrationRootInput.keys binding.context.authenticated.registration) := by
  exact retained_program_verified configuration created credential selected pairs publicKey challenge candidate exposed work
    (before, ⟨none, none, []⟩) actual ⟨(fun _ impossible => nomatch impossible), (fun _ impossible => nomatch impossible)⟩ called

#guard_full_output_values retained_program_verification includes [retained_program_verified, receipts_verified_step, model_authentication_verified]
#guard_full_output_values retained_cold_verification includes [retained_program_verified, model_authentication_verified]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.retained_program_verification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.retained_program_verification
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.retained_cold_verification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialTagCover.retained_cold_verification
