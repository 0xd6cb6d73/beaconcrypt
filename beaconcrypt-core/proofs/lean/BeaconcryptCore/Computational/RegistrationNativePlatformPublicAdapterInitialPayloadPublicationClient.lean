-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadRecordSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadCtxProvider
/-! The literal current response hash/sign/write continuation is an executable key-free CTX client. Public hashing uses the same component cache, original signing/encoding randomness is forwarded, and every source Rust/P/cache result is retained. This extends the local initial seal comparison through source publication without assuming a whole-callback confidentiality contract. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient
open BeaconcryptCore.Refinement
open CtxRomAuth AdaptiveCtxReceive AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource (platform hash)
variable {P Encoded A : Type}

abbrev PublicationSpec (Encoded : Type) := RegistrationSigningShared.Spec +
  (registration.SignedResponseView →ₒ RustM (core.option.Option Encoded))

def program (completed : RustM RegistrationServerRecordExecutor.Result) :
    OracleComp (PublicationSpec Encoded) (RustM (RegistrationWorldServerPublication.Result Encoded)) :=
  RegistrationNativePlatformBoundPublication.after
    (fun request => (PublicationSpec Encoded).query (.inl request))
    (fun view => (PublicationSpec Encoded).query (.inr view)) completed

noncomputable def liftPlatform (work : StateT P ProbComp A) : StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec) A :=
  fun before => simulateQ PqxdhServerAuthCtxAmbient.coin (work.run before)

noncomputable def compile
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded))) :
    QueryImpl (PublicationSpec Encoded) (StateT P (OracleComp AdaptiveCtxDynamicKnownKeys.Spec))
  | .inl (.hash request) => StateT.lift (PqxdhServerAuthCtxAmbient.hash (RegistrationInputs.hashBytes request))
  | .inl (.sign request _payload _digest) => liftPlatform (sign request)
  | .inr view => liftPlatform (encode view)

noncomputable def source
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded))) :
    QueryImpl (PublicationSpec Encoded) (StateT (P × CtxRO.QueryCache) ProbComp)
  | .inl (.hash request) => hash ((), RegistrationInputs.hashBytes request)
  | .inl (.sign request _payload _digest) => platform (sign request)
  | .inr view => platform (encode view)

private theorem state_map_apply {X Y S : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : X → Y) (work : StateT S m X) (before : S) :
    (f <$> work) before = (fun result => (f result.1, result.2)) <$> work before := StateT.run_map f work before

def project (before : P × SourceState) : P × CtxRO.QueryCache := (before.1, before.2.cache)

noncomputable def evaluated (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded))) :
    QueryImpl (PublicationSpec Encoded) (StateT (P × SourceState) ProbComp) :=
  ((sourceImpl true decode crypto key).mapStateTBase (compile sign encode)).flattenStateT

/-- Actual signing and response-writer work forwards its original randomness while retaining P and every CTX field. -/
theorem platform_source (crypto : Pqxdh.Crypto) (key : CtxKey) (decode : RawDecoder)
    (work : StateT P ProbComp A) (before : P × SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode crypto key) ((liftPlatform work).run before.1)).run before.2 =
      (platform work).run (project before) := by
  change (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
    (simulateQ (sourceImpl true decode crypto key)
      (simulateQ PqxdhServerAuthCtxAmbient.coin (work.run before.1))).run before.2 = _
  rw [RegistrationNativePlatformPublicAdapterInitialPayloadSelectedDecoder.source_coins]
  simp only [platform, project, StateT.run, Functor.map_map]

/-- Every actual public hash/sign/response-writer query has the same Rust result and original source/platform/cache poststate. -/
theorem query_source (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded)))
    (query : (PublicationSpec Encoded).Domain) (before : P × SourceState) :
    Prod.map id project <$> (evaluated sourceCrypto.crypto key decode sign encode query).run before =
      (source sign encode query).run (project before) := by
  cases query with
  | inl request => cases request with
    | hash request =>
      simp [evaluated, compile, source, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
        StateT.run, StateT.mk, StateT.lift, state_map_apply, PqxdhServerAuthCtxAmbient.hash,
        sourceImpl, AdaptiveCtxSharedModes.localImpl, AdaptiveCtxSharedHash.localImpl,
        AdaptiveCtxSharedHash.hashImpl, project,
        RegistrationNativePlatformPublicAdapterInitialPayloadSelectedSource.hash, Prod.map]
    | sign request payload digest =>
      have actual := platform_source sourceCrypto.crypto key decode (sign request) before
      convert actual using 1 <;>
        simp only [evaluated, compile, source, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
          StateT.run, StateT.mk, Functor.map_map, Prod.map, id_eq, project]; rfl
  | inr view =>
    have actual := platform_source sourceCrypto.crypto key decode (encode view) before
    convert actual using 1 <;>
      simp only [evaluated, compile, source, QueryImpl.flattenStateT, QueryImpl.mapStateTBase,
        StateT.run, StateT.mk, Functor.map_map, Prod.map, id_eq, project]; rfl

/-- The entire adaptive publication body retains its actual original source and P/cache projection. -/
theorem program_source (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded)))
    (work : OracleComp (PublicationSpec Encoded) A) (before : P × SourceState) :
    Prod.map id project <$> (simulateQ (evaluated sourceCrypto.crypto key decode sign encode) work).run before =
      (simulateQ (source sign encode) work).run (project before) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ project (query_source sourceCrypto key decode sign encode) work before

/-- Interpreting the free publication client is the literal current source hash/sign/write controller, including all refusal, failure and divergence cases. -/
theorem after_interpret {m : Type → Type} [Monad m] [LawfulMonad m]
    (implementation : QueryImpl (PublicationSpec Encoded) m)
    (completed : RustM RegistrationServerRecordExecutor.Result) :
    simulateQ implementation (program (Encoded := Encoded) completed) =
      RegistrationNativePlatformBoundPublication.after
        (fun query => implementation (.inl query)) (fun view => implementation (.inr view)) completed := by
  cases completed with
  | fail error | div => rfl
  | ok value => cases value with
    | Err previous => rfl
    | Ok pending =>
      unfold program RegistrationNativePlatformBoundPublication.after
        RegistrationNativePlatformServerPublication.continueResult
      rw [RegistrationNativePlatformServerPublication.program_interpret]
      simp only [simulateQ_spec_query]

/-- The same full source publication controller follows the initial seal on the exact reached P/cache state, with no selected-key argument in its program. -/
theorem after_source (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded)))
    (completed : RustM RegistrationServerRecordExecutor.Result) (before : P × SourceState) :
    Prod.map id project <$>
      (simulateQ (evaluated sourceCrypto.crypto key decode sign encode) (program completed)).run before =
      (RegistrationNativePlatformBoundPublication.after
        (fun query => source sign encode (.inl query)) (fun view => source sign encode (.inr view)) completed).run
          (project before) := by
  rw [program_source, after_interpret]

/-- Running the key-free compiled continuation directly in the selected component recovers the literal source publication and its exact reached P/cache poststate. -/
theorem after_compiled (sourceCrypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (key : CtxKey) (decode : RawDecoder)
    (sign : registration.MldsaSigningRequest → StateT P ProbComp RegistrationSigningShared.SignReply)
    (encode : registration.SignedResponseView → StateT P ProbComp (RustM (core.option.Option Encoded)))
    (completed : RustM RegistrationServerRecordExecutor.Result) (before : P × SourceState) :
    (fun result => (result.1.1, result.1.2, result.2.cache)) <$>
      (simulateQ (sourceImpl true decode sourceCrypto.crypto key)
        ((simulateQ (compile sign encode) (program completed)).run before.1)).run before.2 =
      (RegistrationNativePlatformBoundPublication.after
        (fun query => source sign encode (.inl query)) (fun view => source sign encode (.inr view)) completed).run
          (project before) := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  convert after_source sourceCrypto key decode sign encode completed before using 1
  simp only [evaluated, Functor.map_map]
  rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.platform_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.platform_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.program_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_interpret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicationClient.after_compiled
