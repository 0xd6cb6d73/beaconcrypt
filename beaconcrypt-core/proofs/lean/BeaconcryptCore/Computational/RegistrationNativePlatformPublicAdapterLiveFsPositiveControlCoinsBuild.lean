-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlBuildBirth
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSuffixMap
/-! The actual first-record suffix leaves use only their original coin interpreter. These stronger certificates retain every returned value and complete reached state; the world-dependent first-record birth is deliberately outside their scope. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)

/-- Every actual native record primitive retains its original counted coin backend and full World poststate. -/
theorem build_primitive_only (query : RawCtxMixedOwner.NativeSpec.Domain) (state : StateH n source P KemSK) :
    ((primitiveH setup codec query).run state).AllQueriesSatisfy OnlyCoins :=
  world_only _ (fun _ => onlyCoins_map _ _ (coins_only _)) state

/-- Shared hashing and native record operations keep the original cache and native accounting while issuing only coin queries. -/
theorem build_shared_only (query : MldsaSharedNative.Spec.Domain) (state : StateH n source P KemSK) :
    ((sharedH setup codec query).run state).AllQueriesSatisfy OnlyCoins :=
  match query with
  | .inl request => world_only _ (effects_only (.inr (.hash request.2))) state
  | .inr request => build_primitive_only setup codec request state

/-- The unchanged record callback runs its actual shared program and appends its real post-reply marker without a cell query. -/
theorem build_record_callbacks_only (query : RegistrationRecordPrimitives.Spec.Domain) (state : StateH n source P KemSK) :
    ((recordCallbacksH setup codec query).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _
    (fun before => onlyCoins_simulate_run _ (fun request current => build_shared_only setup codec request current) _ before)
    (fun _ => state_bind_only _ _
      (fun before => native_only _ (fun _ => allQueriesSatisfy_pure _ _) before)
      (fun _ _ => allQueriesSatisfy_pure _ _)) state

section Seal
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))

/-- The actual allocation and detached-AEAD handler keeps all refusal and native outcomes with only its original coin queries. -/
theorem build_seal_handler_only (query : (AdapterSealNative.Spec E).Domain) (state : StateH n source P KemSK) :
    ((sealHandlerH setup codec view failure allocation query).run state).AllQueriesSatisfy OnlyCoins :=
  match query with
  | .reserve _ _ => platform_only _ state
  | .aead _ _ _ _ => state_bind_only _ _ (build_primitive_only setup codec _)
      (fun _ _ => allQueriesSatisfy_pure _ _) state

attribute [local irreducible] AdapterSealNative.execute

/-- The unchanged extracted sealing executor runs through the actual certified handler before its original post-reply seal marker. -/
theorem build_sealing_only (request : record_effects.AeadSealRequest) (state : StateH n source P KemSK) :
    ((sealingH setup codec view failure allocation request).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _
    (fun before => onlyCoins_simulate_run _
      (fun query current => build_seal_handler_only setup codec view failure allocation query current) _ before)
    (fun _ => state_bind_only _ _
      (fun before => native_only _ (fun _ => allQueriesSatisfy_pure _ _) before)
      (fun _ _ => allQueriesSatisfy_pure _ _)) state

end Seal

/-- The real commitment callback preserves its actual erased transcript and hash reply without issuing a cell query. -/
theorem build_record_hash_only (erased transcript : commitment.CommitmentTranscript) (state : StateH n source P KemSK) :
    ((recordHashH setup codec erased transcript).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _ (build_record_callbacks_only setup codec _) (fun _ _ => allQueriesSatisfy_pure _ _) state

attribute [local irreducible] AdapterRecordHelperRouting.route AdapterRegistrationWriterRequestExtraction.encodeResponse

private theorem state_map_only {S A B : Type} (f : A → B) (work : StateT S (OracleComp CellSpec) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins) (state : S) :
    ((f <$> work).run state).AllQueriesSatisfy OnlyCoins :=
  (StateT.run_map f work state).symm ▸ onlyCoins_map _ _ (safe state)

/-- The actual extracted record writer retains its reached platform state and original post-reply marker with no cell query. -/
theorem build_write_record_only (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (request : record_effects.RecordWriteRequest) (state : StateH n source P KemSK) :
    ((writeRecordH helper request).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _
    (fun before => state_map_only _ _
      (fun current => onlyCoins_simulate_run _ (fun query reached => platform_only (helper query) reached) _ current) before)
    (fun _ => state_bind_only _ _
      (fun before => native_only _ (fun _ => allQueriesSatisfy_pure _ _) before)
      (fun _ _ => allQueriesSatisfy_pure _ _)) state

/-- Actual signing keeps its shared hash cache, source sampling and appended signing receipt at the full reached state. -/
theorem build_signing_only (credential : RegistrationNativeMldsa.Credential source)
    (query : RegistrationSigningShared.Spec.Domain) (state : StateH n source P KemSK) :
    ((signingH credential query).run state).AllQueriesSatisfy OnlyCoins :=
  match query with
  | .hash request => world_only _ (effects_only (.inr (.hash (RegistrationInputs.hashBytes request)))) state
  | .sign _ _ _ => state_bind_only _ _
      (fun before => world_only _ (sampled_only _) before)
      (fun _ => state_bind_only _ _
        (fun before => native_only _ (fun _ => allQueriesSatisfy_pure _ _) before)
        (fun _ _ => allQueriesSatisfy_pure _ _)) state

/-- Every actual response encoder path retains its configured writer and full platform poststate without a cell query. -/
theorem build_encode_response_only (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (view : registration.SignedResponseView) (state : StateH n source P KemSK) :
    ((encodeResponseH writer view).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_simulate_run _ (fun query before => platform_only (writer query) before) _ state

/-- Typed installation retains its real vacancy test and administrative charge as a complete pure World update. -/
theorem build_install_kernel_only (keyId : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
    (state : StateH n source P KemSK) :
    ((installKernelH keyId binding kernel).run state).AllQueriesSatisfy OnlyCoins :=
  world_only _ (fun _ => allQueriesSatisfy_pure _ _) state

/-- Actual owned-AD hashing uses the original shared cache and exact digest conversion without a cell query. -/
theorem build_ad_hash_only (request : registration.HashRequest) (state : StateH n source P KemSK) :
    ((adHashH request).run state).AllQueriesSatisfy OnlyCoins :=
  state_bind_only _ _ (fun before => world_only _ (effects_only _) before)
    (fun _ _ => allQueriesSatisfy_pure _ _) state

private inductive BuildSuffixQuery where
  | sealed (request : record_effects.AeadSealRequest)
  | hash (request : commitment.CommitmentTranscript)
  | write (request : record_effects.RecordWriteRequest)
  | signing (request : RegistrationSigningShared.Spec.Domain)
  | encode (request : registration.SignedResponseView)
  | install (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
private abbrev BuildSuffixSpec : OracleSpec BuildSuffixQuery
  | .sealed _ => RustM AdapterSealNative.Output
  | .hash _ => RegistrationNativePlatformCommitment.HashReply
  | .write _ => RustM (core.option.Option (Slice U8))
  | .signing request => RegistrationSigningShared.Spec.Range request
  | .encode _ => RustM (core.option.Option (alloc.vec.Vec U8))
  | .install _ _ _ => Bool

private def buildSuffixFree (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    OracleComp BuildSuffixSpec (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
    (fun request => BuildSuffixSpec.query (.sealed request))
    (fun request => BuildSuffixSpec.query (.hash request))
    (fun request => BuildSuffixSpec.query (.write request))
    (fun request => BuildSuffixSpec.query (.signing request))
    (fun request => BuildSuffixSpec.query (.encode request))
    (fun key binding kernel => BuildSuffixSpec.query (.install key binding kernel)) control pending

set_option backward.isDefEq.respectTransparency false in
private theorem buildSuffix_interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl BuildSuffixSpec m) (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    simulateQ impl (buildSuffixFree control pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (fun request => impl (.sealed request)) (fun request => impl (.hash request))
        (fun request => impl (.write request)) (fun request => impl (.signing request))
        (fun request => impl (.encode request))
        (fun key binding kernel => impl (.install key binding kernel)) control pending := by
  simpa only [buildSuffixFree, simulateQ_spec_query] using
    (RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.suffix_map (simulateQ_isMonadHom impl)
      (fun request => BuildSuffixSpec.query (.sealed request))
      (fun request => BuildSuffixSpec.query (.hash request))
      (fun request => BuildSuffixSpec.query (.write request))
      (fun request => BuildSuffixSpec.query (.signing request))
      (fun request => BuildSuffixSpec.query (.encode request))
      (fun key binding kernel => BuildSuffixSpec.query (.install key binding kernel)) control pending)

section Completion
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private noncomputable def actualBuildSuffix : QueryImpl BuildSuffixSpec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .sealed request => sealingH setup codec view failure allocation request
  | .hash request => recordHashH setup codec erased request
  | .write request => writeRecordH helper request
  | .signing request => signingH credential request
  | .encode request => encodeResponseH writer request
  | .install key binding kernel => installKernelH key binding kernel

private theorem actualBuildSuffix_only (query : BuildSuffixSpec.Domain) (state : StateH n source P KemSK) :
    ((actualBuildSuffix setup codec credential view failure allocation erased helper writer query).run state).AllQueriesSatisfy OnlyCoins :=
  match query with
  | .sealed request => build_sealing_only setup codec view failure allocation request state
  | .hash request => build_record_hash_only setup codec erased request state
  | .write request => build_write_record_only helper request state
  | .signing request => build_signing_only credential request state
  | .encode request => build_encode_response_only writer request state
  | .install key binding kernel => build_install_kernel_only key binding kernel state

set_option backward.isDefEq.respectTransparency false in
/-- The complete unchanged dynamic suffix internally closes every coin-only leaf condition at all reached states, retaining every Rust branch. -/
theorem build_completion_only (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (state : StateH n source P KemSK) :
    ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
      (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
      (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run state).AllQueriesSatisfy OnlyCoins :=
  (congrArg (fun work => (StateT.run work state).AllQueriesSatisfy OnlyCoins)
    (buildSuffix_interpreted
      (actualBuildSuffix setup codec credential view failure allocation erased helper writer) control pending)).mp
    (onlyCoins_simulate_run
      (actualBuildSuffix setup codec credential view failure allocation erased helper writer)
      (actualBuildSuffix_only setup codec credential view failure allocation erased helper writer)
      (buildSuffixFree control pending) state)

/-- Changing only the cell interpreter preserves the complete actual suffix result and poststate, with its original coin interpreter fixed. -/
theorem build_completion_interpret (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (state : StateH n source P KemSK)
    (left right : QueryImpl RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.Spec ProbComp)
    (other : QueryImpl unifSpec ProbComp) :
    let work := (RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
      (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
      (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run state
    simulateQ (left + other) work = simulateQ (right + other) work :=
  onlyCoins_interpret _
    (build_completion_only setup codec credential view failure allocation erased helper writer control pending state)
    left right other

end Completion

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_primitive_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_primitive_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_shared_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_shared_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_callbacks_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_callbacks_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_seal_handler_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_seal_handler_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_sealing_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_sealing_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_hash_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_record_hash_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_write_record_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_write_record_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_signing_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_signing_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_encode_response_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_encode_response_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_install_kernel_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_install_kernel_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_ad_hash_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_ad_hash_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_completion_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_completion_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_completion_interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.build_completion_interpret
