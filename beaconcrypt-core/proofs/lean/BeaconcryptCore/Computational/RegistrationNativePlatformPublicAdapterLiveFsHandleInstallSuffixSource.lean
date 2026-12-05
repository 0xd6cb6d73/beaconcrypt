-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallSuffixMap
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallFrameLeaves
/-! The complete actual Server completion suffix uses the original sealing, hash, writer, signing, encoder and install implementations. Kernel interpretation occurs only at the installation leaf; every earlier source request, refusal and reached state is retained. -/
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

private inductive SuffixRequest where
  | sealed (request : record_effects.AeadSealRequest)
  | hash (request : commitment.CommitmentTranscript)
  | write (request : record_effects.RecordWriteRequest)
  | signing (request : RegistrationSigningShared.Spec.Domain)
  | encode (request : registration.SignedResponseView)
  | install (key : U64) (binding : PqxdhRecordLiftInterface.PeerBinding) (kernel : KernelH)
private abbrev SuffixSpec : OracleSpec SuffixRequest
  | .sealed _ => RustM AdapterSealNative.Output
  | .hash _ => RegistrationNativePlatformCommitment.HashReply
  | .write _ => RustM (core.option.Option (Slice U8))
  | .signing request => RegistrationSigningShared.Spec.Range request
  | .encode _ => RustM (core.option.Option (alloc.vec.Vec U8))
  | .install _ _ _ => Bool

private def suffixFree (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    OracleComp SuffixSpec (RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)) :=
  RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
    (fun request => SuffixSpec.query (.sealed request))
    (fun request => SuffixSpec.query (.hash request))
    (fun request => SuffixSpec.query (.write request))
    (fun request => SuffixSpec.query (.signing request))
    (fun request => SuffixSpec.query (.encode request))
    (fun key binding kernel => SuffixSpec.query (.install key binding kernel)) control pending

private theorem suffix_interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl SuffixSpec m) (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH) :
    simulateQ impl (suffixFree control pending) =
      RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (fun request => impl (.sealed request)) (fun request => impl (.hash request))
        (fun request => impl (.write request)) (fun request => impl (.signing request))
        (fun request => impl (.encode request))
        (fun key binding kernel => impl (.install key binding kernel)) control pending := by
  unfold suffixFree
  have compared := suffix_map (simulateQ_isMonadHom impl)
    (fun request => SuffixSpec.query (.sealed request))
    (fun request => SuffixSpec.query (.hash request))
    (fun request => SuffixSpec.query (.write request))
    (fun request => SuffixSpec.query (.signing request))
    (fun request => SuffixSpec.query (.encode request))
    (fun key binding kernel => SuffixSpec.query (.install key binding kernel)) control pending
  simpa only [simulateQ_spec_query] using compared

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private noncomputable def suffixH : QueryImpl SuffixSpec
    (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .sealed request => sealingH setup codec view failure allocation request
  | .hash request => recordHashH setup codec erased request
  | .write request => writeRecordH helper request
  | .signing request => signingH credential request
  | .encode request => encodeResponseH writer request
  | .install key binding kernel => installKernelH key binding kernel

private noncomputable def suffixLocal (root : PqxdhSecretInputKdf.RootOutput) : QueryImpl SuffixSpec
    (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
  | .sealed request => RegistrationNativePlatformSourceSeal.sealing
      RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation request
  | .hash request => RegistrationNativePlatformSourceSeal.hash
      RegistrationNativePlatformMldsaProgram.coins setup codec erased request
  | .write request => RegistrationNativePlatformSourceBuild.write helper request
  | .signing request => RegistrationNativePlatformServerCompletion.outgoing
      RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential) request
  | .encode request => RegistrationNativePlatformSourceBuild.encode writer request
  | .install key binding kernel => RegistrationNativePlatformServerCompletion.capability
      RegistrationNativePlatformMldsaProgram.coins (.installServer key binding (.known (renderKernel setup.source root kernel)))

private theorem suffix_query_source (root : PqxdhSecretInputKdf.RootOutput)
    (query : SuffixSpec.Domain) (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((suffixH setup codec credential view failure allocation erased helper writer query).run before) =
      (byteLocalWork (suffixLocal setup codec credential view failure allocation erased helper writer root query)).run
        (projW setup.source root before) := by
  cases query with
  | sealed request => exact sealing_source setup codec view failure allocation root request before
  | hash request => exact record_hash_source setup codec root erased request before
  | write request => exact write_record_source setup.source root helper request before
  | signing request => exact signing_source setup.source root credential request before
  | encode request => exact encode_response_source setup.source root writer request before
  | install key binding kernel => exact install_kernel_source setup.source root key binding kernel before

private theorem suffix_query_frame
    (query : SuffixSpec.Domain) (before : StateH n source P KemSK)
    (result : SuffixSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support
      ((suffixH setup codec credential view failure allocation erased helper writer query).run before)) :
    ReferenceFrame before result.2 := by
  cases query with
  | sealed request => exact sealing_frame setup codec view failure allocation request before result supported
  | hash request => exact record_hash_frame setup codec erased request before result supported
  | write request => exact write_record_frame helper request before result supported
  | signing request => exact signing_frame credential request before result supported
  | encode request => exact encode_response_frame writer request before result supported
  | install key binding kernel => exact install_kernel_frame key binding kernel before result supported

private theorem suffix_program_frame {Value : Type} (work : OracleComp SuffixSpec Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support
      ((simulateQ (suffixH setup codec credential view failure allocation erased helper writer) work).run before)) :
    ReferenceFrame before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ referenceFrame_refl before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact referenceFrame_trans before actual.2 result.2
        (suffix_query_frame setup codec credential view failure allocation erased helper writer query before actual first)
        (ih actual.1 actual.2 result rest)

/-- Every actual dynamic suffix outcome preserves private references, live token slots, the cache and immutable receipt history. -/
theorem completion_suffix_frame (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK)
    (result : RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState) × StateH n source P KemSK)
    (supported : result ∈ support
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before)) :
    ReferenceFrame before result.2 := by
  have interpreted := suffix_interpreted (m := HM (n := n) (source := source) (P := P) (KemSK := KemSK))
    (suffixH setup codec credential view failure allocation erased helper writer) control pending
  simp only [suffixH] at interpreted
  rw [← interpreted] at supported
  exact suffix_program_frame setup codec credential view failure allocation erased helper writer
    (suffixFree control pending) before result supported

/-- The entire actual suffix installs its reached interpreted kernel through the original completion source, retaining all failure branches and complete Word poststate. -/
theorem completion_suffix_source (root : PqxdhSecretInputKdf.RootOutput)
    (control : pqxdh.ServerState)
    (pending : RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.Pending KernelH)
    (before : StateH n source P KemSK) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((RegistrationNativePlatformPublicAdapterArchivalInitialInstallPrivate.fromAead
        (sealingH setup codec view failure allocation) (recordHashH setup codec erased)
        (writeRecordH helper) (signingH credential) (encodeResponseH writer) installKernelH control pending).run before) =
      (byteLocalWork (RegistrationNativePlatformPublicAdapterArchivalRootReferenceScheduleCore.complete
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativePlatformSourceBuild.write helper)
        (RegistrationNativePlatformServerCompletion.outgoing RegistrationNativePlatformMldsaProgram.coins (RegistrationNativeMldsa.owned source credential))
        (RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePlatformSourceBuild.encode writer) control
        (RegistrationNativePlatformPublicAdapterArchivalInitialSealPrivate.native (renderKernel setup.source root) pending))).run
          (projW setup.source root before) := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceSchedule.complete_source]
  have localHom : Cslib.IsMonadHom
      (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
      (StateT (StateB n source P KemSK) ProbComp) byteLocalWork :=
    .mk' local_work_pure local_work_bind
  rw [suffix_map localHom]
  have compared := OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (projW setup.source root)
    (suffix_query_source setup codec credential view failure allocation erased helper writer root)
    (suffixFree control pending) before
  have bridge := QueryImpl.simulateQ_mapStateTBase_run
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
    (suffixH setup codec credential view failure allocation erased helper writer)
    (suffixFree control pending) before
  have final := (congrArg (fun work => Prod.map id (projW setup.source root) <$> work) bridge).trans compared
  simp only [suffix_interpreted, suffixH, suffixLocal] at final
  exact final

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.completion_suffix_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.completion_suffix_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.completion_suffix_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.completion_suffix_frame
