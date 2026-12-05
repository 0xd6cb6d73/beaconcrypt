-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstallFrontendMap
/-! The actual completion prefix uses its captured reference through every admission branch. Concrete source leaves and literal reference frames transport the starting root constructor through reached states before the unchanged full service, while the consumed frontend remains a separate local result. -/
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

private inductive PrefixRequest where
  | hashing (request : registration.HashRequest)
  | pin (current : session.ServerAuthenticationPin)
  | reserve
  | present (key : U64)
  | service (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
private abbrev PrefixSpec : OracleSpec PrefixRequest
  | .hashing _ => RegistrationServerAdHash.DigestReply
  | .pin _ => RustM (core.option.Option session.ServerAuthenticationPin)
  | .reserve => Bool
  | .present _ => Bool
  | .service _ _ => RustM (core.result.Result (peer.PublishedPeer (alloc.vec.Vec U8)) pqxdh.ServerState)

private def completeFree (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    OracleComp PrefixSpec (RustM (Option (U64 × alloc.vec.Vec U8)) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :=
  (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete (m := OracleComp PrefixSpec)
    (fun request => PrefixSpec.query (.hashing request)) (fun pin => PrefixSpec.query (.pin pin))
    (PrefixSpec.query .reserve) (fun key => PrefixSpec.query (.present key))
    (fun control _ initial => PrefixSpec.query (.service control initial)) ready application).run front

private theorem complete_interpreted {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl PrefixSpec m) (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (application : Slice U8) (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    simulateQ impl (completeFree ready application front) =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        (fun request => impl (.hashing request)) (fun pin => impl (.pin pin)) (impl .reserve)
        (fun key => impl (.present key)) (fun control _ initial => impl (.service control initial)) ready application).run front := by
  have compared := complete_frontend_map (simulateQ_isMonadHom impl)
    (fun request => PrefixSpec.query (.hashing request)) (PrefixSpec.query .reserve)
    (fun pin => PrefixSpec.query (.pin pin)) (fun key => PrefixSpec.query (.present key))
    (fun control _ initial => PrefixSpec.query (.service control initial)) ready application front
  simpa only [completeFree, simulateQ_spec_query] using compared

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Reader Response : Type} {base : OracleSpec I}
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (credential : RegistrationNativeMldsa.Credential source)
variable [primitives : AdapterSealPrimitive.Operations]
variable (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
variable (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
variable (erased : commitment.CommitmentTranscript) (reserve : StateT P ProbComp Bool)
variable (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

private noncomputable def prefixH (reference : RegistrationNativeSecretWord.Key) :
    QueryImpl PrefixSpec (HM (n := n) (source := source) (P := P) (KemSK := KemSK))
  | .hashing request => adHashH request
  | .pin current => pinSelectionH current
  | .reserve => platformWorkH reserve
  | .present key => worldWorkH (effectsH (.inr (.peerPresent key)))
  | .service control initial => buildServiceH setup codec credential view failure allocation erased helper writer control reference initial

private noncomputable def prefixLocal
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots)
    (reference : RegistrationNativeSecretWord.Key) :
    QueryImpl PrefixSpec (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
  | .hashing request => RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins request
  | .pin current => RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins current
  | .reserve => StateT.lift reserve
  | .present key => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent key)
  | .service control initial => RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service roots
      (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativeMldsa.owned source credential) helper writer) control reference initial

private theorem prefix_frame (reference : RegistrationNativeSecretWord.Key) (query : PrefixSpec.Domain)
    (before : StateH n source P KemSK) (result : PrefixSpec.Range query × StateH n source P KemSK)
    (supported : result ∈ support ((prefixH setup codec credential view failure allocation erased reserve helper writer reference query).run before)) :
    ReferenceFrame before result.2 := by
  cases query with
  | hashing request => exact ad_hash_frame request before result supported
  | pin current =>
      simp only [prefixH, pinSelectionH, StateT.run_pure, mem_support_pure_iff] at supported
      cases supported
      exact referenceFrame_refl before
  | reserve => exact platform_frame _ before result supported
  | present key => exact world_frame _ before result supported
  | service control initial => exact build_service_frame setup codec credential view failure allocation erased helper writer control reference initial before result supported

private theorem prefix_source (root : PqxdhSecretInputKdf.RootOutput)
    (reference : RegistrationNativeSecretWord.Key) (start current : StateH n source P KemSK)
    (kind : rootReferenceKind (start.1.1.roots reference)) (frame : ReferenceFrame start current)
    (query : PrefixSpec.Domain) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      ((prefixH setup codec credential view failure allocation erased reserve helper writer reference query).run current) =
      (byteLocalWork (prefixLocal setup codec credential view failure allocation erased reserve helper writer
        (sourceRoots setup.source root start.1.1) reference query)).run (projW setup.source root current) := by
  cases query with
  | hashing request => exact ad_hash_source setup.source root request current
  | pin pin => exact pin_source setup.source root pin current
  | reserve => exact platform_source setup.source root reserve current
  | present key => exact peer_present_source setup.source root key current
  | service control initial =>
      have reachedKind : rootReferenceKind (current.1.1.roots reference) := by rw [frame.roots]; exact kind
      have compared := build_service_source setup codec credential view failure allocation erased helper writer root control reference initial current reachedKind
      rw [frame_source_roots setup.source root start current frame] at compared
      exact compared

private theorem prefix_program_frame {Value : Type}
    (reference : RegistrationNativeSecretWord.Key) (work : OracleComp PrefixSpec Value)
    (before : StateH n source P KemSK) (result : Value × StateH n source P KemSK)
    (supported : result ∈ support
      ((simulateQ (prefixH setup codec credential view failure allocation erased reserve helper writer reference) work).run before)) :
    ReferenceFrame before result.2 := by
  induction work using OracleComp.inductionOn generalizing before result with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at supported
      exact supported.symm ▸ referenceFrame_refl before
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at supported
      obtain ⟨actual, first, rest⟩ := supported
      exact referenceFrame_trans before actual.2 result.2
        (prefix_frame setup codec credential view failure allocation erased reserve helper writer reference query before actual first)
        (ih actual.1 actual.2 result rest)

/-- The actual admission prefix and full service retain private reference fields while returning their distinct consumed local frontend. -/
theorem complete_body_frame
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK)
    (result : (RustM (Option (U64 × alloc.vec.Vec U8)) × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) × StateH n source P KemSK)
    (supported : result ∈ support
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
        (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        (buildServiceH setup codec credential view failure allocation erased helper writer) ready application).run front).run before)) :
    ReferenceFrame before result.2 := by
  have fixed := complete_fixed_reference (m := HM (n := n) (source := source) (P := P) (KemSK := KemSK))
    adHashH pinSelectionH (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
    (buildServiceH setup codec credential view failure allocation erased helper writer) ready application
  have interpreted := complete_interpreted (m := HM (n := n) (source := source) (P := P) (KemSK := KemSK))
    (prefixH setup codec credential view failure allocation erased reserve helper writer ready.reference) ready application front
  simp only [prefixH] at interpreted
  rw [fixed, ← interpreted] at supported
  exact prefix_program_frame setup codec credential view failure allocation erased reserve helper writer ready.reference
    (completeFree ready application front) before result supported

/-- The complete actual admission prefix and original dynamic service preserve the separate consumed frontend and exact complete byte Word poststate. -/
theorem complete_body_source (root : PqxdhSecretInputKdf.RootOutput)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server) (application : Slice U8)
    (front : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (before : StateH n source P KemSK) (kind : rootReferenceKind (before.1.1.roots ready.reference)) :
    Prod.map id (projW setup.source root) <$> simulateQ
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      (((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete adHashH pinSelectionH
        (platformWorkH reserve) (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
        (buildServiceH setup codec credential view failure allocation erased helper writer) ready application).run front).run before) =
      (byteLocalWork ((RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
        (StateT.lift reserve) (fun key => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent key))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service
          (sourceRoots setup.source root before.1.1)
          (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
            (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
            (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
            (RegistrationNativeMldsa.owned source credential) helper writer)) ready application).run front)).run
          (projW setup.source root before) := by
  have actualFixed := complete_fixed_reference (m := HM (n := n) (source := source) (P := P) (KemSK := KemSK)) adHashH pinSelectionH (platformWorkH reserve)
    (fun key => worldWorkH (effectsH (.inr (.peerPresent key))))
    (buildServiceH setup codec credential view failure allocation erased helper writer) ready application
  rw [actualFixed]
  have localHom : Cslib.IsMonadHom
      (StateT (RegistrationServerRootCompiler.Local n) (StateT P ProbComp))
      (StateT (StateB n source P KemSK) ProbComp) byteLocalWork := .mk' local_work_pure local_work_bind
  rw [complete_fixed_reference
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
    (StateT.lift reserve) (fun key => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent key))
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service (sourceRoots setup.source root before.1.1)
      (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
        (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
        (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
        (RegistrationNativeMldsa.owned source credential) helper writer)) ready application]
  rw [complete_frontend_map localHom]
  have compared := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv'
    (QueryImpl.mapStateTBase
      (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
      (prefixH setup codec credential view failure allocation erased reserve helper writer ready.reference))
    (fun query => byteLocalWork (prefixLocal setup codec credential view failure allocation erased reserve helper writer
      (sourceRoots setup.source root before.1.1) ready.reference query))
    (ReferenceFrame before) (projW setup.source root)
    (fun query current prior actual supported => referenceFrame_trans before current actual.2 prior
      (prefix_frame setup codec credential view failure allocation erased reserve helper writer ready.reference query current actual
        (PqxdhDeploymentEnvironment.support_simulateQ_subset _ _ supported)))
    (fun query current prior => prefix_source setup codec credential view failure allocation erased reserve helper writer
      root ready.reference before current kind prior query)
    (completeFree ready application front) before (referenceFrame_refl before)
  have bridge := QueryImpl.simulateQ_mapStateTBase_run
    (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero setup.source root)
    (prefixH setup codec credential view failure allocation erased reserve helper writer ready.reference)
    (completeFree ready application front) before
  have final := (congrArg (fun work => Prod.map id (projW setup.source root) <$> work) bridge).trans compared
  simp only [complete_interpreted, prefixH, prefixLocal] at final
  exact final

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_body_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_body_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_body_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleInstall.complete_body_frame
