-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureNative
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-! The complete private-application high interface maintains the actual logged Carrier, full legacy ledger and frozen challenge Carrier in one execution. Its internal test/fresh calls preserve the exact current source tape and counters rather than replacing them with an unlogged comparison. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History tick note Request)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

abbrev Base := RegistrationNativePlatformPublicAdapterLoggedJoint.State (n := n) configuration created credential
abbrev State := Base (n := n) configuration created credential ×
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Private source KemSK R ×
    Option (Base (n := n) configuration created credential)
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Spec (source := source) (KemSK := KemSK)

noncomputable def basePhysical (before : Base (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLoggedJoint.sourceState (n := n) configuration created credential before
noncomputable def sourceObjects (before : Base (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.objects (basePhysical configuration created credential before)
noncomputable def baseHandler := RegistrationNativePlatformPublicAdapterLoggedJoint.handler (n := n) configuration created credential
noncomputable def physical (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterStore.Store n KemSK R
      (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Platform source KemSK R
        (P × RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)) :=
  let stored := basePhysical configuration created credential before.1
  { stored with backend := (stored.backend.1, stored.backend.2, before.2.1) }

private theorem base_query (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Base (n := n) configuration created credential) :
    (fun result => embed (result.1, basePhysical configuration created credential result.2)) <$>
      (baseHandler configuration created credential query).run before =
      run (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created query)
        (basePhysical configuration created credential before) := by
  have law := RegistrationNativePlatformPublicAdapterLoggedJoint.program_source configuration created credential
    (RegistrationNativePlatformPublicAdapterLowSpec.Spec.query query) before
  simpa only [simulateQ_spec_query, basePhysical, baseHandler] using law

noncomputable def sourceStep (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    StateT (State (n := n) configuration created credential) ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) :=
  fun before => (fun result => (result.1, result.2,
    { before.2.1 with history := tick before.2.1.history }, before.2.2)) <$>
      (baseHandler configuration created credential query).run before.1

/-- Each test/fresh internal query retains its exact current source reply, full tape, Carrier and private high state. -/
theorem step_source (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (sourceStep configuration created credential query).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.sourceStep
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) query)
        (physical configuration created credential before) := by
  simp only [sourceStep, StateT.run, Functor.map_map]
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.sourceStep,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe]
  have erased : RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (physical configuration created credential before) =
      basePhysical configuration created credential before.1 := rfl
  rw [erased, ← base_query configuration created credential query before.1, Functor.map_map]
  rfl

/-- Arbitrary original compiled test/fresh continuations maintain the same literal source run and complete private state. -/
theorem lower_source (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (sourceStep configuration created credential) work).run before =
      run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.sourceStep
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created)) work)
        (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program (sourceStep configuration created credential)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.sourceStep
      (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created))
    (physical configuration created credential) (step_source configuration created credential) work before

noncomputable def ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) :
    StateT (State (n := n) configuration created credential) ProbComp
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query) :=
  fun before => (fun result => (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
    result.2, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.recordOrdinary query result.1
      (sourceObjects configuration created credential result.2) before.2.1, before.2.2)) <$>
        (baseHandler configuration created credential (.inl query)).run before.1

/-- Public application projection follows the literal current source result and exact full private ledger recording. -/
theorem ordinary_source (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (ordinary configuration created credential query).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.ordinary
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) query)
        (physical configuration created credential before) := by
  simp only [ordinary, StateT.run, Functor.map_map]
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.ordinary,
    RegistrationNativePlatformPublicAdapterTraceLift.run_observe]
  have erased : RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (physical configuration created credential before) =
      basePhysical configuration created credential before.1 := rfl
  rw [erased, ← base_query configuration created credential (.inl query) before.1, Functor.map_map]
  rfl

noncomputable def secrecy (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy) :
    StateT (State (n := n) configuration created credential) ProbComp (Option RawCtxSourceSend.Encrypted) :=
  fun before => (fun result => (result.1.1, result.2.1,
    { result.2.2.1 with
      ledger := result.1.2
      transcript := result.2.2.1.transcript ++ [⟨.inl (.inr query), result.1.1⟩] }, result.2.2.2)) <$>
      (simulateQ (sourceStep configuration created credential)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram setup.source.crypto
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds query before.2.1.ledger)).run before

/-- Original test/fresh use their actual legacy ledger and every actual source draw/send in this same maintained Carrier execution. -/
theorem secrecy_source (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (secrecy configuration created credential serverKid bounds query).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) setup.source.crypto
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
        serverKid bounds query) (physical configuration created credential before) := by
  simp only [secrecy, StateT.run, Functor.map_map]
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecy_run,
    ← lower_source configuration created credential, Functor.map_map]
  rfl

noncomputable def challenge (bit : Bool) (session : Nat) (left right : Slice U8) :
    StateT (State (n := n) configuration created credential) ProbComp (Option PqxdhServerRegistrationPublication.Response) :=
  fun before =>
    if !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right then
      let frozen := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.markChallenge
        (fun previous => previous.2) bit session left right
        ((basePhysical configuration created credential before.1).backend.2, before.2.1)
        (sourceObjects configuration created credential before.1)
      (fun result => (result.1, result.2,
        RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.recordChallenge bit session left right result.1
          (sourceObjects configuration created credential result.2) frozen, some before.1)) <$>
        (baseHandler configuration created credential (.inl (.inr (.build session (some (if bit then right else left)))))).run before.1
    else pure (none, before.1,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.refuseChallenge session left right
        (sourceObjects configuration created credential before.1) before.2.1, before.2.2)

/-- The complete high challenge freezes the same actual pre-Build Carrier and executes precisely the literal source Build. -/
theorem challenge_source (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (challenge configuration created credential bit session left right).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge (fun previous => previous.2)
        (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter configuration created) bit session left right)
        (physical configuration created credential before) := by
  by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [challenge, StateT.run, ite_eq_left admitted, Functor.map_map]
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_admitted_run
      _ _ bit session left right _ admitted]
    have erased : RegistrationNativePlatformPublicAdapterTraceLift.eraseStore (physical configuration created credential before) =
        basePhysical configuration created credential before.1 := rfl
    rw [erased, ← base_query configuration created credential
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1, Functor.map_map]
    rfl
  · simp only [challenge, StateT.run, ite_eq_right admitted, map_pure]
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.challenge_rejected_run
      _ _ bit session left right _ admitted]
    rfl

noncomputable def readOperation (request : Request) : StateT (State (n := n) configuration created credential) ProbComp
    (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)) :=
  fun before =>
    let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1
    let current := before.2.1
    pure (reply, before.1,
      { current with
        history := note request reply current.history
        reads := current.reads ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
          (fun previous => previous.2) request reply
          ((basePhysical configuration created credential before.1).backend.2, current.history)]
        transcript := current.transcript ++ [⟨.inr request, reply⟩] }, before.2.2)

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- High reads select only literal current source fields; the actual legacy ledger and frozen challenge state grant no extra capability. -/
theorem read_reply (request : Request) (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosure.read configuration.view configuration.views request
      (RegistrationNativePlatformPublicAdapterSourceRuntime.objects (physical configuration created credential before)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1 := by
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureNative.read_source configuration.view configuration.views setup.joint
    created credential before.1.1.1.1 before.1.1.2.base request

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Both representations retain the exact same optional current-field reply, API history and source-prefix receipt. -/
theorem read_source (request : Request) (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (readOperation configuration created credential request).run before =
      run (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.readOperation (fun previous => previous.2)
        configuration.view configuration.views request) (physical configuration created credential before) := by
  rw [RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.read_run]
  simp only [readOperation, StateT.run, map_pure]
  rw [read_reply configuration created credential]
  rfl

noncomputable def handler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl (.inl (.inl query)) => ordinary configuration created credential query
  | .inl (.inl (.inr (.build session left right))) => challenge configuration created credential bit session left right
  | .inl (.inr query) => secrecy configuration created credential serverKid bounds query
  | .inr request => readOperation configuration created credential request

noncomputable def sourceHandler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.interpreter (fun previous => previous.2)
    (RegistrationNativePlatformPublicAdapterLoggedDispatcher.interpreter (n := n) configuration created)
    configuration.view configuration.views setup.source.crypto
    (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
    serverKid bounds bit

/-- Every query in the complete high interface executes its same actual canonical source behavior and privately recorded ledger. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (handler configuration created credential serverKid bounds bit selected).run before =
      run (sourceHandler configuration created serverKid bounds bit selected) (physical configuration created credential before) := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected => exact ordinary_source configuration created credential selected before
      | inr selected => cases selected with
        | build session left right => exact challenge_source configuration created credential bit session left right before
    | inr selected => exact secrecy_source configuration created credential serverKid bounds selected before
  | inr selected => exact read_source configuration created credential selected before

/-- The complete adaptive high client retains actual source stages, original test/fresh state, private application observations, literal read replies and exact timing in one run. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (handler configuration created credential serverKid bounds bit) work).run before =
      run (simulateQ (sourceHandler configuration created serverKid bounds bit) work) (physical configuration created credential before) :=
  RegistrationNativePlatformPublicAdapterSourceRuntime.program (handler configuration created credential serverKid bounds bit)
    (sourceHandler configuration created serverKid bounds bit) (physical configuration created credential)
    (query configuration created credential serverKid bounds bit) work before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.lower_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.lower_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.secrecy_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.secrecy_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.read_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.read_reply

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.read_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.program
