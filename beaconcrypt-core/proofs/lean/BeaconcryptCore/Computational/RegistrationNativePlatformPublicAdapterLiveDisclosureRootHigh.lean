-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootJointClock
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLoggedJoint
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageProgram
/-! The actual joined source/root callback composes with the complete high private-application, initial challenge, legacy test/fresh and live-read interface. Erasing private root metadata retains the literal full source tape, ledger, snapshots, public projections and chronological disclosure replies. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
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

abbrev Base := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.State (n := n) configuration created credential
abbrev Frozen := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.Base (n := n) configuration created credential
abbrev State := Base (n := n) configuration created credential ×
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Private source KemSK R ×
    Option (Frozen (n := n) configuration created credential)
abbrev Spec := RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.Spec (source := source) (KemSK := KemSK)

noncomputable def erase (before : State (n := n) configuration created credential) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.State (n := n) configuration created credential :=
  (before.1.1, before.2.1, before.2.2)

noncomputable def basePhysical (before : Base (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.basePhysical configuration created credential before.1
noncomputable def sourceObjects (before : Base (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration created credential before.1
noncomputable def physical (before : State (n := n) configuration created credential) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.physical configuration created credential
    (erase configuration created credential before)

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
noncomputable def baseHandler := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
  (n := n) configuration created credential correct

noncomputable def sourceStep (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) :
    StateT (State (n := n) configuration created credential) ProbComp (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query) :=
  fun before => (fun result => (result.1, result.2,
    { before.2.1 with history := tick before.2.1.history }, before.2.2)) <$>
      (baseHandler configuration created credential correct query).run before.1


noncomputable def ordinary (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain) :
    StateT (State (n := n) configuration created credential) ProbComp
      (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Range query) :=
  fun before => (fun result => (RegistrationNativePlatformPublicAdapterInitialPayloadInterface.project query result.1,
    result.2, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.recordOrdinary query result.1
      (sourceObjects configuration created credential result.2) before.2.1, before.2.2)) <$>
        (baseHandler configuration created credential correct (.inl query)).run before.1


noncomputable def secrecy (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy) :
    StateT (State (n := n) configuration created credential) ProbComp (Option RawCtxSourceSend.Encrypted) :=
  fun before => (fun result => (result.1.1, result.2.1,
    { result.2.2.1 with
      ledger := result.1.2
      transcript := result.2.2.1.transcript ++ [⟨.inl (.inr query), result.1.1⟩] }, result.2.2.2)) <$>
      (simulateQ (sourceStep configuration created credential correct)
        (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram setup.source.crypto
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds query before.2.1.ledger)).run before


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
          (sourceObjects configuration created credential result.2) frozen, some before.1.1)) <$>
        (baseHandler configuration created credential correct (.inl (.inr (.build session (some (if bit then right else left)))))).run before.1
    else pure (none, before.1,
      RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.refuseChallenge session left right
        (sourceObjects configuration created credential before.1) before.2.1, before.2.2)


noncomputable def readOperation (request : Request) : StateT (State (n := n) configuration created credential) ProbComp
    (Option (RegistrationNativePlatformPublicAdapterLiveDisclosure.Secret source KemSK)) :=
  fun before =>
    let reply := RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1.1.1.1.1.1
    let current := before.2.1
    pure (reply, before.1,
      { current with
        history := note request reply current.history
        reads := current.reads ++ [RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.receipt
          (fun previous => previous.2) request reply
          ((basePhysical configuration created credential before.1).backend.2, current.history)]
        transcript := current.transcript ++ [⟨.inr request, reply⟩] }, before.2.2)


noncomputable def handler (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool) :
    QueryImpl (Spec (source := source) (KemSK := KemSK)) (StateT (State (n := n) configuration created credential) ProbComp)
  | .inl (.inl (.inl query)) => ordinary configuration created credential correct query
  | .inl (.inl (.inr (.build session left right))) => challenge configuration created credential correct bit session left right
  | .inl (.inr query) => secrecy configuration created credential correct serverKid bounds query
  | .inr request => readOperation configuration created credential request


/-- Every original test/fresh inner callback retains the same actual high source state after removing only private root metadata. -/
theorem step_erase (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (sourceStep configuration created credential correct query).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceStep configuration created credential query).run
      (erase configuration created credential before) := by
  simp only [sourceStep, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceStep,
    erase, baseHandler, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.baseHandler,
    StateT.run, Functor.map_map]
  have marginal := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct query before.1
  simp only [StateT.run] at marginal
  rw [← marginal]
  simp only [Functor.map_map]
  rfl

/-- Complete adaptive original test/fresh inner programs erase to the same high source execution. -/
theorem lower_erase (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (simulateQ (sourceStep configuration created credential correct) work).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceStep configuration created credential) work).run
      (erase configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (erase configuration created credential)
    (step_erase configuration created credential correct) work before

/-- Ordinary public projection and all private application/ledger observations use the same actual full source callback. -/
theorem ordinary_erase (query : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (ordinary configuration created credential correct query).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary configuration created credential query).run
      (erase configuration created credential before) := by
  simp only [ordinary, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.ordinary,
    erase, baseHandler, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.baseHandler,
    sourceObjects, StateT.run, Functor.map_map]
  have marginal := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct (.inl query) before.1
  simp only [StateT.run] at marginal
  rw [← marginal]
  simp only [Functor.map_map]
  rfl

/-- Original secrecy operations retain the complete private legacy ledger and every actual inner callback. -/
theorem secrecy_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : RegistrationNativePlatformPublicAdapterInterface.Secrecy)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (secrecy configuration created credential correct serverKid bounds query).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.secrecy configuration created credential serverKid bounds query).run
      (erase configuration created credential before) := by
  simp only [secrecy, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.secrecy,
    erase, StateT.run, Functor.map_map]
  have marginal := lower_erase configuration created credential correct
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerRuntime.secrecyProgram setup.source.crypto
      (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
      serverKid bounds query before.2.1.ledger) before
  simp only [StateT.run, erase] at marginal
  rw [← marginal]
  simp only [Functor.map_map]
  rfl

/-- The admitted challenge keeps the same actual frozen source Carrier and chosen Build operand; a rejected challenge keeps the source/root clock fixed. -/
theorem challenge_erase (bit : Bool) (session : Nat) (left right : Slice U8)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (challenge configuration created credential correct bit session left right).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge configuration created credential bit session left right).run
      (erase configuration created credential before) := by
  by_cases admitted : !before.2.1.initial.selected.isSome ∧ RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Admissible left right
  · simp only [challenge, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge,
      erase, baseHandler, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.baseHandler,
      basePhysical, sourceObjects, StateT.run, ite_eq_left admitted, Functor.map_map]
    have marginal := RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.query_base configuration created credential correct
      (.inl (.inr (.build session (some (if bit then right else left))))) before.1
    simp only [StateT.run] at marginal
    rw [← marginal]
    simp only [Functor.map_map]
    rfl
  · simp only [challenge, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.challenge,
      erase, basePhysical, sourceObjects, StateT.run, ite_eq_right admitted, map_pure]
    rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Current live-field reads retain their exact optional value, full public/private traces and original source-prefix timestamp. -/
theorem read_erase (request : Request) (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (readOperation configuration created credential request).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.readOperation configuration created credential request).run
      (erase configuration created credential before) := by
  rfl

/-- Every complete high query has its unchanged actual source behavior after erasing only the private root collector. -/
theorem query_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (handler configuration created credential correct serverKid bounds bit selected).run before =
    (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration created credential serverKid bounds bit selected).run
      (erase configuration created credential before) := by
  cases selected with
  | inl selected => cases selected with
    | inl selected => cases selected with
      | inl selected => exact ordinary_erase configuration created credential correct selected before
      | inr selected => cases selected with
        | build session left right => exact challenge_erase configuration created credential correct bit session left right before
    | inr selected => exact secrecy_erase configuration created credential correct serverKid bounds selected before
  | inr selected => exact read_erase configuration created credential selected before

/-- The complete adaptive original high interface retains its exact full source tape, ledger, initial snapshot and chronological read replies. -/
theorem program_erase (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    Prod.map id (erase configuration created credential) <$>
      (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
    (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration created credential serverKid bounds bit) work).run
      (erase configuration created credential before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ (erase configuration created credential)
    (query_erase configuration created credential correct serverKid bounds bit) work before

/-- Actual private root collection composes with the literal full high source program, including old secrecy calls, rejected challenges and current live reads. -/
theorem program_source (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) :
    (fun result => embed (result.1, physical configuration created credential result.2)) <$>
      (simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before =
    run (simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceHandler
      configuration created serverKid bounds bit) work) (physical configuration created credential before) := by
  have marginal := congrArg (Functor.map (fun result => embed
    (result.1, RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.physical configuration created credential result.2)))
      (program_erase configuration created credential correct serverKid bounds bit work before)
  simp only [Functor.map_map] at marginal
  exact marginal.trans (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.program configuration created credential
    serverKid bounds bit work (erase configuration created credential before))

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh



/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.step_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.step_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.lower_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.lower_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.ordinary_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.secrecy_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.secrecy_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.challenge_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.read_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.read_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.query_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.query_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_erase

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.program_source
