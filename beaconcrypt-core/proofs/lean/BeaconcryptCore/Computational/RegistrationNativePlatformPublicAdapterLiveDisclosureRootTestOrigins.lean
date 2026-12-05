-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOriginsExecution
/-! Each private test-send snapshot is maintained with the actual source Server and Beacon birth/root/position invariants. The original high interface, repeated shared-bit ledger and lower source callbacks remain literal. Cold initialization discharges both current and historical invariants internally; no desired snapshot, root, kernel or whole-run equation is supplied. This provenance result does not establish final all-tests semantic freshness or a cryptographic bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins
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



open RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace (State Snapshot Spec)
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential
local notation "Base" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.Base (n := n) configuration created credential

noncomputable def Valid (current : Base) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.Invariant configuration created credential current ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.Invariant configuration created credential current

noncomputable def Invariant (current : State (n := n) configuration created credential) : Prop :=
  Valid configuration created credential current.1.1 ∧ ∀ snapshot ∈ current.2, Valid configuration created credential snapshot.before

variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)

private theorem stable (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before after : Base) (reply : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected)
    (prior : Valid configuration created credential before)
    (supported : (reply, after) ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootJoint.handler
      configuration created credential correct selected).run before)) : Valid configuration created credential after :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOrigins.query configuration created credential correct
      selected before after reply prior.1 supported,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOrigins.query configuration created credential correct
      selected before after reply prior.2 supported⟩

private theorem old_step (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : High) (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected × High)
    (prior : Valid configuration created credential before.1)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep
      configuration created credential correct selected).run before)) : Valid configuration created credential result.2.1 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact stable configuration created credential correct selected before.1 actual.2 actual.1 prior called

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
private theorem noted (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential) (prior : Invariant configuration created credential before) :
    ∀ snapshot ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note
      configuration created credential currentScope selected before.1 before.2, Valid configuration created credential snapshot.before := by
  cases currentScope with
  | none => exact prior.2
  | some currentScope =>
    by_cases sending : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.isSend selected = true
    · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending, ite_true, List.mem_append, List.mem_singleton]
      intro snapshot found
      rcases found with old | same
      · exact prior.2 snapshot old
      · cases same
        exact prior.1
    · simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.note, sending,
        Bool.false_eq_true, ite_false] using prior.2

/-- Every actual inner source callback preserves both concrete origin/position invariants and all historical test snapshots. -/
theorem source_step (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (selected : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : State (n := n) configuration created credential)
    (result : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range selected × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope selected).run before)) : Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  exact ⟨old_step configuration created credential correct selected before.1 actual prior.1 called,
    noted configuration created credential currentScope selected before prior⟩

private theorem inner (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.sourceStep
      configuration created credential correct currentScope) work).run before)) : Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun query current proof actual called => source_step configuration created credential correct currentScope query current actual proof called)
    work before prior result supported

private theorem delegated (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate configuration created credential
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.handler configuration created credential correct serverKid bounds bit selected)).run before)) :
    Invariant configuration created credential result.2 := by
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.delegate, StateT.run, support_map] at supported
  obtain ⟨actual, called, same⟩ := supported
  cases same
  refine ⟨?_, prior.2⟩
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighPreservation.query configuration created credential correct
    (Valid configuration created credential) (stable configuration created credential correct)
      serverKid bounds bit selected before.1 actual prior.1 called

/-- Every full high query preserves same-run provenance for all accumulated test occurrences without narrowing admission or requiring successful sends. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : State (n := n) configuration created credential)
    (result : (Spec (source := source) (KemSK := KemSK)).Range selected × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler
      configuration created credential correct serverKid bounds bit selected).run before)) : Invariant configuration created credential result.2 := by
  rcases selected with (ordinary | secrecy) | read
  · cases ordinary <;> exact delegated configuration created credential correct serverKid bounds bit _ before result prior supported
  · simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler,
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.secrecy, StateT.run, support_map] at supported
    obtain ⟨actual, called, same⟩ := supported
    cases same
    exact inner configuration created credential correct _ _ before actual prior called
  · exact delegated configuration created credential correct serverKid bounds bit _ before result prior supported

/-- The complete adaptive original high run preserves actual root/birth positions at every recorded test occurrence in either direction. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : State (n := n) configuration created credential) (result : A × State (n := n) configuration created credential)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler
      configuration created credential correct serverKid bounds bit) work).run before)) : Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle _ (Invariant configuration created credential)
    (fun selected current proof actual called => query configuration created credential correct serverKid bounds bit selected current actual proof called)
    work before prior result supported

variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- Actual cold initialization supplies both current and historical invariants internally for every full adaptive high run; every recorded test snapshot retains the real source/root/position association. -/
theorem initialized (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds bit) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighExecution.start
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned, []))) :
    Invariant configuration ready.initial.created ready.initial.credential result.2 := by
  apply program configuration ready.initial.created ready.initial.credential correct ready.initial.public.serverKeyId bounds bit work _ result _ supported
  refine ⟨⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootServerOriginsExecution.cold
    configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootBeaconOriginsExecution.cold
      configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned⟩, ?_⟩
  intro snapshot present
  cases present

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.source_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.source_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.initialized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestOrigins.initialized
