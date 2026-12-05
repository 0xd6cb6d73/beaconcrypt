-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool
/-! The four guards of the concrete live forward-secrecy witness (`LiveFsWitness.witness`) never remove a run the adversary's budget allows. After reading the head test snapshot, its selected live kernel and its KEM link, the witness checks that the snapshot is on the handle of the ledger's first admitted test, that the kernel's send counter is below `depthBound budget`, that the link's accept coordinate is below `budget.accept`, and that its KEM creation coordinate is below `budget.capacity`. On every supported initialized run of the root/test-instrumented record model by a client respecting the live budget, with exactly one admitted test, each of these checks holds: the first by `LiveFsAdequacyLedger.test_guard`, the second by `LiveFsCeilingTrace.depth_lt`, the third by `LiveFsAdequacyLedger.accept_lt` and the fourth by `LiveFsAdequacyPool.creation_lt`, each applied to the head snapshot. Hence (`guards`) the witness exists whenever the head snapshot has a selected kernel and a KEM link, and (`witness_none_iff`) the witness is missing exactly when there is no test snapshot, the tested owner has no selected live kernel, or the tested handle is not KEM-linked. These are operational facts of the actual source execution, not cryptographic bounds. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacy
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open PqxdhDeploymentInterface (Budget)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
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
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel (State Spec)
variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
variable [AdapterServerConstructorPrimitive.Standard]
variable (objects : AdapterServerConstructorObjects.Leaves configuration.views) (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract configuration.generator configuration.view
  setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (identityIndex : Nat) (identifier : U64) (rng : R)

/-- No witness guard removes a run: on every supported initialized record run of a client respecting the live budget with exactly one admitted test, if the head test snapshot has a selected live kernel and a KEM link, the concrete witness exists. -/
theorem guards (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (single : RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest result.2.1) (h : History source KemSK)
    (snapshot : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Snapshot (n := n) configuration
      ready.initial.created ready.initial.credential)
    (head : result.2.2.2.head? = some snapshot)
    (origin : RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow.Origin)
    (current : ratchet.concrete.ConcreteRatchetKernel)
    (chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created
      ready.initial.credential snapshot = some (origin, current))
    (linked : RegistrationNativePlatformPublicAdapterLiveFsWitness.Link)
    (linkFound : RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink configuration ready.initial.created
      ready.initial.credential result.2.1.ledger.transcript snapshot = some linked) :
    ∃ w, RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration ready.initial.created ready.initial.credential
      budget (result.1, result.2.1) result.2.2 h = some w := by
  have present : snapshot ∈ result.2.2.2 := by
    cases listed : result.2.2.2 with
    | nil => simp [listed] at head
    | cons first rest =>
      simp only [listed, List.head?_cons, Option.some.injEq] at head
      subst head
      exact List.mem_cons_self
  have tested := RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.test_guard configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode work result supported single
    snapshot present
  have depth := RegistrationNativePlatformPublicAdapterLiveFsCeilingTrace.depth_lt configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode budget qRead work bounded result
    supported snapshot present origin current chosen
  have accept := RegistrationNativePlatformPublicAdapterLiveFsAdequacyLedger.accept_lt configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode budget qRead work bounded result
    supported snapshot present linked linkFound
  have creation := RegistrationNativePlatformPublicAdapterLiveFsAdequacyPool.creation_lt configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode budget qRead work bounded result
    supported snapshot present linked linkFound
  simp only [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, Option.bind_eq_bind, head, Option.bind_some, chosen,
    linkFound, tested, depth, accept, creation, ↓reduceIte, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- The witness is missing only for structural reasons: on every supported initialized record run of a client respecting the live budget with exactly one admitted test, the concrete witness is `none` exactly when there is no test snapshot, the head snapshot's tested owner has no selected live kernel, or its handle is not KEM-linked. -/
theorem witness_none_iff (previous : P)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup configuration.generator configuration.view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (bounds : PqxdhDeploymentInterface.FreshBounds) (mode : PqxdhDeploymentInterface.Mode)
    (budget : Budget) (qRead : Nat)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A)
    (bounded : RegistrationNativePlatformPublicAdapterLiveFsEvents.LiveRespects (source := source) (KemSK := KemSK) mode budget qRead work)
    (result : A × State (n := n) configuration ready.initial.created ready.initial.credential)
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.handler configuration ready.initial.created ready.initial.credential correct
        ready.initial.public.serverKeyId bounds mode) work).run
          (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordSource.initial
            configuration objects ensureInit serverEd identityIndex identifier rng previous packet ready returned)))
    (single : RegistrationNativePlatformPublicAdapterLiveFsEvents.SingleTest result.2.1) (h : History source KemSK) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.witness configuration ready.initial.created ready.initial.credential
      budget (result.1, result.2.1) result.2.2 h = none ↔
      (result.2.2.2.head? = none ∨ ∃ snapshot, result.2.2.2.head? = some snapshot ∧
        (RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created
          ready.initial.credential snapshot = none ∨
          RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink configuration ready.initial.created ready.initial.credential
            result.2.1.ledger.transcript snapshot = none)) := by
  constructor
  · intro missing
    cases listed : result.2.2.2.head? with
    | none => exact Or.inl rfl
    | some snapshot =>
      refine Or.inr ⟨snapshot, rfl, ?_⟩
      cases chosen : RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created
          ready.initial.credential snapshot with
      | none => exact Or.inl rfl
      | some found =>
        cases linkFound : RegistrationNativePlatformPublicAdapterLiveFsWitness.snapshotLink configuration ready.initial.created
            ready.initial.credential result.2.1.ledger.transcript snapshot with
        | none => exact Or.inr rfl
        | some linked =>
          obtain ⟨w, present⟩ := guards configuration correct objects ensureInit serverEd identityIndex identifier rng previous packet ready returned bounds mode budget qRead work bounded result supported single h snapshot listed found.1 found.2
            chosen linked linkFound
          rw [present] at missing
          cases missing
  · rintro (empty | ⟨snapshot, head, absent | unlinked⟩)
    · simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, empty]
    · simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, head, absent]
    · cases RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTarget.selected configuration ready.initial.created
          ready.initial.credential snapshot <;>
        simp [RegistrationNativePlatformPublicAdapterLiveFsWitness.witness, head, unlinked]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacy.guards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacy.guards

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacy.witness_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsAdequacy.witness_none_iff
