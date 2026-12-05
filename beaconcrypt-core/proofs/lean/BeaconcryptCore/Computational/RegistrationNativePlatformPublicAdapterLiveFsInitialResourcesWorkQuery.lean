-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWorkQuery
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBoundsWord

/-! Public per-query work costs of the canonical initial client at the source runtime. Every ordinary public query issues one low Word command of the native class with the same index; an accepted challenge issues one Build-class low command (whatever its payload) and a refused challenge issues none; a live read issues one Word read. The record work bill already prices every native low command and every read at every complete Word state, under the resource-only cost premises of the record endpoint, so one query of the stacked initial client costs at most the price of its class. The public caps of `LiveFsInitialEvents.LiveRespects` count the queries of each class, the challenge on the Build cap, and the explicit public cap `initialQWork` is the resulting weighted sum. No adversary-chosen value enters a cost. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork
open RegistrationNativePlatformPublicAdapterLiveFsHandleWork (cfgAt coreCost lowKind readCost low_client_cost
  read_query_cost)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (wordH initializedRuntime StateH)
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (Low StateG VSpec ReadReply readK lowG)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (StateGI initialG lowViewG lowG_lowViewG readT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxBounds (initialKind initialCap)
open RegistrationNativePlatformPublicAdapterLiveFsInitialEvents (LiveRespects publicKind)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)

variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I R Error Value : Type}
variable {base : OracleSpec I}
local notation "Combined" => RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)

/-- The public class of one initial query: the native class of its single low command for ordinary queries, the Build class for every challenge (accepted or refused, whatever its payloads), and `none` for a live read. -/
def initialQueryKind : (Combined).Domain → Option (Fin 12)
  | .inl (.inl ordinary) => some (lowKind (.inl ordinary))
  | .inl (.inr (.build session _ _)) => some (lowKind (.inl (.inr (.build session none))))
  | .inr _ => none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialQueryKind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialQueryKind

/-- Public price of one initial query class: the record price of one native low command of that class, and the record read price for a live read. -/
def initialCost (qSign qKeygen qEncap : Nat) (caps : RegistrationNativePlatformPublicExternalCaps.Caps) :
    Option (Fin 12) → Nat
  | none => readCost
  | some kind => coreCost qSign qKeygen qEncap caps kind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialCost' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialCost

/-- Public count of one initial query class: the original public cap of the class with the same index (the challenge shares the Build cap), and the read cap for live reads. -/
def initialQueryCap (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat) : Option (Fin 12) → Nat
  | none => qRead
  | some kind => initialCap budget kind

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialQueryCap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialQueryCap

/-- Explicit public work cap of the initial client: every native class priced at its record cost times the public cap of the class with the same index, the accepted challenge priced as a Build, plus the read cap times the read price. -/
def initialQWork (budget : PqxdhDeploymentInterface.Budget) (qRead qSign qKeygen qEncap : Nat)
    (caps : RegistrationNativePlatformPublicExternalCaps.Caps) : Nat :=
  (∑ index : Fin 12, coreCost qSign qKeygen qEncap caps index * initialCap budget index) + qRead * readCost

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialQWork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initialQWork

private theorem ordinary_kind (ordinary : RegistrationNativePlatformPublicAdapterInitialPayloadInterface.OrdinarySpec.Domain)
    (index : Fin 12) :
    lowKind (.inl ordinary) = index ↔
      publicKind (source := source) (KemSK := KemSK) (initialKind index) (.inl (.inl ordinary)) = true := by
  have same := RegistrationNativeLedgerCaps.core_class (RegistrationNativePlatformPublicAdapterInterface.nativeCore ordinary)
  simp only [lowKind, publicKind, decide_eq_true_eq, RegistrationNativePlatformPublicAdapterInitialPayloadInterface.queryClass,
    RegistrationNativePlatformPublicAdapterLowSpec.nativeQuery, initialKind, Fin.ext_iff, Fin.val_castLE]
  rw [same]

private theorem build_kind (session : Nat) (left right : Slice U8) (index : Fin 12) :
    lowKind (.inl (.inr (.build session none))) = index ↔
      publicKind (source := source) (KemSK := KemSK) (initialKind index) (.inl (.inr (.build session left right))) = true := by
  simp only [lowKind, publicKind, decide_eq_true_eq, initialKind, Fin.ext_iff, Fin.val_castLE]
  exact Iff.rfl

/-- The original public caps and read cap bound the initial queries of every public class, with every challenge counted on the Build cap. -/
theorem initial_query_classes (budget : PqxdhDeploymentInterface.Budget) (qRead : Nat)
    (work : OracleComp (Combined) Value) (bounded : LiveRespects budget qRead work) (kind : Option (Fin 12)) :
    work.IsQueryBoundP (fun query => initialQueryKind (source := source) (KemSK := KemSK) query = kind)
      (initialQueryCap budget qRead kind) := by
  cases kind with
  | none =>
    have same : (fun query : (Combined).Domain => initialQueryKind (source := source) (KemSK := KemSK) query = none) =
        (fun query => query.isRight = true) := by
      funext query
      rcases query with (ordinary | challenge) | request
      · simp [initialQueryKind]
      · cases challenge
        simp [initialQueryKind]
      · simp [initialQueryKind]
    simpa only [same, initialQueryCap] using bounded.2
  | some index =>
    have same : (fun query : (Combined).Domain =>
        initialQueryKind (source := source) (KemSK := KemSK) query = some index) =
        (fun query => publicKind (source := source) (KemSK := KemSK) (initialKind index) query = true) := by
      funext query
      rcases query with (ordinary | challenge) | request
      · simp only [initialQueryKind, Option.some.injEq]
        exact propext (ordinary_kind ordinary index)
      · cases challenge with
        | build session left right =>
          simp only [initialQueryKind, Option.some.injEq]
          exact propext (build_kind session left right index)
      · simp [initialQueryKind, publicKind]
    simpa only [same, initialQueryCap, initialCap] using bounded.1 (initialKind index)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_query_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_query_classes

private theorem sim_map_pure {ι κ S α β : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    (impl : QueryImpl spec (StateT S (OracleComp target))) (first : OracleComp spec α) (after : α → β)
    (bound : Nat) (word : S) (head : ((simulateQ impl first).run word).IsTotalQueryBound bound) :
    ((simulateQ impl (first >>= fun value => pure (after value))).run word).IsTotalQueryBound bound := by
  rw [bind_pure_comp, simulateQ_map, StateT.run_map]
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using head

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
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
variable (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)

private theorem readK_cost (index : Nat) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (core : StateG Handle source KemSK) (reply : ReadReply source KemSK) (before : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      (readK (ObsT := List (Option Handle)) refused request core reply)).run before).IsTotalQueryBound 0 := by
  cases reply with
  | policy => trivial
  | stopped => trivial
  | value reply => trivial
  | kem handle =>
    cases handle with
    | none => trivial
    | some handle =>
      by_cases same : refused = some handle
      all_goals simp only [readK, same, ↓reduceIte]
      all_goals trivial

/-- One transcript-parametric initial read makes at most one cell request at the source runtime, at every complete state. -/
theorem initial_read_cost (index : Nat) (transcript : List PqxdhDeploymentInterface.Entry) (refused : Option Nat)
    (request : RegistrationNativePlatformPublicAdapterLiveDisclosure.Request)
    (core : StateG Handle source KemSK) (word : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      ((readT (ObsT := List (Option Handle)) transcript refused request).run core)).run word).IsTotalQueryBound readCost := by
  change ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
    ((VSpec Handle (List (Option Handle)) source KemSK).query (.read transcript request) >>=
      readK refused request core)).run word).IsTotalQueryBound readCost
  erw [OracleComp.run_simulateQ_query_bind]
  exact isTotalQueryBound_bind (n₁ := readCost) (n₂ := 0)
    (read_query_cost configuration target ready prepared index transcript request word)
    (fun result => readK_cost configuration target ready prepared index refused request core result.1 result.2)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_read_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_read_cost

variable (caps : RegistrationNativePlatformPublicExternalCaps.Caps)
variable (allocation : ∀ buffer capacity, configuration.allocateJoin buffer capacity = configuration.reserveFrame capacity.val)
variable (qSign qKeygen qEncap : Nat)
variable (signing : ∀ key request, (source.sign key request).IsTotalQueryBound qSign)
variable (keygenBound : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
variable (encapBound : ∀ key, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
  (setup.kem.encaps key)).IsTotalQueryBound qEncap)
variable (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem)
variable (registrationBound : ∀ previous, (configuration.reserveRegistration.run previous).IsTotalQueryBound caps.registration)
variable (peerBound : ∀ previous, (configuration.reservePeer.run previous).IsTotalQueryBound caps.peer)
variable (bytesBound : ∀ amount previous, ((configuration.reserveFrame amount).run previous).IsTotalQueryBound caps.bytes)
variable (packetsBound : ∀ amount previous, ((configuration.reservePackets amount).run previous).IsTotalQueryBound caps.packet)
include allocation signing keygenBound encapBound functional registrationBound peerBound bytesBound packetsBound

/-- The view-capturing low callback of an accepted challenge has the record allowance of its low command at every state. -/
theorem initial_view_cost (index : Nat) (query : Low.Domain)
    (core : StateG Handle source KemSK) (word : StateH n source P KemSK) :
    ((simulateQ (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target)
      ((lowViewG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last none query).run core)).run
        word).IsTotalQueryBound (coreCost qSign qKeygen qEncap caps (lowKind query)) := by
  have low := low_client_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound
    encapBound functional registrationBound peerBound bytesBound packetsBound index none query core word
  rw [← lowG_lowViewG, simulateQ_map, StateT.run_map] at low
  simpa only [IsTotalQueryBound, isQueryBound_map_iff] using low

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_view_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_view_cost

/-- One query of the stacked initial client at the source runtime costs at most the public price of its class, at every complete client-and-Word state: an ordinary query its native class, an accepted challenge one Build, a refused challenge nothing, and a live read one cell request. -/
theorem initial_query_cost (index : Nat) (bit : Bool) (query : (Combined).Domain)
    (before : StateGI Handle source KemSK × StateH n source P KemSK) :
    ((stack (initialG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last (some target.2.val) bit)
      (wordH (initializedRuntime (cfgAt configuration target ready prepared) ready.initial) index target) query).run
        before).IsTotalQueryBound (initialCost qSign qKeygen qEncap caps
          (initialQueryKind (source := source) (KemSK := KemSK) query)) := by
  rcases before with ⟨core, word⟩
  rw [RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_apply]
  simp only [IsTotalQueryBound, isQueryBound_map_iff]
  rcases query with (ordinary | challenge) | request
  · exact sim_map_pure _ ((lowG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last none
        (.inl ordinary)).run core.core) _ _ word
      (low_client_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound
        encapBound functional registrationBound peerBound bytesBound packetsBound index none (.inl ordinary) core.core word)
  · cases challenge with
    | build session left right =>
      simp only [StateT.run, initialG]
      split
      · exact sim_map_pure _ ((lowViewG RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots.last none
            (.inl (.inr (.build session (some (if bit then right else left)))))).run core.core) _ _ word
          (initial_view_cost configuration target ready prepared caps allocation qSign qKeygen qEncap signing keygenBound
            encapBound functional registrationBound peerBound bytesBound packetsBound index
            (.inl (.inr (.build session (some (if bit then right else left))))) core.core word)
      · trivial
  · exact sim_map_pure _ ((readT (ObsT := List (Option Handle))
        (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix core.transcript)
        (some target.2.val) request).run core.core) _ _ word
      (initial_read_cost configuration target ready prepared index _ (some target.2.val) request core.core word)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_query_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork.initial_query_cost

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialResourcesWork
