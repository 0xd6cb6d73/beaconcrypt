-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemInterface

/-! Live KEM source implementation and its per-query laws (forward-secrecy lane, KEM-first root route).

The archival KEM-first route compiles every current low source callback to a client of the ordinary indexed KEM service and proves, per callback, that the unchanged archival service implementation reproduces the native core step (`ArchivalKemSource.query`). The live forward-secrecy game additionally lets the adversary read private fields of the running protocol state. This module extends that construction with the read case:

- `liveFree` compiles a live query: an original low callback to the archival `ArchivalKemSource.free` client, and a read to the routed read program `LiveFsKemInterface.readProgram` (one `get`, plus a pool `reveal` only for a live Beacon KEM field);
- `implementation` is the archival service implementation composed with `liveFree`, so it is the archival implementation plus the read case, with no new service query and no new state;
- `coreLive` is the live native core: the archival `coreModel` for low callbacks and the pure native getter `LiveDisclosureNativeFields.read` for reads.

The exact per-case laws are `low_source` (the archival lemma, verbatim) and `read_source` (the routed read law `LiveFsKemInterface.read_route`). Pool reveals append an entry to the pool's write-only analysis transcript, which the native getter does not do, so the uniform per-query law `query_source` and the work-generic law `program` hold after `normalize`, which forgets only that transcript. The transcript obliviousness lemmas (`source_oblivious`, `implementation_normalized`, `program_oblivious`) prove that no service step reads the transcript, so nothing observable is lost. Every statement holds for every query, every work and every state; there is no premise beyond the configuration and construction data and no probability term. -/

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request)
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

/-- The live source interface: the current low callbacks plus the live disclosure reads. It is definitionally `LiveDisclosureLedger.LowSpec` and `LiveDisclosureSourceModel.Spec`. -/
abbrev LiveSpec (source : RegistrationNativeMldsa.Source) (KemSK : Type) :=
  RegistrationNativePlatformPublicAdapterLowSpec.Spec + RegistrationNativePlatformPublicAdapterLiveDisclosure.Spec source KemSK

local notation "ServiceSpec" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Spec (n := n) (source := source) (E := E) (KemSK := KemSK)
local notation "Backend" => RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
local notation "Native" => RegistrationNativeExperiment.State n KemSK source

/-! ### The pool transcript is write-only -/

/-- Forget only the pool's write-only analysis transcript. -/
def normalize (before : Backend) : Backend :=
  (before.1, { before.2 with transcript := [] })

/-- No ordinary indexed KEM service step reads the pool transcript, and each step only appends to it. -/
theorem source_oblivious {κ Auxiliary : Type} (baseImpl : QueryImpl base ProbComp)
    (kem : PqxdhKemIndCca.MlKemScheme (baseSpec := base) (SK := KemSK))
    (ambient : OracleSpec κ) (other : QueryImpl ambient (StateT Auxiliary ProbComp))
    (query : (RegistrationNativeKemInterface.Spec ambient KemSK).Domain)
    (before : Auxiliary × PqxdhLiveKemBirth.Pool KemSK) :
    Prod.map id (fun state => (state.1, { state.2 with transcript := [] })) <$>
        (RegistrationNativeKemInterface.source baseImpl kem ambient other query).run before =
      Prod.map id (fun state => (state.1, { state.2 with transcript := [] })) <$>
        (RegistrationNativeKemInterface.source baseImpl kem ambient other query).run
          (before.1, { before.2 with transcript := [] }) := by
  rcases query with query | (query | key)
  · simp [RegistrationNativeKemInterface.source, StateT.run, Functor.map_map]
  · cases query with
    | create =>
      simp [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, PqxdhLiveKemBirth.created,
        PqxdhLiveKemBirth.record, StateT.run, Functor.map_map]
    | decapsulate handle ciphertext =>
      cases found : before.2.keys[handle]? <;>
        simp [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, PqxdhLiveKemBirth.record,
          StateT.run, found]
    | reveal handle =>
      simp [RegistrationNativeKemInterface.source, PqxdhLiveKemBirth.poolImpl, PqxdhLiveKemBirth.record,
        StateT.run]
  · simp [RegistrationNativeKemInterface.source, StateT.run, StateT.lift, Functor.map_map]

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations]
variable [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)

/-- The archival service implementation observed up to the pool transcript. -/
noncomputable def normalized : QueryImpl ServiceSpec (StateT Backend ProbComp) := fun query before =>
  Prod.map id normalize <$>
    (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential query).run before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Per service query, the normalised result is independent of the incoming pool transcript. -/
theorem implementation_normalized (query : (ServiceSpec).Domain) (before : Backend) :
    Prod.map id normalize <$>
        (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential query).run before =
      (normalized configuration created credential query).run (normalize before) := by
  unfold normalized RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation
    RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation normalize
  exact source_oblivious _ _ _ _ query before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Program form: the archival implementation observed up to the pool transcript is the normalised implementation started from the normalised state. -/
theorem program_normalized {Value : Type} (work : OracleComp ServiceSpec Value) (before : Backend) :
    Prod.map id normalize <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential) work).run before =
      (simulateQ (normalized configuration created credential) work).run (normalize before) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ normalize
    (implementation_normalized configuration created credential) work before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The observed result and every backend coordinate other than the pool transcript are independent of the incoming transcript. -/
theorem program_oblivious {Value : Type} (work : OracleComp ServiceSpec Value) (before : Backend) :
    Prod.map id normalize <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential) work).run before =
      Prod.map id normalize <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential) work).run
          (normalize before) := by
  rw [program_normalized configuration created credential work before,
    program_normalized configuration created credential work (normalize before)]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The routed read, observed up to the pool transcript, returns the native read and leaves the projected state unchanged. -/
theorem read_query (request : Request) (before : Native × P) :
    Prod.map id normalize <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
        (RegistrationNativePlatformPublicAdapterLiveFsKemInterface.readProgram (n := n) (E := E) created credential request)).run
          (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1,
        normalize (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before)) := by
  rw [RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_route, map_pure]
  have erased := RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed_erase request before.1
  simp only [Prod.map, id_eq, normalize, RegistrationNativePlatformPublicAdapterArchivalKemNative.project, erased]

/-! ### The live compiler, the live core and the live implementation -/

/-- The live client compiler: the archival `free` client for low callbacks, the routed read program for reads. -/
noncomputable def liveFree : QueryImpl (LiveSpec source KemSK) (OracleComp ServiceSpec)
  | .inl query => RegistrationNativePlatformPublicAdapterArchivalKemSource.free (setup := setup) (checks := checks) query
  | .inr request => RegistrationNativePlatformPublicAdapterLiveFsKemInterface.readProgram created credential request

/-- The live native core: the archival `coreModel` for low callbacks, the pure native getter for reads. -/
noncomputable def coreLive : QueryImpl (LiveSpec source KemSK) (StateT (Native × P) ProbComp)
  | .inl query => RegistrationNativePlatformPublicAdapterAuditLowModel.coreModel configuration created credential query
  | .inr request => fun before =>
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1, before)

/-- The live KEM source implementation: the unchanged archival service implementation running the live compiler, so it is the archival implementation plus the read case. -/
noncomputable def implementation : QueryImpl (LiveSpec source KemSK) (StateT Backend ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential ∘ₛ
    liveFree (setup := setup) (checks := checks) created credential

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Running a live client on the live implementation is running its compiled client on the archival implementation. -/
theorem implementation_program {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) :
    simulateQ (implementation (n := n) configuration created credential) work =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.implementation configuration created credential)
        (simulateQ (liveFree (n := n) (setup := setup) (checks := checks) created credential) work) := by
  unfold implementation
  exact QueryImpl.simulateQ_compose _ _ work

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Low callback case, exact: the archival per-callback law, verbatim. -/
theorem low_source (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain) (before : Native × P) :
    (implementation configuration created credential (.inl query)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.map id RegistrationNativePlatformPublicAdapterArchivalKemNative.project <$>
        (coreLive configuration created credential (.inl query)).run before :=
  RegistrationNativePlatformPublicAdapterArchivalKemSource.query configuration created credential query before

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- Read case, exact: the native read, with the projected state whose pool has at most recorded the reveal. -/
theorem read_source (request : Request) (before : Native × P) :
    (implementation configuration created credential (.inr request)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      pure (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request before.1,
        ((RegistrationNativeKemServerState.project before.1, before.2),
          RegistrationNativePlatformPublicAdapterLiveFsKemInterface.revealed request before.1)) :=
  RegistrationNativePlatformPublicAdapterLiveFsKemInterface.read_route created credential configuration request before

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Uniform per-query law: every live query on the live implementation is the live core step, up to the pool's write-only transcript. -/
theorem query_source (query : (LiveSpec source KemSK).Domain) (before : Native × P) :
    Prod.map id normalize <$>
        (implementation configuration created credential query).run
          (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.map id (fun state => normalize (RegistrationNativePlatformPublicAdapterArchivalKemNative.project state)) <$>
        (coreLive configuration created credential query).run before := by
  cases query with
  | inl query =>
    rw [low_source, Functor.map_map]
    rfl
  | inr request =>
    unfold implementation
    rw [QueryImpl.apply_compose]
    exact (read_query configuration created credential request before).trans (map_pure _ _).symm

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Work-generic live law: every live client over the low callbacks and reads, run on the live implementation, is the live core run, up to the pool's write-only transcript. -/
theorem program {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : Native × P) :
    Prod.map id normalize <$>
        (simulateQ (implementation configuration created credential) work).run
          (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.map id (fun state => normalize (RegistrationNativePlatformPublicAdapterArchivalKemNative.project state)) <$>
        (simulateQ (coreLive configuration created credential) work).run before := by
  have compiled := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (implementation configuration created credential)
    (fun query => simulateQ (normalized configuration created credential)
      (liveFree (setup := setup) (checks := checks) created credential query))
    normalize (fun query state => program_normalized configuration created credential _ state) work
    (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before)
  have core := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (coreLive configuration created credential)
    (fun query => simulateQ (normalized configuration created credential)
      (liveFree (setup := setup) (checks := checks) created credential query))
    (fun state => normalize (RegistrationNativePlatformPublicAdapterArchivalKemNative.project state))
    (fun query state => (query_source configuration created credential query state).symm.trans
      (program_normalized configuration created credential _ _)) work before
  exact compiled.trans core.symm

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Value form of `program`: the live implementation and the live core return the same distribution of client results. -/
theorem program_value {Value : Type} (work : OracleComp (LiveSpec source KemSK) Value) (before : Native × P) :
    Prod.fst <$> (simulateQ (implementation configuration created credential) work).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project before) =
      Prod.fst <$> (simulateQ (coreLive configuration created credential) work).run before := by
  have observed := congrArg (fun computation => Prod.fst <$> computation) (program configuration created credential work before)
  simpa only [Functor.map_map, Prod.map_fst, id_eq] using observed

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.LiveSpec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.LiveSpec

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalize

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.source_oblivious' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.source_oblivious

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.normalized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_normalized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_normalized

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_oblivious' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_oblivious

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.read_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.read_query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.liveFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.liveFree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.coreLive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.coreLive

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.implementation_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.low_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.read_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.query_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.query_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsKemSource.program_value
