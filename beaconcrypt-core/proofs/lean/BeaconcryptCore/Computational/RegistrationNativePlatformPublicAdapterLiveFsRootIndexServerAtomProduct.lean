-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtomGeneric
/-! Server case of the tested-root coverage law `TagCover`, part 3 (uniform side of the coupling): every supported run of the tagged uniform client `taggedUniform` is the projection of a supported run of the product world `productRun` (`ProductTagged`).

The tagged uniform client runs the tagged client stack over the indexed Expand Word service in `OracleComp RootSpec` and interprets the root oracle afterwards by the uniform root oracle `PqxdhCorrelatedExpandHybrid.uniformImpl`; the product world runs the same tagged client stack directly over the producer monitor `LiveFsCellKernelTypedProducerSelected.service` in `ProbComp`. The proof brings both to one base monad and one Word service.

- Generic lift (`wrapper_lift`, `program_lift`, `word_lift`, `client_lift`): for any Word service `S` over an oracle monad and any inner handler `h` of that oracle, running the whole client stack over the tagged Word service of `S` and then `h` is the client stack over the tagged Word service of the stacked service `stack S h`, whose state carries the handler state next to the Word state; reports and token tags are unchanged because the trace is read from the Word component only.
- `producer_uniform`: per indexed query, the producer monitor erases, along the state projection that keeps the Word/native trace state and the memo cache, to `stack expandService uniformImpl`. The chain is the library one: producer records and receipts are deterministic observers (`TypedProducerIndexed.query_erase`, `ArchivalWordRetained.program_erase`), the witness root with its private memo roster and reference trace erases to the uniform root (`WitnessWordPair.model_program_source`), and the RootModel service with the uniform root is exactly the uniform interpretation of `ArchivalWordModeExpand.family`, hence of `expandService` (`ArchivalWordUniformRoot.program`).
- `product_uniform`: the exact distribution equation: for every candidate secret and every private memo roster, `taggedUniform` is the image of `productRun` under the map that keeps the adversary output, the tagged client state and the token table, projects the producer-monitor state to the Word/native trace state, and reads the uniform cache off the memo cache. The initial states agree: the cold Word state, the cold memo store with the empty cache, no receipts and no producer records project to the cold Word state with the empty uniform cache.
- `product_tagged`: `ProductTagged`, by `support_map`. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open ratchet (RatchetChain)
open PqxdhKemIndCca
open PqxdhCorrelatedExtractFamily (Message)
open PqxdhCorrelatedExpand (RootSpec)
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
open RegistrationNativePlatformPublicAdapterArchivalWordRootTrace (WordRead)
open RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed (Spec)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord (Report TagSpec report tokenUpdate)
open RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient (RootT ObsT tagView lastOf wordT)
open RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore (ClientState Policy)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply stack_run)

section Lift
variable {n : Nat} {KemSK P : Type} {source : RegistrationNativeMldsa.Source}
variable {σ C ι' : Type} {spec' : OracleSpec ι'} {m : Type → Type} [Monad m] [LawfulMonad m]
variable (S : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT σ (OracleComp spec')))
variable (trace : σ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
variable (h : QueryImpl spec' (StateT C m))
variable (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
variable (credential : RegistrationNativeMldsa.Credential source) (policy : Policy n source)

local notation "forgetT" => RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagWord.forget (n := n) (source := source) (KemSK := KemSK)

omit [LawfulMonad m] in
private theorem wrapper_runL {τ : Type} {m' : Type → Type} [Monad m']
    (S₀ : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT τ m'))
    (trace₀ : τ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : τ × (Nat → Option Message)) :
    (wrapperP S₀ trace₀ query).run s =
      (fun z => ((z.1, report (trace₀ s.1) (trace₀ z.2)), (z.2, tokenUpdate query z.1 (report (trace₀ s.1) (trace₀ z.2)) s.2))) <$>
        (S₀ query).run s.1 := rfl

/-- Running the wrapper over `S` under an inner handler `h` is the wrapper over the stacked service `stack S h`, up to moving the handler state next to the Word state. -/
theorem wrapper_lift (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (s : σ) (t : Nat → Option Message) (k : C) :
    Prod.map id (fun x : (σ × (Nat → Option Message)) × C => ((x.1.1, x.2), x.1.2)) <$>
        (stack (wrapperP S trace) h query).run ((s, t), k) =
      (wrapperP (stack S h) (fun x : σ × C => trace x.1) query).run ((s, k), t) := by
  rw [stack_apply, wrapper_runL, simulateQ_map, StateT.run_map, Functor.map_map, Functor.map_map, wrapper_runL, stack_apply,
    Functor.map_map]
  rfl

/-- The same lift for every program over the wrapper. -/
theorem program_lift {α : Type} (work : OracleComp (TagSpec (n := n) (source := source) (KemSK := KemSK)) α)
    (s : σ) (t : Nat → Option Message) (k : C) :
    Prod.map id (fun x : (σ × (Nat → Option Message)) × C => ((x.1.1, x.2), x.1.2)) <$>
        (simulateQ (stack (wrapperP S trace) h) work).run ((s, t), k) =
      (simulateQ (wrapperP (stack S h) (fun x : σ × C => trace x.1)) work).run ((s, k), t) :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq (stack (wrapperP S trace) h) (wrapperP (stack S h) (fun x : σ × C => trace x.1))
    (fun x : (σ × (Nat → Option Message)) × C => ((x.1.1, x.2), x.1.2)) (fun q x => wrapper_lift S trace h q x.1.1 x.1.2 x.2) work ((s, t), k)

omit [LawfulMonad m] in
private theorem view_runL {τ : Type} {m' : Type → Type} [Monad m']
    (S₀ : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT τ m'))
    (trace₀ : τ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK)) (s : τ × (Nat → Option Message)) :
    (wordTG S₀ trace₀ created credential policy .view).run s = (fun z : View RatchetChain × (τ × (Nat → Option Message)) =>
      (tagView z.2.2 z.1, z.2)) <$> (simulateQ (wrapperP S₀ trace₀) (simulateQ forgetT (lower created credential policy .view))).run s := rfl

omit [LawfulMonad m] in
private theorem low_runL {τ : Type} {m' : Type → Type} [Monad m']
    (S₀ : QueryImpl (Spec (n := n) (source := source) (KemSK := KemSK)) (StateT τ m'))
    (trace₀ : τ → List (WordRead (Native (n := n) (source := source) (P := P)) KemSK))
    (parsed : Nat) (query : Low.Domain) (s : τ × (Nat → Option Message)) :
    (wordTG S₀ trace₀ created credential policy (.low parsed query)).run s =
      (fun z : ((Low.Range query × Obs) × Report) × (τ × (Nat → Option Message)) =>
        ((z.1.1.1, (z.1.1.2, z.1.2)), z.2)) <$> (wrapperP S₀ trace₀ (.inl (.inl (parsed, query)))).run s := rfl

/-- The tagged Word service over `S` under an inner handler `h` is the tagged Word service over `stack S h`, per query, up to moving the handler state. -/
theorem word_lift (query : (VSpec RootT ObsT source KemSK).Domain) (s : σ) (t : Nat → Option Message) (k : C) :
    Prod.map id (fun x : (σ × (Nat → Option Message)) × C => ((x.1.1, x.2), x.1.2)) <$>
        (stack (wordTG S trace created credential policy) h query).run ((s, t), k) =
      (wordTG (stack S h) (fun x : σ × C => trace x.1) created credential policy query).run ((s, k), t) := by
  cases query with
  | view =>
    rw [stack_apply, view_runL, simulateQ_map, StateT.run_map, stack_run, view_runL, ← program_lift S trace h, Functor.map_map,
      Functor.map_map, Functor.map_map, Functor.map_map]
    rfl
  | low parsed query =>
    rw [stack_apply, low_runL, simulateQ_map, StateT.run_map, low_runL, ← wrapper_lift S trace h, Functor.map_map, Functor.map_map,
      Functor.map_map, stack_apply, Functor.map_map]
    rfl
  | read transcript request =>
    rw [stack_apply, show (wordTG S trace created credential policy (.read transcript request)).run (s, t) =
      (simulateQ (wrapperP S trace) (simulateQ forgetT (lower created credential policy (.read transcript request)))).run (s, t) from rfl,
      show (wordTG (stack S h) (fun x : σ × C => trace x.1) created credential policy (.read transcript request)).run ((s, k), t) =
      (simulateQ (wrapperP (stack S h) (fun x : σ × C => trace x.1))
        (simulateQ forgetT (lower created credential policy (.read transcript request)))).run ((s, k), t) from rfl,
      stack_run, ← program_lift S trace h]
    simp only [Functor.map_map]
    rfl
  | kem handle =>
    rw [stack_apply, show (wordTG S trace created credential policy (.kem handle)).run (s, t) =
      (simulateQ (wrapperP S trace) (simulateQ forgetT (lower created credential policy (.kem handle)))).run (s, t) from rfl,
      show (wordTG (stack S h) (fun x : σ × C => trace x.1) created credential policy (.kem handle)).run ((s, k), t) =
      (simulateQ (wrapperP (stack S h) (fun x : σ × C => trace x.1))
        (simulateQ forgetT (lower created credential policy (.kem handle)))).run ((s, k), t) from rfl,
      stack_run, ← program_lift S trace h]
    simp only [Functor.map_map]
    rfl

/-- A whole client stack over the tagged Word service of `S`, run under the inner handler `h`, is the client stack over the tagged Word service of `stack S h`, up to moving the handler state. -/
theorem client_lift {ιA : Type} {A : OracleSpec ιA} {τ : Type}
    (client : QueryImpl A (StateT τ (OracleComp (VSpec RootT ObsT source KemSK)))) {α : Type} (oa : OracleComp A α)
    (c : τ) (s : σ) (t : Nat → Option Message) (k : C) :
    (simulateQ h ((simulateQ (stack client (wordTG S trace created credential policy)) oa).run (c, (s, t)))).run k =
      (fun p : α × (τ × ((σ × C) × (Nat → Option Message))) => ((p.1, (p.2.1, (p.2.2.1.1, p.2.2.2))), p.2.2.1.2)) <$>
        (simulateQ (stack client (wordTG (stack S h) (fun x : σ × C => trace x.1) created credential policy)) oa).run (c, ((s, k), t)) := by
  have outer : ∀ {ρ : Type} (W : QueryImpl (VSpec RootT ObsT source KemSK) (StateT ρ (OracleComp spec'))) (x : ρ),
      (simulateQ (stack client W) oa).run (c, x) =
        (fun z : (α × τ) × ρ => (z.1.1, (z.1.2, z.2))) <$> (simulateQ W ((simulateQ client oa).run c)).run x := by
    intro ρ W x
    rw [stack_run, Functor.map_map]
    exact (id_map _).symm
  have outer' : ∀ {ρ : Type} (W : QueryImpl (VSpec RootT ObsT source KemSK) (StateT ρ m)) (x : ρ),
      (simulateQ (stack client W) oa).run (c, x) =
        (fun z : (α × τ) × ρ => (z.1.1, (z.1.2, z.2))) <$> (simulateQ W ((simulateQ client oa).run c)).run x := by
    intro ρ W x
    rw [stack_run, Functor.map_map]
    exact (id_map _).symm
  have inner := OracleComp.map_run_simulateQ_eq_of_query_map_eq (stack (wordTG S trace created credential policy) h)
    (wordTG (stack S h) (fun x : σ × C => trace x.1) created credential policy)
    (fun x : (σ × (Nat → Option Message)) × C => ((x.1.1, x.2), x.1.2))
    (fun q x => word_lift S trace h created credential policy q x.1.1 x.1.2 x.2) ((simulateQ client oa).run c) ((s, t), k)
  rw [outer, outer', simulateQ_map, StateT.run_map, stack_run, ← inner]
  simp only [Functor.map_map]
  rfl

end Lift

section Product
variable {n : Nat} {I KemSK P E R Error : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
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

variable [AdapterServerConstructorPrimitive.Standard]
variable (identityIndex : Nat) (identifier : U64) (rng : R)
variable {Value : Type}
variable (bounds : PqxdhDeploymentInterface.FreshBounds)
variable (adversary : RegistrationNativeExperiment.Public → OracleComp (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordModel.Spec
  (source := source) (KemSK := KemSK) .P) Value)
variable (budget : PqxdhDeploymentInterface.Budget) (previous : P)

local notation "Session" => RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget
local notation "Ready" => AdapterServerConstructorInitialized.Ready n KemSK R source
local notation "Prepared" => RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared
local notation "LibState" => (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.State (n := n) (source := source) (P := P) (KemSK := KemSK)
  (Cache := RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State × RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRootTrace.Trace) ×
  RegistrationNativePlatformPublicAdapterArchivalWordReceipts.State) × List RegistrationNativePlatformPublicAdapterLiveFsCellKernelProducerMonitor.Entry

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- Per indexed query, the producer monitor erases (forget producer records, receipts, the private memo roster and the reference trace) to the indexed Expand Word service run under the uniform root oracle, with the uniform cache as the memo cache. -/
theorem producer_uniform (created : PqxdhLiveServerConstruction.Created (Array Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK))
    (publicKey : MlKem768PublicKey) (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret) (selectedAccept : Nat)
    (query : (Spec (n := n) (source := source) (KemSK := KemSK)).Domain) (x : LibState) :
    Prod.map id (fun x : LibState => (x.1.1.1, x.1.1.2.1.cache)) <$>
        (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration created credential
          selected pairs publicKey challenge candidate selectedAccept query).run x =
      (stack (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks
          (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
          selected pairs publicKey challenge selectedAccept) PqxdhCorrelatedExpandHybrid.uniformImpl query).run (x.1.1.1, x.1.1.2.1.cache) := by
  have first : Prod.map id Prod.fst <$> (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration
      created credential selected pairs publicKey challenge candidate selectedAccept query).run x = _ :=
    RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase configuration created credential
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query) query x
  have second := RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase
    (RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service setup
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
      selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.root setup.hmac)
      (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query) x.1
  have third := RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_program_source setup
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query) x.1.1
  have fourth := RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.program setup
    (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration created credential)
    selected pairs publicKey challenge candidate (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query)
    (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query) x.1.1.1 x.1.1.2.1.cache
  calc _ = Prod.map id RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.projectModel <$>
        (Prod.map id Prod.fst <$> (Prod.map id Prod.fst <$> (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service
          configuration created credential selected pairs publicKey challenge candidate selectedAccept query).run x)) := by
          simp only [Functor.map_map]
          rfl
    _ = _ := by rw [first, second, third]
    _ = _ := by
      rw [stack_apply]
      erw [fourth]
      rw [Functor.map_map]
      exact (id_map _).symm

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] [AdapterServerConstructorPrimitive.Standard] in
/-- The tagged uniform run is exactly the image of the product run (for every candidate secret and memo roster): the adversary output, the tagged client state and the token table are kept, the producer-monitor state is projected to the Word/native trace state, and the uniform cache is the memo cache. -/
theorem product_uniform (ready : Ready) (σ : Session) (prepared : Prepared KemSK) (candidate : MlKemSharedSecret)
    (roots : RegistrationNativePlatformPublicAdapterArchivalRootReference.Roots) :
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.taggedUniform configuration bounds adversary budget previous ready σ prepared =
      (fun p => ((p.1, (p.2.1, (p.2.2.1.1.1.1, p.2.2.2))), p.2.2.1.1.1.2.1.cache)) <$>
        productRun configuration bounds adversary budget previous ready σ prepared candidate roots := by
  have lifted := client_lift (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
      σ.2.val prepared.pairs prepared.publicKey prepared.challenge σ.1.val) (fun s => s.2.2) PqxdhCorrelatedExpandHybrid.uniformImpl
    ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    (ledgerG lastOf setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val)) (adversary ready.initial.public)
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initialT
    (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold (KemSK := KemSK)
      (RegistrationNativeKemServerState.project ready.initial.state, previous)) (fun _ => none) ∅
  have moved := stack_transport (stack (RegistrationNativePlatformPublicAdapterLiveFsIndexedWord.expandService setup checks
      (RegistrationNativePlatformPublicAdapterArchivalRootKemSource.baseOther (n := n) configuration ready.initial.created ready.initial.credential)
      σ.2.val prepared.pairs prepared.publicKey prepared.challenge σ.1.val) PqxdhCorrelatedExpandHybrid.uniformImpl)
    (fun x => x.1.2.2) ready.initial.created ready.initial.credential
    (RegistrationNativePlatformPublicAdapterLiveFsClientStopRule.clientStop ready.initial.created ready.initial.credential σ)
    (RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerSelected.service configuration ready.initial.created
      ready.initial.credential σ.2.val prepared.pairs prepared.publicKey prepared.challenge candidate σ.1.val)
    (fun x : LibState => (x.1.1.1, x.1.1.2.1.cache))
    (producer_uniform configuration ready.initial.created ready.initial.credential σ.2.val prepared.pairs prepared.publicKey
      prepared.challenge candidate σ.1.val)
    (fun x : LibState => x.1.1.1.2.2) rfl
    (ledgerG lastOf setup.source.crypto ready.initial.public.serverKeyId bounds (some σ.2.val)) (adversary ready.initial.public)
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.initialT
    ((((((RegistrationNativeKemServerState.project ready.initial.state, previous), ((RegistrationNativeSecretWordKemPool.empty, none), [])),
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.cold ∅ roots, [])), ⟨none, none, []⟩), []), fun _ => none)
  unfold RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.taggedUniform
    RegistrationNativePlatformPublicAdapterLiveFsRootIndexTagClient.taggedStack
  rw [wordT_generic, lifted]
  erw [← moved]
  rw [Functor.map_map]
  rfl

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- `ProductTagged`: every supported tagged uniform run is the projection of a supported product run (any candidate secret and memo roster serve as witnesses). -/
theorem product_tagged : ProductTagged (n := n) configuration identityIndex identifier rng bounds adversary budget previous := by
  intro packet ready _ σ prepared _ y hy
  refine ⟨List.Vector.replicate 32 0, fun _ => default, ?_⟩
  rw [product_uniform configuration bounds adversary budget previous ready σ prepared (List.Vector.replicate 32 0) (fun _ => default),
    support_map] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  exact ⟨p, hp, rfl, rfl⟩

end Product

#guard_full_output_values client_lift includes [word_lift, RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run]
#guard_full_output_values word_lift includes [program_lift, wrapper_lift]
#guard_full_output_values producer_uniform includes [RegistrationNativePlatformPublicAdapterLiveFsCellKernelTypedProducerIndexed.query_erase,
  RegistrationNativePlatformPublicAdapterArchivalWordRetained.program_erase,
  RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessWordPair.model_program_source,
  RegistrationNativePlatformPublicAdapterArchivalWordUniformRoot.program]
#guard_full_output_values product_uniform includes [client_lift, producer_uniform, stack_transport, wordT_generic]
#guard_full_output_values product_tagged includes [product_uniform]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapper_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.wrapper_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.program_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.program_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.word_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.word_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.client_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.client_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.producer_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.producer_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_tagged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootIndexServerAtom.product_tagged
