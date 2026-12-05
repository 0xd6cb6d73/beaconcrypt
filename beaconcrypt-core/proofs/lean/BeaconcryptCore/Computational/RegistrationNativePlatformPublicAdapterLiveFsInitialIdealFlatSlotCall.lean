-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot

/-! The one-call slot property of the flattened initial run, reduced to the Word. The admitted challenge is one view query of the counted Word followed by one Build query whose session is the session of the challenge, and the captured root of the challenge is the token handle of that session in the view. So the one-call slot property needs no invariant of the flattened handler: it holds at every state as soon as the counted Word satisfies `BuildClear`, which says that a Build of a session whose viewed token handle is the hidden root, run right after the view, adds no known-key seal and no produced frame.

Why `BuildClear` is the right Word property, and why no earlier adversary activity can break it: the Word's Build takes the session token once (the stored session becomes empty), resolves its root reference through the same root table the view reads, and derives the first Server send chain from that root handle alone (`initialChainsH .root` is chain 0 of the Server-to-Beacon lineage). The first record is therefore always sealed with the material of cell 0 of the Server-to-Beacon lineage, which is the hidden cell of the initial route, whatever happened before in the run. The Build path never appends to the produced-frame journal; only record sends and receives do. `BuildClear` itself is a statement about the Word's Build internals and is not proved in this module.

`slot_call_of_build` derives the slot property from `BuildClear` with the trivial invariant, and `challenge_slot_of_build` gives the whole-run conclusion "a winning result has a clear escape receipt" from `BuildClear` at every sampled startup world. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall
open RegistrationNativePlatformPublicAdapterLiveFsCtxSlot
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Session)
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec View)
open RegistrationNativePlatformPublicAdapterLiveFsHandleStop (stopFrom)
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatRun (RandomState countedCtx)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatAnalysis (Counts escapeStep)
open RegistrationNativePlatformPublicAdapterLiveFsIdealFlatCore (wordWith)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatCore (FlatCore innerI upperWith escapeI producedI)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlot (SlotCall challenge_slot_of)
open RegistrationNativePlatformPublicAdapterLiveFsInitialHandle (initialG capturedRoot lowViewG)
open RegistrationNativePlatformPublicAdapterLiveFsInitialCtxRoute (ctxDecode initialCtxDecision)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessRoots (last)

section Word
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitive : AdapterSealPrimitive.Operations]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (cfg : RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime n source P KemSK E base)
variable (rootIndex : Nat) (target : Session budget) (world : CellService.World)

/-- The counted Word of the initial run: the actual Component Word over the first Server-to-Beacon cell, the Known counter and the counted random CTX source. -/
noncomputable def wordI : QueryImpl (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK)
    (StateT (State n source P KemSK × (Nat × (RandomState × Counts))) ProbComp) :=
  wordWith cfg rootIndex target world (stopFrom .serverToBeacon 0) .serverToBeacon 0
    (countedCtx ctxDecode cfg.setup.source.crypto)

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.wordI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.wordI

/-- The Word property behind the slot: right after a view, a Build of a session whose viewed token handle is the hidden root adds no known-key seal and no produced frame, from every Word state. -/
def BuildClear : Prop :=
  ∀ (before : State n source P KemSK × (Nat × (RandomState × Counts))) (session : Nat) (payload : Slice U8)
    (viewed : View CellService.Handle × (State n source P KemSK × (Nat × (RandomState × Counts)))),
    viewed ∈ support ((wordI cfg rootIndex target world .view).run before) →
    viewed.1.tokens session = some .root →
    ∀ built ∈ support ((wordI cfg rootIndex target world
        (.low viewed.1.parsed (.inl (.inr (.build session (some payload)))))).run viewed.2),
      built.2.2.2.2.2 ≤ before.2.2.2.2 ∧
        built.2.1.1.1.server.world.world.produced.length ≤ before.1.1.1.server.world.world.produced.length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.BuildClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.BuildClear

/-- The one-call slot property holds with the trivial invariant whenever the counted Word satisfies `BuildClear`. -/
theorem slot_call_of_build (bit : Bool) (clear : BuildClear cfg rootIndex target world) :
    SlotCall cfg rootIndex target world bit (fun _ => True) := by
  intro before session left right _ fresh admissible result reached rooted
  rcases before with ⟨client, word⟩
  change client.selected = none at fresh
  have run := reached
  simp only [innerI, upperWith] at run
  rw [stack_apply, support_map] at run
  obtain ⟨actual, called, rfl⟩ := run
  simp only [initialG, StateT.run] at called
  split at called
  · change actual ∈ support ((simulateQ (wordI cfg rootIndex target world)
      ((lowViewG last none (.inl (.inr (.build session (some (if bit then right else left)))))).run client.core >>= _)).run word)
      at called
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at called
    obtain ⟨middle, middleRun, returned⟩ := called
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at returned
    subst actual
    rw [show (lowViewG last none (.inl (.inr (.build session (some (if bit then right else left)))))).run client.core =
        (do
          let seen ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query .view
          let low ← (VSpec CellService.Handle (List (Option CellService.Handle)) source KemSK).query
            (.low seen.parsed (.inl (.inr (.build session (some (if bit then right else left))))))
          pure ((low.1, seen), RegistrationNativePlatformPublicAdapterLiveFsHandleClient.afterLowG last none
            (.inl (.inr (.build session (some (if bit then right else left))))) low.1 low.2 seen client.core))
        from rfl] at middleRun
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at middleRun
    obtain ⟨seen, seenRun, rest⟩ := middleRun
    rw [simulateQ_spec_query] at seenRun
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at rest
    obtain ⟨low, lowRun, final⟩ := rest
    rw [simulateQ_spec_query] at lowRun
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at final
    subst middle
    have token : seen.1.tokens session = some .root := by
      simpa only [capturedRoot, Option.bind_some] using rooted
    obtain ⟨known, produced⟩ := clear word session (if bit then right else left) seen seenRun token low lowRun
    have quietKnown : ¬ word.2.2.2.2 < low.2.2.2.2.2 := Nat.not_lt.mpr known
    have quietProduced : ¬ word.1.1.1.server.world.world.produced.length <
        low.2.1.1.1.server.world.world.produced.length := Nat.not_lt.mpr produced
    simp only [escapeI, escapeStep, producedI, quietKnown, quietProduced, decide_false, Bool.false_and,
      Bool.false_or, Bool.and_false]
  · next refusedHere => simp [fresh, admissible] at refusedHere

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.slot_call_of_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.slot_call_of_build

end Word

section Assembly
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlat (ZI zCfg initialIdealRun badOut decision_flag_false)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I Rng Error Value : Type}
variable {base : OracleSpec I}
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
  (P := P) (E := E) (R := Rng) (Error := Error) (source := source) setup checks)
variable [AdapterServerConstructorPrimitive.Standard]
variable {budget : PqxdhDeploymentInterface.Budget}
variable (adversary : RegistrationNativeExperiment.Public → OracleComp
  (RegistrationNativePlatformPublicAdapterLiveDisclosureInitialExecution.Spec (source := source) (KemSK := KemSK)) Value)
variable (guess : RegistrationNativeExperiment.Public → Value → Bool)
variable (identityIndex : Nat) (identifier : U64) (rng : Rng) (previous : P)
variable (target : Session budget) (bit : Bool) (index : Fin (budget.accept + budget.finish)) (winning : Bool)

/-- Reduction of `challenge_slot` to `BuildClear`: if the counted Word of every sampled startup world satisfies `BuildClear`, every winning result of the flattened ideal run has a clear escape receipt. No invariant of the flattened handler is needed. -/
theorem challenge_slot_of_build
    (clear : ∀ z : ZI n source KemSK Rng, BuildClear (zCfg configuration target z) index.val target z.2.2) :
    ∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous
        target bit index),
      initialCtxDecision setup.source guess target bit index winning r.1 = true → r.2 = false :=
  challenge_slot_of (configuration := configuration) (adversary := adversary) (guess := guess)
    (identityIndex := identityIndex) (identifier := identifier) (rng := rng) (previous := previous)
    (target := target) (bit := bit) (index := index) (winning := winning)
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun z => slot_call_of_build (zCfg configuration target z) index.val target z.2.2 bit (clear z))

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.challenge_slot_of_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.challenge_slot_of_build

/-- Both halves of `decision_bad` from `BuildClear`: a supported result whose stop flag or escape receipt is set has a false initial decision. The flag half needs nothing; the escape half is `challenge_slot_of_build`. -/
theorem decision_bad_of_build
    (clear : ∀ z : ZI n source KemSK Rng, BuildClear (zCfg configuration target z) index.val target z.2.2) :
    ∀ r ∈ support (initialIdealRun (n := n) configuration adversary identityIndex identifier rng previous
        target bit index),
      badOut r → initialCtxDecision setup.source guess target bit index winning r.1 = false := by
  intro r reached bad
  rcases bad with flagged | escaped
  · exact decision_flag_false setup.source guess target bit index winning r.1 flagged
  · cases decided : initialCtxDecision setup.source guess target bit index winning r.1 with
    | false => rfl
    | true =>
        have clean := challenge_slot_of_build configuration adversary guess identityIndex identifier rng previous
          target bit index winning clear r reached decided
        rw [escaped] at clean
        exact Bool.noConfusion clean

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.decision_bad_of_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall.decision_bad_of_build

end Assembly

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialIdealFlatSlotCall
