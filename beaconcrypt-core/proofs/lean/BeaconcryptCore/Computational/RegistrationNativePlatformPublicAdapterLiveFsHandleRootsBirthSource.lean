-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsClassSource
/-! The actual directional chain service at world zero is the existing production lineage service. Its decoded response retains the original next chain and first message material. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhSecretInputKdf (RootOutput)

private theorem lineage_handler (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (direction : RegistrationNativePlatformPublicAdapterLiveFsEvents.Direction) :
    CellService.worldZero crypto root ∘ₛ lineageCells direction =
      RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.lineageImpl crypto
        ((CellService.ofRoot crypto root).start direction) [] 0 := by
  funext query
  cases query <;> rfl

/-- Every actual directional chain step returns exactly the native production response at world zero. -/
theorem chain_step_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput) (chain : ChainH) :
    Prod.map (fun next => CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle next)) id <$>
      simulateQ (CellService.worldZero crypto root) (chainStep chain) =
      pure (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response crypto.crypto
        (RawCtxChainSend.nativeRequest (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle chain))))) := by
  rcases chain with ⟨direction, handle⟩
  have checked := RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step_source crypto
    ((CellService.ofRoot crypto root).start direction) handle
  simpa only [chainStep, simulateQ_map, ← QueryImpl.simulateQ_compose, lineage_handler,
    Functor.map_map, Prod.map_def, id_eq, chainHandle, CellService.realize_ofLib, CellService.ofRoot] using checked


/-- Root constructors supply exactly the two original initializer halves in their fixed protocol directions. -/
theorem initial_chains_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (handle : CellService.Handle) (kind : rootReferenceKind handle) :
    Option.map (Prod.map
      (fun chain => CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle chain))
      (fun chain => CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle chain)))
      (initialChainsH crypto handle) =
      some (RawCtxFreshChainCut.concreteChain
          (CellService.halves (PqxdhServerAuthKeySchedule.initializer crypto
            (RawCtxSelectedQueryTrace.rootVector (CellService.realize crypto (CellService.ofRoot crypto root) handle))) .serverToBeacon),
        RawCtxFreshChainCut.concreteChain
          (CellService.halves (PqxdhServerAuthKeySchedule.initializer crypto
            (RawCtxSelectedQueryTrace.rootVector (CellService.realize crypto (CellService.ofRoot crypto root) handle))) .beaconToServer)) := by
  cases handle with
  | known chain => rfl
  | root =>
      simp only [initialChainsH, Option.map_some, Prod.map_def, chainHandle, CellService.ofLib,
        CellService.realize, CellService.ofRoot, RegistrationNativePlatformPublicAdapterLiveFsLazyLineage.chainAt,
        RawCtxSelectedQueryTrace.rootVector_concrete]
  | lineage direction index => cases kind


/-- Rendering the actual first-record kernel preserves the complementary Server and Beacon counters and directional chains. -/
theorem post_birth_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (beacon : Bool) (first second : ChainH) :
    renderKernel crypto root <$> postBirthH beacon first second =
      (fun kernel => (⟨kernel⟩ : ConcreteRatchetKernel)) <$>
        (if beacon then RefinedRatchet.from_counters RatchetMaterial 0#u64 1#u64
          (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle second))
          (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle first))
        else RefinedRatchet.from_counters RatchetMaterial 1#u64 0#u64
          (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle first))
          (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle second))) := by
  cases beacon <;> rfl


/-- The actual birth core returns the original decoded first material and complementary native kernel, including its unsupported-handle refusal. -/
theorem prepare_birth_run (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (beacon : Bool) (handle : CellService.Handle) :
    Option.map (Prod.map (fun kernel => renderKernel crypto root <$> kernel) id) <$>
      simulateQ (CellService.worldZero crypto root) (prepareBirthH crypto beacon handle) =
      match initialChainsH crypto handle with
      | none => pure none
      | some (first, second) =>
          let decoded := RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response crypto.crypto
            (RawCtxChainSend.nativeRequest (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle first))))
          pure (some ((fun kernel => (⟨kernel⟩ : ConcreteRatchetKernel)) <$>
            (if beacon then RefinedRatchet.from_counters RatchetMaterial 0#u64 1#u64
              (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle second)) decoded.1
            else RefinedRatchet.from_counters RatchetMaterial 1#u64 0#u64 decoded.1
              (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle second))), decoded.2)) := by
  cases found : initialChainsH crypto handle with
  | none => simp only [prepareBirthH, found, simulateQ_pure, map_pure, Option.map_none]
  | some pair =>
      rcases pair with ⟨first, second⟩
      simp only [prepareBirthH, found, bind_pure_comp, simulateQ_map,
        Functor.map_map, Option.map_some, Prod.map_def, id_eq, post_birth_source]
      have checked := congrArg (fun work => (fun decoded =>
        some ((fun kernel => (⟨kernel⟩ : ConcreteRatchetKernel)) <$>
          (if beacon then RefinedRatchet.from_counters RatchetMaterial 0#u64 1#u64
            (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle second)) decoded.1
          else RefinedRatchet.from_counters RatchetMaterial 1#u64 0#u64 decoded.1
            (CellService.realize crypto (CellService.ofRoot crypto root) (chainHandle second))), decoded.2)) <$> work)
        (chain_step_source crypto root first)
      simpa only [Functor.map_map, Prod.map_def, id_eq, map_pure] using checked

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.chain_step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.chain_step_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.initial_chains_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.initial_chains_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.post_birth_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.post_birth_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.prepare_birth_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.prepare_birth_run
