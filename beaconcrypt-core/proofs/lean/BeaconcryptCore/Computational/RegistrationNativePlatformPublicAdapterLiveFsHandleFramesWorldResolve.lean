-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFramesWorldSample
/-! Legacy hidden slots resolve through their unchanged lazy seed table and original counted sampler. Rendering their known kernels preserves every reached World field and private cache. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService
open PqxdhRecordLiftInterface
open PqxdhSecretInputKdf (RootOutput)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
variable {n : Nat}

theorem resolve_source (crypto : FixedHkdfSha512NoSaltSource) (root : RootOutput)
    (role : Role) (ref : KernelRef n) (before : WorldH n) :
    Prod.map (renderKernel crypto root) (nativeWorld crypto root) <$>
      simulateQ (CellService.worldZero crypto root) ((resolveH role ref).run before) =
      (PqxdhRecordLiftWorld.resolve role ref).run (nativeWorld crypto root before) := by
  cases ref with
  | known current =>
      change (pure (renderKernel crypto root (knownKernel current), nativeWorld crypto root before) :
        ProbComp (ConcreteRatchetKernel × PqxdhRecordLiftWorld.State n)) =
        pure (current, nativeWorld crypto root before)
      rw [render_knownKernel]
  | hidden slot =>
      simp only [resolveH, PqxdhRecordLiftWorld.resolve, StateT.run, simulateQ_bind,
        simulateQ_pure, map_bind, map_pure]
      have source := sampled_source crypto root ((PqxdhRecordLiftLazyTable.impl slot).run before.seeds) before
      dsimp only [StateT.run] at source
      conv_rhs =>
        erw [← source]
      rw [bind_map_left]
      apply bind_congr
      intro result
      change pure
          (renderKernel crypto root (knownKernel (PqxdhRecordLiftWorld.kernel role result.1.1)),
            nativeWorld crypto root { result.2 with seeds := result.1.2 }) =
        pure (PqxdhRecordLiftWorld.kernel role result.1.1,
          { nativeWorld crypto root result.2 with seeds := result.1.2 })
      rw [render_knownKernel]
      rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.resolve_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleFrames.resolve_source
