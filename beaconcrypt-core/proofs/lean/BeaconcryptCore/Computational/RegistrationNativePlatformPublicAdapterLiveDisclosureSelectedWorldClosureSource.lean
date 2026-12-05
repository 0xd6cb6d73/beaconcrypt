-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure
/-! The stopped closure's World leaf is the literal current production World on the same actual component cache. Its complete material-free backend is framed internally, and the full native record table is interpreted only in the mathematical comparison. The sole functional side condition is the concrete selected-nonce stop, to be charged by the consuming adaptive stopping argument. This is not an assumed full source execution or secrecy premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureSource
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhSecretInputKdf PqxdhJointKdfGame
open AdaptiveCtxDynamicKnownKeys
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure (State world)
open PqxdhRecordLiftInterface (WorldSpec)
variable {n : Nat} {I KemSK ProviderState Reader Response : Type} {base : OracleSpec I}

private theorem map_apply {S X Y : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (project : X → Y) (work : StateT S m X) (before : S) :
    (project <$> work) before = (fun result => (project result.1, result.2)) <$> work before :=
  StateT.run_map project work before

/-- The actual frontend closure World leaf derives its literal production source comparison, retaining the entire backend, native World and source cache, with no kernel/run equation supplied by the caller. -/
theorem production (setup : Setup base KemSK) (codec : Codec Reader Response) (target : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (query : (WorldSpec n).Domain)
    (before : State n KemSK ProviderState) (component : SourceState)
    (clear : let output := PqxdhJointKdf.productionStream setup.source.crypto (RawCtxSelectedParentPrivatePatch.targetAddress target)
      ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.GuardedStops
        (PqxdhJointKdf.productionStream setup.source.crypto) none target
          (PqxdhOrderedChainHybrids.material output).2 (PqxdhOrderedChainHybrids.nextChain output) query before.2 component) :
    let prior := PqxdhJointKdf.productionStream setup.source.crypto
    let output := prior (RawCtxSelectedParentPrivatePatch.targetAddress target)
    let key := (PqxdhOrderedChainHybrids.material output).1
    let nonce := (PqxdhOrderedChainHybrids.material output).2
    let next := PqxdhOrderedChainHybrids.nextChain output
    (fun result => (result.1.1.map (fun reply => (reply,
      (result.1.2.1, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key result.1.2.2))), result.2.cache)) <$>
      (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto key)
        ((world setup.source prior none target nonce next route codec.frameRead query).run.run before)).run component =
      (fun result => (some (result.1.1.1, (before.1, result.1.1.2)), result.2.cache)) <$>
        (simulateQ (sourceImpl true (RawCtxUniversalDecoder.decoder codec.frameRead) setup.source.crypto key)
          (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
            (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit)) route query).run
              (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key before.2)).run ())).run component := by
  dsimp only
  have actual := congrArg (Functor.map (fun result =>
    (result.1.map (fun response => (response.1, (before.1, response.2))), result.2.2)))
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldSource.production_source setup codec
        (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (P := Unit) (E := Unit)) target route query before.2 () component clear)
  simp only [world, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldStopped.retain,
    StateT.run, OptionT.run_mk, map_apply, simulateQ_map, Functor.map_map] at actual ⊢
  convert actual using 1 <;> congr 1
  funext result
  cases result.1.1 <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureSource.production' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosureSource.production
