-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordCold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringStart
/-! The actual supported caller-RNG constructor supplies the cold opaque state and its full byte projection. Empty token storage is derived from that constructor's successful source branch, while every real World and platform field is preserved. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)

/-- The actual public ledger, history and snapshot client starts empty. -/
def initialClientH {source : RegistrationNativeMldsa.Source} {KemSK : Type} :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.StateG Handle source KemSK :=
  ⟨RegistrationNativeLedger.empty, fun _ => none, [], ⟨0, []⟩, false⟩

/-- Realizing the empty handle client is exactly the promoted source client's initial projection. -/
theorem initialClientH_proj {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}
    (interpret : Handle → ratchet.RatchetChain) :
    RegistrationNativePlatformPublicAdapterLiveFsHandleClient.projC interpret initialClientH =
      RegistrationNativePlatformPublicAdapterLiveFsHandleClient.proj1
        (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState.initial
          (n := n) (source := source) (KemSK := KemSK)) := rfl

section Initialized
variable {n : Nat} {I KemSK R Error P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [AdapterServerConstructorPrimitive.Standard]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK)
variable (generator : rand_core.TryCryptoRng R Error) (view : AdapterPublicWrapperState.MaterialView source KemSK)
variable (views : AdapterPublicWrapperStorage.Views) (objects : AdapterServerConstructorObjects.Leaves views)
variable (ensureInit : StateT Unit ProbComp Bool)
variable (serverEd : AdapterServerConstructorJoint.EdContract generator view setup.joint (AdapterServerConstructorStartup.edCore ensureInit))
variable (ml : AdapterServerConstructorGeneration.MldsaContract generator view (RegistrationNativeMldsa.generate source))

include objects serverEd ml in
/-- The actual supported initialized source has exactly the cold opaque projection; no initial-state or empty-table premise is supplied. -/
theorem initialized_cold_proj (previous : P) (identityIndex : Nat) (identifier : U64) (rng : R)
    (packet : {value // value ∈ support (RegistrationNativePlatformPublicAdapterInitializationPhysical.raw (n := n)
      setup generator view previous identityIndex identifier rng)})
    (ready : AdapterServerConstructorInitialized.Ready n KemSK R source)
    (returned : packet.val.1.ready = some ready) (root : PqxdhSecretInputKdf.RootOutput) :
    projW setup.source root (cold (KemSK := KemSK) (RegistrationNativeKemServerState.project ready.initial.state, previous)) =
      (RegistrationNativePlatformPublicAdapterArchivalWordEarlyInterface.cold
        (RegistrationNativeKemServerState.project ready.initial.state, previous), (∅, 0)) :=
  proj_cold setup.source root _
    (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization.sessions
      setup generator view views objects ensureInit serverEd ml previous identityIndex identifier rng packet ready returned)

end Initialized
#guard_full_output_values initialized_cold_proj includes [
  RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronologyInitialization.sessions, proj_cold]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialClientH_proj

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialized_cold_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.initialized_cold_proj
