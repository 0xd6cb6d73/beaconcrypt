-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlCoins
/-! Actual native lenses, platform callbacks, KEM providers and root-cache work retain every reached state while forwarding only original source coins. These stronger first-phase certificates exclude all cell constructors, including chain derivations. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- Native lens mapping retains the complete native result and adds no query. -/
theorem native_only {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (NativeH n source P) (OracleComp CellSpec) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins) (state : StateH n source P KemSK) :
    ((nativeWorkH work).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_map _ _ (safe state.1.1)

/-- The World lens preserves every native field and forwards only its body's original queries. -/
theorem world_only {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (WorldH n) (OracleComp CellSpec) A)
    (safe : ∀ state, (work.run state).AllQueriesSatisfy OnlyCoins) (state : StateH n source P KemSK) :
    ((worldWorkH work).run state).AllQueriesSatisfy OnlyCoins :=
  native_only _ (fun native => onlyCoins_map _ _ (safe native.server.world.world)) state

/-- Configured platform work runs its actual stateful source ProbComp through the coin embedding. -/
theorem platform_only {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT P ProbComp A) (state : StateH n source P KemSK) :
    ((platformWorkH work).run state).AllQueriesSatisfy OnlyCoins :=
  native_only _ (fun native => onlyCoins_map _ _ (coins_only (work.run native.platform))) state

/-- Private provider work retains its complete pool transition under the source coin interpreter. -/
theorem provider_only {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK A : Type}
    (work : StateT (RegistrationNativeSecretWordKemProvider.State KemSK) ProbComp A)
    (state : StateH n source P KemSK) :
    ((providerWorkH work).run state).AllQueriesSatisfy OnlyCoins :=
  onlyCoins_map _ _ (coins_only (work.run state.1.2.1))

/-- Cache hits and the selected private ordinal are pure; other fresh coordinates use original coins. -/
theorem root_only (index : Nat) (message : PqxdhCorrelatedExtractFamily.Message) (state : RootCacheH) :
    ((rootH index message).run state).AllQueriesSatisfy OnlyCoins := by
  simp only [rootH, StateT.run_mk]
  split
  · exact allQueriesSatisfy_pure _ _
  · split
    · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_bind (coins_only _) (fun _ => allQueriesSatisfy_pure _ _)

/-- Every private KEM route keeps its actual pool semantics and uses only the coin embedding. -/
theorem kem_only {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK I : Type} {base : OracleSpec I}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (selected : Nat)
    (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK))
    (publicKey : PqxdhKemIndCca.MlKem768PublicKey) (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (exposed : Bool) (query : (RegistrationNativeSecretWordKemInterface.Routed KemSK).Domain)
    (state : StateH n source P KemSK) :
    ((kemProviderH setup selected pairs publicKey challenge exposed query).run state).AllQueriesSatisfy OnlyCoins := by
  unfold kemProviderH
  split
  · split <;> exact provider_only _ state
  · exact provider_only _ state

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.native_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.world_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.platform_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.provider_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.root_only

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.kem_only
