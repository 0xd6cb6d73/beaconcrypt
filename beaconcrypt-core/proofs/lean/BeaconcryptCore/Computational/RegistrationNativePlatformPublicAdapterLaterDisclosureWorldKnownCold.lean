-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownPackets
/-! Actual successful startup establishes the placed empty archive invariant and the common cold view. The original reached World is retained through the accepted accounting projections. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open RegistrationNativePlatformPublicAdapterArchivalCapture (disclose)
open RegistrationWorldCoinCompiler (eraseCoin)
variable {n : Nat} {KemSK P I : Type} {source : RegistrationNativeMldsa.Source} {base : OracleSpec I}

/-- The startup archive observation is exactly its original classical fields and empty-source ephemeral observation. -/
theorem current_start (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.current initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous initial).entry =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields initial.created (RegistrationNativeKemServerState.project initial.state) ++
        RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (RegistrationNativeKemServerState.project initial.state) := rfl

/-- Placing the reached record World does not change the startup classical fields or ephemeral observation. -/
theorem initial_fields (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    RegistrationNativePlatformPublicAdapterArchivalKemFields.fields initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.fields initial.created (RegistrationNativeKemServerState.project initial.state) ∧
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (RegistrationNativeKemServerState.project (eraseInitial initial).state) =
      RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (RegistrationNativeKemServerState.project initial.state) := ⟨rfl, rfl⟩

/-- The accepted common World view already forgets the private coin ledger. -/
theorem maskW_eraseCoin (world : PqxdhRecordLiftWorld.State n) : RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW (eraseCoin world) = RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW world := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskW, RegistrationNativeWorldView.project, RegistrationNativeWorldView.eraseNative,
    eraseCoin, Function.update_idem]

/-- Cold entry and joint startup states have the same complete accepted common view, including archive and lazy entry cache. -/
theorem cold_view (previous : P) (initial : RegistrationNativeExperiment.Initial n KemSK source) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewJ initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous (eraseInitial initial), eraseCoin initial.state.server.world.world.1) =
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewC initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf (RegistrationNativeKemServerState.project initial.state) previous, ∅), []) := by
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewJ, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.viewC, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.jointA, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.joint, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskJ, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskE,
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal.maskLocal, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.withWorld,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBoundary.coldOf, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.cold,
    RegistrationNativeKemServerState.project, RegistrationNativeKemServerState.mask,
    RegistrationNativeKemServerState.ofNative, RegistrationNativeKemServerState.maskServer,
    eraseInitial, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.placeServer,
    maskW_eraseCoin]
  rfl

/-- Every actual successful original startup establishes the full joint invariant internally. -/
theorem cold_inv (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) (initial : RegistrationNativeExperiment.Initial n KemSK source)
    (supported : some initial ∈ support (RegistrationNativeExperiment.start setup source ensureInit identityIndex serverKeyId))
    (previous : P) :
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.Inv initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous (eraseInitial initial), eraseCoin initial.state.server.world.world.1) := by
  have facts := start_fields setup source ensureInit identityIndex serverKeyId initial supported
  have noEphemeral := ephemeral_start setup source ensureInit identityIndex serverKeyId initial supported
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · constructor
    · change initial.state.beacons.length = initial.state.server.world.world.1.owners.length
      rw [facts.1, facts.2.2.2.2]
      rfl
    · intro index owner found
      change initial.state.beacons[index]? = some owner at found
      rw [facts.1] at found
      simp only [List.getElem?_nil, reduceCtorEq] at found
  · change disclose (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.current initial.created (RegistrationNativePlatformPublicAdapterLaterDisclosureEnvironment.startA previous (eraseInitial initial)).entry) ⊆
        disclose [] ∪ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.baseOf initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)
    change disclose (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state) ++
        RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral (RegistrationNativeKemServerState.project (eraseInitial initial).state)) ⊆
      disclose [] ∪ RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.baseOf initial.created (RegistrationNativeKemServerState.project (eraseInitial initial).state)
    rw [(initial_fields initial).2, noEphemeral, List.append_nil]
    simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.baseOf, disclose, List.toFinset_nil, Finset.empty_union, Finset.Subset.refl]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.current_start

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.initial_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.initial_fields

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.maskW_eraseCoin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.maskW_eraseCoin

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cold_view' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cold_view

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cold_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.cold_inv
