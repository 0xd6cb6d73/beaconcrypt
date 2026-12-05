-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRootsBirthSource
/-! One-use token consumption derives root coherence from the actual reached invariant. Restoration and frontend rejoin retain the current persistent environment, root map and platform state. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK : Type}

/-- Taking a live token derives its precise current root and constructor discipline from the actual incoming state invariant. -/
theorem taken_root_known (hmac : PqxdhSecretInputKdf.HmacSha512) (handle : Nat)
    (before : StateH n source P KemSK) (prior : InvW hmac before)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (taken : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.1.1.server).1 = some ready) :
    KnownH hmac before.2.1 ready.reference (before.1.1.roots ready.reference) ∧
      rootReferenceKind (before.1.1.roots ready.reference) := by
  have known := (take_known hmac before.2.1 before.1.1.roots handle before.1.1.server
    ((live_stored hmac before.2.1 before.1.1).mp prior.live)).2 ready taken
  exact ⟨known, KnownH_kind hmac before.2.1 prior.cacheKinds ready.reference _ known⟩

/-- Actual token take restores exactly the original SDK token and all remaining source storage, including absent and consumed handles. -/
theorem take_reference_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (handle : Nat) (before : NativeH n source P) :
    Prod.map (Option.map (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token
      (sourceRoots crypto root before)))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore
        (sourceRoots crypto root before) (renderEnvironment crypto root))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.server) =
      RegistrationServerSdkSource.take handle (renderNative crypto root before).1.server :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take_source
    (sourceRoots crypto root before) (renderEnvironment crypto root) handle before.server

/-- Concrete frontend rejoin restores local fields using the persistent environment reached after its body. -/
theorem frontend_rejoin_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) (current : NativeH n source P)
    (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    renderNative crypto root { current with server := withFrontendH current.server after } =
      (⟨RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.restore
        (sourceRoots crypto root current) (fun _ => renderEnvironment crypto root current.server.world) after,
        current.beacons, current.parsedAccepts⟩, current.platform) := rfl


variable {budget : PqxdhDeploymentInterface.Budget}

/-- Any unblocked live token holding the selected root asks the literal root reveal service, including aliases from repeated roots. -/
theorem token_root_route
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (token : Nat) (before : NativeH n source P)
    (ready : RegistrationNativePlatformPublicAdapterArchivalRootReference.Server)
    (unblocked : policyH target transcript before (.tokenRoot token) = false)
    (live : (before.server.sessions[token]?).join = some ready)
    (selected : before.roots ready.reference = .root) :
    readAfterPolicyH (KemSK := KemSK) created credential target transcript (.tokenRoot token) before =
      emitHandleH (source := source) (KemSK := KemSK) .root := by
  simp only [readAfterPolicyH, unblocked, Bool.false_eq_true, ite_false, live, selected]

/-- Every unblocked token-input read returns the literal stored input bytes independently of the root world. -/
theorem token_input_route
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
    (transcript : List PqxdhDeploymentInterface.Entry) (token : Nat) (before : NativeH n source P)
    (unblocked : policyH target transcript before (.tokenInput token) = false) :
    readAfterPolicyH (KemSK := KemSK) created credential target transcript (.tokenInput token) before =
      pure (.value ((before.server.sessions[token]?).join.map fun ready =>
        .rootInput ready.agreement.pending.root_key_input)) := by
  simp only [readAfterPolicyH, unblocked, Bool.false_eq_true, ite_false]


/-- At stop zero the literal root-reveal route returns the world's root; protected worlds keep their existing stopping rule. -/
theorem token_root_zero (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : PqxdhSecretInputKdf.RootOutput) :
    simulateQ (RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero crypto root)
      (emitHandleH (source := source) (KemSK := KemSK) .root) =
      pure (.value (some (.chain (RawCtxFreshChainCut.concreteChain root)))) := by
  simp [emitHandleH, RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.worldZero,
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.impl,
    RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService.ofRoot]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.taken_root_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.taken_root_known
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.take_reference_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.take_reference_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.frontend_rejoin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.frontend_rejoin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.token_root_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.token_root_route
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.token_input_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.token_input_route

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.token_root_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleRoots.token_root_zero
