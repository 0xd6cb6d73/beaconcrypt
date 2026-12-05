-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageBirth
import BeaconcryptCore.Refinement.AdapterPublicServerInstallStateful
import BeaconcryptCore.Refinement.AdapterPublicServerPublication
import BeaconcryptCore.Refinement.AdapterPublicServerInstallFunctional
/-! The actual successful source installer transfers its exact complete pending kernel into the returned assigned peer and preserves every other source peer entry. Existing narrow source container footprints describe only the reached mutable map operations. These local source facts compose actual first-record births with later source lineage; they do not assume a whole Build equality. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperStorage
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable {S : Type}
variable [containers : ContainerOperations (RustT (StateT S ProbComp))]

def ServerPositioned (crypto : Pqxdh.Crypto) (views : Views) (origins : U64 → RatchetChain × RatchetChain)
    (server : beaconcrypt_public_wrapper.server.Server) : Prop :=
  ∀ identifier kernel, (views.peer server.known_ids identifier).bind (fun remote => remote.peer.ratchet.refined.kernel) = some kernel →
    RawCtxPositionedOwner.Positioned crypto (origins identifier).1 (origins identifier).2 kernel

/-- Literal supported source installation retains the whole transferred kernel and every other source peer entry at the actual returned identifier. -/
theorem source_success (views : Views) (self : beaconcrypt_public_wrapper.server.Server)
    (pending : peer.PeerInsert (alloc.vec.Vec U8)) (publicKey : ed.PublicKey)
    (parsed : beaconcrypt_crypto.crypto_sign.PublicKey.from_bytes
      pending.peer.binding.beacon_identity_public_key.to_slice = .ok (.Ok publicKey))
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : beaconcrypt_public_wrapper.server.Server)
    (before after : S)
    (supported : (.ok (.Some response, current), after) ∈ support
      (((AdapterPublicServerBuildBody.install (m := StateT S ProbComp) self pending).run).run before))
    (insertFootprint : ∀ vacant back changed insertedBack middle,
      (.ok (.Vacant vacant, back), middle) ∈ support
        (((AdapterPublicServerInstall.entry (m := StateT S ProbComp) self.known_ids pending.peer.binding.assigned_key_id).run).run before) →
      (.ok (changed, insertedBack), after) ∈ support
        (((AdapterPublicServerInstall.insert (m := StateT S ProbComp) vacant
          (AdapterPublicServerInstall.remote pending publicKey)).run).run middle) →
      VacantInsert views self.known_ids pending.peer.binding.assigned_key_id back
        (AdapterPublicServerInstall.remote pending publicKey) (changed, insertedBack)) :
    response.kid = pending.peer.binding.assigned_key_id ∧
      views.peer current.known_ids = Function.update (views.peer self.known_ids) response.kid
        (some (AdapterPublicServerInstall.remote pending publicKey)) := by
  obtain ⟨vacant, back, changed, insertedBack, middle, lookedUp, inserted, _bytes, identifier, same⟩ :=
    AdapterPublicServerInstallStateful.success self pending publicKey parsed response current before after supported
  have updates := insertFootprint vacant back changed insertedBack middle lookedUp inserted
  refine ⟨identifier, ?_⟩
  funext selected
  rw [same]
  change views.peer (back (.Vacant (insertedBack changed))) selected = _
  have changedEq : changed = AdapterPublicServerInstall.remote pending publicKey := updates.1
  rw [updates.2 changed selected, changedEq, identifier]
  simp only [Function.update_apply]

omit [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations] in
/-- Exact source map insertion preserves every prior stream and assigns the supplied actual birth only to its returned source peer. -/
theorem map_positioned (crypto : Pqxdh.Crypto) (views : Views)
    (origins : U64 → RatchetChain × RatchetChain) (birth : RatchetChain × RatchetChain)
    (self current : beaconcrypt_public_wrapper.server.Server)
    (pending : peer.PeerInsert (alloc.vec.Vec U8)) (publicKey : ed.PublicKey) (identifier : U64)
    (actual : views.peer current.known_ids = Function.update (views.peer self.known_ids) identifier
      (some (AdapterPublicServerInstall.remote pending publicKey)))
    (prior : ServerPositioned crypto views origins self)
    (born : RawCtxPositionedOwner.Positioned crypto birth.1 birth.2 pending.peer.ratchet) :
    ServerPositioned crypto views (Function.update origins identifier birth) current := by
  intro selected kernel found
  rw [actual] at found
  by_cases same : selected = identifier
  · subst selected
    simp only [Function.update_self, Option.bind_some, AdapterPublicServerInstall.remote] at found
    cases found
    simpa only [Function.update_self] using born
  · rw [Function.update_of_ne same] at found
    simpa only [Function.update_of_ne same] using prior selected kernel found

/-- The literal source installer composes the actual pending birth with all prior source stream positions. -/
theorem source_positioned (views : Views) (self : beaconcrypt_public_wrapper.server.Server)
    (pending : peer.PeerInsert (alloc.vec.Vec U8)) (publicKey : ed.PublicKey)
    (parsed : beaconcrypt_crypto.crypto_sign.PublicKey.from_bytes
      pending.peer.binding.beacon_identity_public_key.to_slice = .ok (.Ok publicKey))
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : beaconcrypt_public_wrapper.server.Server)
    (before after : S)
    (supported : (.ok (.Some response, current), after) ∈ support
      (((AdapterPublicServerBuildBody.install (m := StateT S ProbComp) self pending).run).run before))
    (insertFootprint : ∀ vacant back changed insertedBack middle,
      (.ok (.Vacant vacant, back), middle) ∈ support
        (((AdapterPublicServerInstall.entry (m := StateT S ProbComp) self.known_ids pending.peer.binding.assigned_key_id).run).run before) →
      (.ok (changed, insertedBack), after) ∈ support
        (((AdapterPublicServerInstall.insert (m := StateT S ProbComp) vacant
          (AdapterPublicServerInstall.remote pending publicKey)).run).run middle) →
      VacantInsert views self.known_ids pending.peer.binding.assigned_key_id back
        (AdapterPublicServerInstall.remote pending publicKey) (changed, insertedBack))
    (crypto : Pqxdh.Crypto) (origins : U64 → RatchetChain × RatchetChain) (birth : RatchetChain × RatchetChain)
    (prior : ServerPositioned crypto views origins self)
    (born : RawCtxPositionedOwner.Positioned crypto birth.1 birth.2 pending.peer.ratchet) :
    ServerPositioned crypto views (Function.update origins response.kid birth) current := by
  have installed := source_success views self pending publicKey parsed response current before after supported insertFootprint
  exact map_positioned crypto views origins birth self current pending publicKey response.kid installed.2 prior born

/-- Actual supported successful source publication/installation derives its own successful insertion setup and exact source install cut. -/
theorem publication_cut (self : beaconcrypt_public_wrapper.server.Server)
    (publication : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8)))
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : beaconcrypt_public_wrapper.server.Server)
    (before after : S)
    (supported : (.ok (.Some response, current), after) ∈ support
      ((AdapterPublicServerPublication.afterPublication (m := StateT S ProbComp) self publication).run before)) :
    ∃ published pending, publication = .ok (.Ok published) ∧
      peer.begin_peer_insert self.control published = .ok (.Ok pending) ∧
      (.ok (.Some response, current), after) ∈ support
        (((AdapterPublicServerBuildBody.install (m := StateT S ProbComp) self pending).run).run before) := by
  cases publication with
  | fail error | div => simp [AdapterPublicServerPublication.afterPublication, StateT.run_pure] at supported
  | ok result => cases result with
    | Err previous => simp [AdapterPublicServerPublication.afterPublication, StateT.run_pure] at supported
    | Ok published =>
      change (.ok (.Some response, current), after) ∈ support
        (((AdapterPublicServerBuildBody.checked (m := StateT S ProbComp) self (peer.begin_peer_insert self.control published)
          (AdapterPublicServerBuildBody.install self)).run).run before) at supported
      rw [AdapterPublicServerRecord.checked] at supported
      cases began : peer.begin_peer_insert self.control published with
      | fail error | div => simp [began, AdapterPublicServerRecord.resumeResult, StateT.run_pure] at supported
      | ok result => cases result with
        | Err previous => simp [began, AdapterPublicServerRecord.resumeResult, StateT.run_pure] at supported
        | Ok pending =>
          exact ⟨published, pending, rfl, began, by simpa only [began, AdapterPublicServerRecord.resumeResult] using supported⟩

/-- The existing standard mutable-container contract internally discharges both reached insertion footprints for the exact source map update. -/
theorem source_standard (views : Views) (self : beaconcrypt_public_wrapper.server.Server)
    (pending : peer.PeerInsert (alloc.vec.Vec U8)) (publicKey : ed.PublicKey)
    (parsed : beaconcrypt_crypto.crypto_sign.PublicKey.from_bytes
      pending.peer.binding.beacon_identity_public_key.to_slice = .ok (.Ok publicKey))
    (standard : AdapterPublicServerInstallFunctional.Standard (m := StateT S ProbComp) views self pending publicKey)
    (response : beaconcrypt_public_wrapper.server.RegResponse) (current : beaconcrypt_public_wrapper.server.Server)
    (before after : S)
    (supported : (.ok (.Some response, current), after) ∈ support
      (((AdapterPublicServerBuildBody.install (m := StateT S ProbComp) self pending).run).run before)) :
    response.kid = pending.peer.binding.assigned_key_id ∧
      views.peer current.known_ids = Function.update (views.peer self.known_ids) response.kid
        (some (AdapterPublicServerInstall.remote pending publicKey)) := by
  apply source_success views self pending publicKey parsed response current before after supported
  intro vacant back changed insertedBack middle lookedUp inserted
  rw [(AdapterPublicServerInstallFunctional.Standard.entryNormal (m := StateT S ProbComp) standard)] at lookedUp
  simp only [RustT.run_pure, StateT.run_pure, mem_support_pure_iff] at lookedUp
  have entryEq : (AdapterPublicServerInstallFunctional.Standard.entryReply (m := StateT S ProbComp) standard) = (.Vacant vacant, back) :=
    (RustM.ok.inj (congrArg Prod.fst lookedUp)).symm
  obtain ⟨result, normal, footprint⟩ := AdapterPublicServerInstallFunctional.Standard.insertNormal (m := StateT S ProbComp) standard vacant back entryEq
  rw [normal] at inserted
  simp only [RustT.run_pure, StateT.run_pure, mem_support_pure_iff] at inserted
  have same : (changed, insertedBack) = result := RustM.ok.inj (congrArg Prod.fst inserted)
  rw [same]
  exact footprint

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_success

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.map_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.map_positioned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_positioned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_positioned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.publication_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.publication_cut

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_standard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageInstall.source_standard
