-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeModel
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionSource
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemFields
/-! The finite dependency rules are constructed from actual private root-demand snapshots, generated key-pool observations and the selected source lineage. Public algorithms have availability time zero and require every secret/public operand explicitly; only actual public and read facts are granted knowledge. Private metadata is not itself a fact. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness (Timed)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction (wholeInput components staticDh curveDh kem rootValue)
open RegistrationNativePlatformPublicAdapterArchivalCapture (ClassicalSecret)
variable {n : Nat} {I KemSK P : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
abbrev Backend := RegistrationNativePlatformPublicAdapterArchivalKemSource.Backend (n := n) (source := source) (P := P) (KemSK := KemSK)
abbrev RootState := Backend (n := n) (source := source) (P := P) (KemSK := KemSK) × RegistrationNativePlatformPublicAdapterArchivalRootService.State
abbrev Hit := RegistrationNativePlatformPublicAdapterLiveDisclosureRootCollector.Root
  (RootState (n := n) (source := source) (P := P) (KemSK := KemSK))

noncomputable def rootRules (crypto : Pqxdh.Crypto) (hit : Hit (n := n) (source := source) (P := P) (KemSK := KemSK)) : List (Rule source KemSK) :=
  [wholeInput crypto ⟨hit.request.input⟩, components crypto ⟨hit.request.input⟩]

def raw : ClassicalSecret → PqxdhJointIdentity.IdentitySeed
  | .identity seed | .dh seed => seed

noncomputable def rawValues (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (client : RegistrationNativeKemServerState.State n source) : List PqxdhJointIdentity.IdentitySeed :=
  (RegistrationNativePlatformPublicAdapterArchivalKemFields.fields created client ++
    RegistrationNativePlatformPublicAdapterArchivalKemFields.ephemeral client).map (fun entry => raw entry.2)

noncomputable def peers (client : RegistrationNativeKemServerState.State n source) : List PqxdhJointIdentity.PeerEncoding :=
  client.server.world.requests.filterMap (fun query => match query with
    | .dh request => some (PqxdhPhase2GapDhSource.peer request.public_key)
    | _ => none)

noncomputable def conversion (crypto : Pqxdh.Crypto) (input : Std.Array U8 32#usize) : Option (Rule source KemSK) :=
  match RegistrationPublicConversion.convert crypto input with
  | .None => none
  | .Some output => some ⟨[Value.bytes ⟨input⟩], Value.bytes ⟨output⟩⟩

noncomputable def conversions (crypto : Pqxdh.Crypto) (client : RegistrationNativeKemServerState.State n source) : List (Rule source KemSK) :=
  client.server.world.requests.filterMap (fun query => match query with
    | .convertPublic key => conversion crypto key
    | _ => none)

noncomputable def dhRules (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (client : RegistrationNativeKemServerState.State n source) : List (Rule source KemSK) :=
  (peers client).flatMap (fun peer => (rawValues created client).flatMap (fun secret =>
    (staticDh setup.joint secret peer).toList ++ (curveDh setup.joint setup.dh secret peer).toList)) ++
      conversions setup.source.crypto client

/-- The same indexed private pool retains the actual key/CT/reply dependency from every reached successful decapsulation. No public-key lookup chooses the secret. -/
noncomputable def kemRules (pool : PqxdhLiveKemBirth.Pool KemSK) : List (Rule source KemSK) :=
  pool.transcript.filterMap (fun observation => match observation with
    | ⟨.decapsulate handle ciphertext, some shared⟩ =>
      (pool.keys[handle]?).map (fun pair => kem pair.2 ciphertext shared)
    | _ => none)

noncomputable def hitRules (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (hit : Hit (n := n) (source := source) (P := P) (KemSK := KemSK)) : List (Rule source KemSK) :=
  rootRules setup.source.crypto hit ++ dhRules setup created hit.before.1.1.1 ++ kemRules hit.before.1.2

noncomputable def rules (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (input : RawCtxSourceChainHandles.Chain RatchetChain) : List (Timed (Rule source KemSK)) :=
  (hits.flatMap (hitRules setup created) ++
    RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionLineage.rules setup.source (.first input)).map (Timed.mk 0)

/-- A selected actual original root demand contributes both complete-input and component recipes to the internally generated graph. -/
theorem root_present (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (hit : Hit (n := n) (source := source) (P := P) (KemSK := KemSK)) (present : hit ∈ hits)
    (input : RawCtxSourceChainHandles.Chain RatchetChain) :
    (⟨0, wholeInput setup.source.crypto ⟨hit.request.input⟩⟩ : Timed _) ∈ rules setup created hits input ∧
      (⟨0, components setup.source.crypto ⟨hit.request.input⟩⟩ : Timed _) ∈ rules setup created hits input := by
  constructor
  · exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨hit, present,
      List.mem_append_left _ (List.mem_append_left _ (by simp [rootRules]))⟩), rfl⟩
  · exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨hit, present,
      List.mem_append_left _ (List.mem_append_left _ (by simp [rootRules]))⟩), rfl⟩

/-- The pure public conversion edge uses the literal optional current source conversion and retains its public operand as a premise. -/
theorem conversion_source (crypto : Pqxdh.Crypto) (input : Std.Array U8 32#usize) (rule : Rule source KemSK)
    (actual : conversion crypto input = some rule) :
    ∃ output, RegistrationPublicConversion.convert crypto input = .Some output ∧
      rule = ⟨[Value.bytes ⟨input⟩], Value.bytes ⟨output⟩⟩ := by
  cases returned : RegistrationPublicConversion.convert crypto input with
  | none => simp only [conversion, returned, reduceCtorEq] at actual
  | some output =>
    simp only [conversion, returned, Option.some.injEq] at actual
    exact ⟨output, rfl, actual.symm⟩

/-- Every KEM graph edge names an actual retained decapsulation observation and that very generated-handle row. Encapsulation-to-generated-secret correctness remains a separate obligation. -/
theorem kem_receipt (pool : PqxdhLiveKemBirth.Pool KemSK) (rule : Rule source KemSK) (present : rule ∈ kemRules (source := source) pool) :
    ∃ handle ciphertext shared pair,
      (⟨.decapsulate handle ciphertext, some shared⟩ : PqxdhLiveKemBirth.Observation KemSK) ∈ pool.transcript ∧
      pool.keys[handle]? = some pair ∧ rule = kem pair.2 ciphertext shared := by
  obtain ⟨observation, reached, actual⟩ := List.mem_filterMap.mp present
  rcases observation with ⟨query, reply⟩
  cases query with
  | create | reveal handle => cases actual
  | decapsulate handle ciphertext =>
    cases reply with
    | none => cases actual
    | some shared =>
      obtain ⟨pair, stored, same⟩ := Option.map_eq_some_iff.mp actual
      exact ⟨handle, ciphertext, shared, pair, reached, stored, same.symm⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.root_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.root_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.conversion_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.conversion_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.kem_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.kem_receipt
