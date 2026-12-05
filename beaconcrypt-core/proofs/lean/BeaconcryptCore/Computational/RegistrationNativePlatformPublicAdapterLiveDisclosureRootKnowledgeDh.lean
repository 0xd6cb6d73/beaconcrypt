-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules
/-! Beacon agreement keeps local owner/environment changes until final join. The root-demand snapshot and final request log therefore complement each other: historical actual source scalar fields are crossed with every actual recorded DH operand. These public algorithm rules require both operands and do not make private scalar snapshots known facts. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Rule)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules (Hit raw rawValues peers)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction (staticDh curveDh)
variable {n : Nat} {I KemSK P R : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

noncomputable def inventory (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) : List PqxdhJointIdentity.IdentitySeed :=
  hits.flatMap (fun hit => rawValues created hit.before.1.1.1) ++ rawValues created current ++
    (RegistrationNativePlatformPublicAdapterArchivalCapture.capture view log).map (fun entry => raw entry.2)

noncomputable def operands
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source) : List PqxdhJointIdentity.PeerEncoding :=
  hits.flatMap (fun hit => peers hit.before.1.1.1) ++ peers current

noncomputable def recipes (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (secrets : List PqxdhJointIdentity.IdentitySeed) (publicOperands : List PqxdhJointIdentity.PeerEncoding) : List (Rule source KemSK) :=
  publicOperands.flatMap (fun peer => secrets.flatMap (fun secret =>
    (staticDh setup.joint secret peer).toList ++ (curveDh setup.joint setup.dh secret peer).toList))

noncomputable def rules (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) : List (Rule source KemSK) :=
  recipes setup (inventory created view hits current log) (operands hits current)

omit material platform ed in
/-- Every successful actual deterministic static-DH operation for an inventoried source seed and recorded public operand contributes its exact dependency edge. -/
theorem static_present (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (secrets : List PqxdhJointIdentity.IdentitySeed) (publicOperands : List PqxdhJointIdentity.PeerEncoding)
    (secret : PqxdhJointIdentity.IdentitySeed) (seed : secret ∈ secrets)
    (peer : PqxdhJointIdentity.PeerEncoding) (operand : peer ∈ publicOperands)
    (rule : Rule source KemSK) (actual : staticDh setup.joint secret peer = some rule) :
    rule ∈ recipes setup secrets publicOperands := by
  exact List.mem_flatMap.mpr ⟨peer, operand, List.mem_flatMap.mpr ⟨secret, seed,
    List.mem_append_left _ (by simp only [actual, Option.toList_some, List.mem_singleton])⟩⟩

omit material platform ed in
/-- The corresponding scalar-DH edge retains the exact actual optional source output and both secret/public premises. -/
theorem curve_present (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (secrets : List PqxdhJointIdentity.IdentitySeed) (publicOperands : List PqxdhJointIdentity.PeerEncoding)
    (secret : PqxdhJointIdentity.IdentitySeed) (seed : secret ∈ secrets)
    (peer : PqxdhJointIdentity.PeerEncoding) (operand : peer ∈ publicOperands)
    (rule : Rule source KemSK) (actual : curveDh setup.joint setup.dh secret peer = some rule) :
    rule ∈ recipes setup secrets publicOperands := by
  exact List.mem_flatMap.mpr ⟨peer, operand, List.mem_flatMap.mpr ⟨secret, seed,
    List.mem_append_right _ (by simp only [actual, Option.toList_some, List.mem_singleton])⟩⟩

/-- A phase-live scalar from the original root snapshot remains a candidate even when the final owner phase no longer retains its source getter. -/
theorem snapshot_seed (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (hit : Hit (n := n) (source := source) (P := P) (KemSK := KemSK)) (present : hit ∈ hits)
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (secret : PqxdhJointIdentity.IdentitySeed) (retained : secret ∈ rawValues created hit.before.1.1.1) :
    secret ∈ inventory created view hits current log :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨hit, present, retained⟩))

omit material platform ed in
/-- The final joined request history contributes the ongoing Beacon callback's actual public operand, which was not yet in the root snapshot's global environment. -/
theorem final_operand
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (peer : PqxdhJointIdentity.PeerEncoding) (recorded : peer ∈ peers current) :
    peer ∈ operands hits current := List.mem_append_right _ recorded

def knownOperands (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)) :
    List PqxdhJointIdentity.PeerEncoding :=
  known.filterMap (fun value => match value with
    | .bytes word => some (PqxdhPhase2InputBytes.word word.bytes)
    | _ => none)

def knownSecrets (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)) :
    List PqxdhJointIdentity.IdentitySeed :=
  known.filterMap (fun value => match value with
    | .bytes word => some (PqxdhPhase2InputBytes.word word.bytes)
    | _ => none)

noncomputable def publicRules (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)) : List (Rule source KemSK) :=
  recipes setup (inventory created view hits current log ++ knownSecrets known) (operands hits current ++ knownOperands known) ++
    known.filterMap (fun value => match value with
      | .bytes word => RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.conversion setup.source.crypto word.bytes
      | _ => none)

omit material platform ed in
/-- A known public point can be used for counterpart computation before the protocol itself invokes the corresponding DH callback. -/
theorem public_operand
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (point : ratchet.RatchetChain) (present : .bytes point ∈ known) :
    PqxdhPhase2InputBytes.word point.bytes ∈ operands hits current ++ knownOperands known :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨.bytes point, present, rfl⟩)

/-- A known Beacon scalar and the public response ephemeral point compute their actual source DH value even if Finish is never called. -/
theorem public_curve (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (secret : PqxdhJointIdentity.IdentitySeed) (stored : secret ∈ inventory created view hits current log)
    (point : ratchet.RatchetChain) (present : .bytes point ∈ known) (rule : Rule source KemSK)
    (actual : curveDh setup.joint setup.dh secret (PqxdhPhase2InputBytes.word point.bytes) = some rule) :
    rule ∈ publicRules setup created view hits current log known :=
  List.mem_append_left _ (curve_present setup _ _ secret (List.mem_append_left _ stored) _ (public_operand hits current known point present) rule actual)

/-- Static identity conversion uses the same actual known counterpart point and preserves both required knowledge atoms. -/
theorem public_static (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (secret : PqxdhJointIdentity.IdentitySeed) (stored : secret ∈ inventory created view hits current log)
    (point : ratchet.RatchetChain) (present : .bytes point ∈ known) (rule : Rule source KemSK)
    (actual : staticDh setup.joint secret (PqxdhPhase2InputBytes.word point.bytes) = some rule) :
    rule ∈ publicRules setup created view hits current log known :=
  List.mem_append_left _ (static_present setup _ _ secret (List.mem_append_left _ stored) _ (public_operand hits current known point present) rule actual)

/-- Arbitrary known raw32 bytes also enter the secret/scalar role, even when no source object ever stored those attacker-chosen bytes. -/
theorem public_secret (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize))
    (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (word : ratchet.RatchetChain) (present : .bytes word ∈ known) :
    PqxdhPhase2InputBytes.word word.bytes ∈ inventory created view hits current log ++ knownSecrets known :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨.bytes word, present, rfl⟩)

/-- A known scalar and a known point have their exact optional source-DH algorithm edge without an object-ownership or protocol-call premise. -/
theorem known_curve (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (secret point : ratchet.RatchetChain) (secretKnown : .bytes secret ∈ known) (pointKnown : .bytes point ∈ known)
    (rule : Rule source KemSK)
    (actual : curveDh setup.joint setup.dh (PqxdhPhase2InputBytes.word secret.bytes) (PqxdhPhase2InputBytes.word point.bytes) = some rule) :
    rule ∈ publicRules setup created view hits current log known :=
  List.mem_append_left _ (curve_present setup _ _ _ (public_secret created view hits current log known secret secretKnown)
    _ (public_operand hits current known point pointKnown) rule actual)

/-- A known identity seed has the same optional static-DH edge on a known peer without requiring that a source owner stored the seed. -/
theorem known_static (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (secret point : ratchet.RatchetChain) (secretKnown : .bytes secret ∈ known) (pointKnown : .bytes point ∈ known)
    (rule : Rule source KemSK)
    (actual : staticDh setup.joint (PqxdhPhase2InputBytes.word secret.bytes) (PqxdhPhase2InputBytes.word point.bytes) = some rule) :
    rule ∈ publicRules setup created view hits current log known :=
  List.mem_append_left _ (static_present setup _ _ _ (public_secret created view hits current log known secret secretKnown)
    _ (public_operand hits current known point pointKnown) rule actual)

/-- Every known raw32 public encoding has its actual optional public-conversion edge before a protocol conversion call occurs. -/
theorem known_conversion (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array U8 151#usize)) (view : AdapterPublicWrapperState.MaterialView source KemSK)
    (hits : List (Hit (n := n) (source := source) (P := P) (KemSK := KemSK)))
    (current : RegistrationNativeKemServerState.State n source)
    (log : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P)
    (known : List (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK))
    (word : ratchet.RatchetChain) (present : .bytes word ∈ known) (rule : Rule source KemSK)
    (actual : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.conversion setup.source.crypto word.bytes = some rule) :
    rule ∈ publicRules setup created view hits current log known :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨.bytes word, present, actual⟩)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.static_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.static_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.curve_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.curve_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.snapshot_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.snapshot_seed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.final_operand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.final_operand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_operand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_operand

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_curve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_static

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_secret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.public_secret

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.known_curve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.known_curve

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.known_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.known_static

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.known_conversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.known_conversion
