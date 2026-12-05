-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource
/-! Actual public-key algorithms on known seed/scalar bytes contribute dependency rules even before a protocol publication. The values of private source inventories are only rule premises, never facts. All raw32 roles share byte aliases. This finite source inventory is not unrestricted public-computation closure or a key-free executable observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules (Hit raw rawValues peers)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction (staticDh curveDh)
variable {n : Nat} {I KemSK P R : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

noncomputable def word (value : PqxdhJointIdentity.IdentitySeed) : ratchet.RatchetChain :=
  ⟨PqxdhRootTableInitialization.rootArray value⟩

noncomputable def edPublic (setup : PqxdhServerAuthExperiment.Setup base KemSK) (seed : PqxdhJointIdentity.IdentitySeed) : Rule source KemSK :=
  ⟨[Value.bytes (word seed)], Value.bytes (word (setup.joint.publicKeys seed).ed25519)⟩

noncomputable def convertedPublic (setup : PqxdhServerAuthExperiment.Setup base KemSK) (seed : PqxdhJointIdentity.IdentitySeed) : Rule source KemSK :=
  ⟨[Value.bytes (word seed)], Value.bytes (word (setup.joint.publicKeys seed).convertedX25519)⟩

noncomputable def scalarPublic (setup : PqxdhServerAuthExperiment.Setup base KemSK) (scalar : PqxdhJointGapDh.ScalarBytes) : Rule source KemSK :=
  ⟨[Value.bytes (word scalar)], Value.bytes (word (setup.dh.publicKey scalar))⟩

noncomputable def convertSeed (setup : PqxdhServerAuthExperiment.Setup base KemSK) (seed : PqxdhJointIdentity.IdentitySeed) : Option (Rule source KemSK) :=
  (PqxdhServerAuthExperiment.toWord32 (setup.source.crypto.xsk (setup.secretOfSeed seed).toList)).map
    (fun output => ⟨[Value.bytes (word seed)], Value.bytes ⟨output⟩⟩)

noncomputable def rules (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed) : List (Rule source KemSK) :=
  secrets.flatMap (fun seed => [edPublic setup seed, convertedPublic setup seed, scalarPublic setup seed] ++ (convertSeed setup seed).toList)

noncomputable def outputs (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed) : List PqxdhJointIdentity.PeerEncoding :=
  secrets.flatMap (fun seed => [(setup.joint.publicKeys seed).ed25519, (setup.joint.publicKeys seed).convertedX25519, setup.dh.publicKey seed])

noncomputable def convertedSeeds (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed) : List PqxdhJointIdentity.IdentitySeed :=
  secrets.filterMap (fun seed => (PqxdhServerAuthExperiment.toWord32 (setup.source.crypto.xsk (setup.secretOfSeed seed).toList)).map PqxdhPhase2InputBytes.word)

noncomputable def recipes (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed)
    (points : List PqxdhJointIdentity.PeerEncoding) : List (Rule source KemSK) :=
  rules setup secrets ++ RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeDh.recipes setup
    (secrets ++ convertedSeeds setup secrets) (points ++ outputs setup secrets)

omit material platform ed in
/-- An inventoried actual seed contributes all three actual public-key computations, even when the corresponding bytes have not yet been emitted. No public output is given as a fact. -/
theorem present (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed)
    (seed : PqxdhJointIdentity.IdentitySeed) (stored : seed ∈ secrets) :
    edPublic (source := source) setup seed ∈ rules setup secrets ∧
    convertedPublic (source := source) setup seed ∈ rules setup secrets ∧
    scalarPublic (source := source) setup seed ∈ rules setup secrets := by
  constructor
  · exact List.mem_flatMap.mpr ⟨seed, stored, List.mem_append_left _ (by simp)⟩
  constructor
  · exact List.mem_flatMap.mpr ⟨seed, stored, List.mem_append_left _ (by simp)⟩
  · exact List.mem_flatMap.mpr ⟨seed, stored, List.mem_append_left _ (by simp)⟩

omit material platform ed in
/-- Known-source seed conversion retains the literal source xsk output and optional width rejection. -/
theorem conversion_present (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed)
    (seed : PqxdhJointIdentity.IdentitySeed) (stored : seed ∈ secrets) (actual : Rule source KemSK)
    (returned : convertSeed setup seed = some actual) : actual ∈ rules setup secrets :=
  List.mem_flatMap.mpr ⟨seed, stored, List.mem_append_right _ (by simp only [returned, Option.toList_some, List.mem_singleton])⟩

omit material platform ed in
/-- The same known seed derives its actual Ed public bytes without a publication premise. -/
theorem ed_derived (setup : PqxdhServerAuthExperiment.Setup base KemSK) (actualRules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (seed : PqxdhJointIdentity.IdentitySeed) (present : edPublic setup seed ∈ actualRules)
    (input : Derivable actualRules known (.bytes (word seed))) :
    Derivable actualRules known (.bytes (word (setup.joint.publicKeys seed).ed25519)) := by
  exact Derivable.rule _ present (by intro value member; simp only [edPublic, List.mem_singleton] at member; subst value; exact input)

omit material platform ed in
/-- The public converted identity key is derivable from the same known seed, independent of any source publication. -/
theorem converted_derived (setup : PqxdhServerAuthExperiment.Setup base KemSK) (actualRules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (seed : PqxdhJointIdentity.IdentitySeed) (present : convertedPublic setup seed ∈ actualRules)
    (input : Derivable actualRules known (.bytes (word seed))) :
    Derivable actualRules known (.bytes (word (setup.joint.publicKeys seed).convertedX25519)) := by
  exact Derivable.rule _ present (by intro value member; simp only [convertedPublic, List.mem_singleton] at member; subst value; exact input)

omit material platform ed in
/-- An already known scalar derives the actual source public point before an ephemeral public key is emitted. -/
theorem scalar_derived (setup : PqxdhServerAuthExperiment.Setup base KemSK) (actualRules : List (Rule source KemSK)) (known : List (Value source KemSK))
    (scalar : PqxdhJointGapDh.ScalarBytes) (present : scalarPublic setup scalar ∈ actualRules)
    (input : Derivable actualRules known (.bytes (word scalar))) :
    Derivable actualRules known (.bytes (word (setup.dh.publicKey scalar))) := by
  exact Derivable.rule _ present (by intro value member; simp only [scalarPublic, List.mem_singleton] at member; subst value; exact input)

omit material platform ed in
/-- At most four public-algorithm dependency rules are added per retained/known seed; rejected xsk widths add no rule. -/
theorem rules_bound (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed) :
    (rules (source := source) setup secrets).length ≤ 4 * secrets.length := by
  induction secrets with
  | nil => simp [rules]
  | cons seed rest ih =>
    simp only [rules, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    have optional : (convertSeed (source := source) setup seed).toList.length ≤ 1 := by cases convertSeed (source := source) setup seed <;> simp
    omega

omit material platform ed in
/-- Generated public points are included as possible DH operands, but the DH edges still require that point's raw bytes and scalar/seed as explicit knowledge premises. -/
theorem output_present (setup : PqxdhServerAuthExperiment.Setup base KemSK) (secrets : List PqxdhJointIdentity.IdentitySeed)
    (seed : PqxdhJointIdentity.IdentitySeed) (present : seed ∈ secrets) :
    (setup.joint.publicKeys seed).ed25519 ∈ outputs setup secrets ∧
    (setup.joint.publicKeys seed).convertedX25519 ∈ outputs setup secrets ∧
    setup.dh.publicKey seed ∈ outputs setup secrets := by
  constructor
  · exact List.mem_flatMap.mpr ⟨seed, present, by simp⟩
  constructor
  · exact List.mem_flatMap.mpr ⟨seed, present, by simp⟩
  · exact List.mem_flatMap.mpr ⟨seed, present, by simp⟩

omit material platform ed in
/-- All three public-key rules are the literal known-input source algorithms used by the key-free recipe VM, with raw32/peer retyping preserving every byte. -/
theorem vm_public (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (functional : PqxdhChallengeSecretRouting.FunctionalDecapsulation setup.kem) (seed : PqxdhJointIdentity.IdentitySeed) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.result (source := source) setup functional (.edPublic (word seed)) = some (edPublic setup seed).output ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.result (source := source) setup functional (.convertedPublic (word seed)) = some (convertedPublic setup seed).output ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.result (source := source) setup functional (.scalarPublic (word seed)) = some (scalarPublic setup seed).output := by
  have roundtrip : PqxdhPhase2GapDhSource.peer (word seed).bytes = seed := by
    change PqxdhPhase2InputBytes.word (PqxdhRootTableInitialization.rootArray seed) = seed
    exact PqxdhPhase2InputBytes.word_rootArray seed
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource.result, roundtrip, edPublic, convertedPublic, scalarPublic]
  exact ⟨rfl, rfl, rfl⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.conversion_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.conversion_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.ed_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.ed_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.converted_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.converted_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.scalar_derived' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.scalar_derived

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.rules_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.rules_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.output_present' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.output_present

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.vm_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgePublic.vm_public
