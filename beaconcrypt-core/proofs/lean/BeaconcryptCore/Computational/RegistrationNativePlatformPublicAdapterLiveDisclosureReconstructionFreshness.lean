-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology
import BeaconcryptCore.Computational.RawCtxChainInitialization
/-! Reconstruction-aware target freshness uses the actual finite source dependency DAG, all exact historical read replies and the authentication callback ordinal. It permits later descendant chains and later signing credentials when they cannot reconstruct the protected material; source erasure never deletes earlier knowledge. Target descriptors contain no chosen bit or application bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value Rule Derivable normalize)
open RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology (Receipt)
open RawCtxSourceChainHandles (Chain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

structure Target (source : RegistrationNativeMldsa.Source) where
  input : Chain RatchetChain
  authenticated : Nat
  edAuthorities : List PqxdhJointIdentity.IdentitySeed
  mlAuthorities : List source.SigningKey

def known (priorKnowledge : List (Value source KemSK)) (reads : List (Receipt source KemSK)) : List (Value source KemSK) :=
  priorKnowledge ++ reads.flatMap (fun receipt => normalize receipt.reply)

def beforeAuthentication (target : Target source) (reads : List (Receipt source KemSK)) : List (Receipt source KemSK) :=
  reads.filter (fun receipt => receipt.sourceOrdinal < target.authenticated)

noncomputable def blocked (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (target : Target source) : List RatchetChain :=
  RawCtxLiveLineage.forbidden crypto id target.input

def MaterialFresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) : Prop :=
  ∀ value ∈ blocked crypto target, ¬ Derivable rules (known priorKnowledge reads) (Value.bytes value)

def AuthorityFresh (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) : Prop :=
  (∀ seed ∈ target.edAuthorities, ¬ Derivable rules (known priorKnowledge (beforeAuthentication target reads))
      (Value.bytes ⟨PqxdhRootTableInitialization.rootArray seed⟩)) ∧
    (∀ secret ∈ target.mlAuthorities, ¬ Derivable rules (known priorKnowledge (beforeAuthentication target reads)) (Value.mldsa secret))

def Fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) : Prop :=
  MaterialFresh crypto rules priorKnowledge target reads ∧ AuthorityFresh rules priorKnowledge target reads

/-- All exact disclosure atoms remain known after additional reads and source-field erasure. -/
theorem known_append (priorKnowledge : List (Value source KemSK)) (first later : List (Receipt source KemSK)) :
    known priorKnowledge (first ++ later) = known priorKnowledge first ++ later.flatMap (fun receipt => normalize receipt.reply) := by
  simp only [known, List.flatMap_append, List.append_assoc]

/-- A reply from any owner or field contributes its literal normalized value to this same knowledge history. -/
theorem normalized_known (priorKnowledge : List (Value source KemSK)) (reads : List (Receipt source KemSK))
    (receipt : Receipt source KemSK) (present : receipt ∈ reads) (value : Value source KemSK)
    (normalized : value ∈ normalize receipt.reply) : value ∈ known priorKnowledge reads := by
  exact List.mem_append_right priorKnowledge (List.mem_flatMap.mpr ⟨receipt, present, normalized⟩)

/-- Reading a forbidden value under any other owner, field, direction or wire sequence invalidates target material freshness. -/
theorem exposed_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK))
    (receipt : Receipt source KemSK) (present : receipt ∈ reads) (value : RatchetChain)
    (forbidden : value ∈ blocked crypto target) (normalized : Value.bytes value ∈ normalize receipt.reply) :
    ¬ Fresh crypto rules priorKnowledge target reads := by
  intro fresh
  exact fresh.1 value forbidden (Derivable.given _ (normalized_known priorKnowledge reads receipt present _ normalized))

/-- A disclosure at a boundary after the authenticating callback does not retroactively supply signing authority before authentication. -/
theorem late_authority_history (target : Target source) (reads : List (Receipt source KemSK))
    (receipt : Receipt source KemSK) (later : target.authenticated ≤ receipt.sourceOrdinal) :
    beforeAuthentication target (reads ++ [receipt]) = beforeAuthentication target reads := by
  simp [beforeAuthentication, Nat.not_lt.mpr later]

/-- Future post-authentication signing-key disclosure retains the old authority condition; material reconstruction is checked separately against all replies. -/
theorem late_authority (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) (receipt : Receipt source KemSK)
    (later : target.authenticated ≤ receipt.sourceOrdinal) :
    AuthorityFresh rules priorKnowledge target (reads ++ [receipt]) ↔ AuthorityFresh rules priorKnowledge target reads := by
  unfold AuthorityFresh
  rw [late_authority_history target reads receipt later]

/-- The initial payload descriptor exists from the frozen actual token and authenticating receipt, even when Build never installs a record birth. -/
def initial (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (ed : List PqxdhJointIdentity.IdentitySeed) (ml : List source.SigningKey) : Target source :=
  ⟨RawCtxChainInitialization.initialSend false (.root receipt.registration.agreement.root), receipt.callback, ed, ml⟩

/-- Initial sequence-one material and authentication use the frozen actual token and its earlier Accept callback, never Build/Finish birth time. -/
theorem initial_descriptor (receipt : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt)
    (ed : List PqxdhJointIdentity.IdentitySeed) (ml : List source.SigningKey) :
    (initial receipt ed ml).input = .initialFirst (.root receipt.registration.agreement.root) ∧
      (initial receipt ed ml).authenticated = receipt.callback := ⟨rfl, rfl⟩


/-- More historical replies never revoke previously derivable information. -/
theorem known_mono (priorKnowledge : List (Value source KemSK))
    {first later : List (Receipt source KemSK)} (included : first ⊆ later) :
    known priorKnowledge first ⊆ known priorKnowledge later := by
  intro value present
  rcases List.mem_append.mp present with original | disclosed
  · exact List.mem_append_left _ original
  · obtain ⟨receipt, reached, actual⟩ := List.mem_flatMap.mp disclosed
    exact normalized_known priorKnowledge later receipt (included reached) value actual

/-- Earlier compromising observations cannot become fresh when a source field is later erased. -/
theorem history_retained (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (first later : List (Receipt source KemSK))
    (fresh : Fresh crypto rules priorKnowledge target (first ++ later)) :
    Fresh crypto rules priorKnowledge target first := by
  have allKnown := known_mono priorKnowledge (List.subset_append_left first later)
  have earlier : beforeAuthentication target first ⊆ beforeAuthentication target (first ++ later) := by
    intro receipt present
    obtain ⟨reached, early⟩ := List.mem_filter.mp present
    exact List.mem_filter.mpr ⟨List.mem_append_left _ reached, early⟩
  have authKnown := known_mono priorKnowledge earlier
  constructor
  · intro value forbidden derived
    exact fresh.1 value forbidden (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.monotone
      (fun _ present => present) allKnown derived)
  · constructor
    · intro seed targetSeed derived
      exact fresh.2.1 seed targetSeed (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.monotone
        (fun _ present => present) authKnown derived)
    · intro secret targetSecret derived
      exact fresh.2.2 secret targetSecret (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.monotone
        (fun _ present => present) authKnown derived)

/-- Reconstruction of any target key or actual finite ancestor invalidates material freshness, including multi-field reconstruction. -/
theorem derived_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) (value : RatchetChain)
    (forbidden : value ∈ blocked crypto target)
    (derived : Derivable rules (known priorKnowledge reads) (Value.bytes value)) :
    ¬ Fresh crypto rules priorKnowledge target reads := fun fresh => fresh.1 value forbidden derived

/-- A literal retained root-input disclosure computes that exact input's root and invalidates a target when those resulting bytes are protected. -/
theorem whole_input_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) (input : pqxdh.RootKeyInput)
    (actual : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.wholeInput crypto.crypto input ∈ rules)
    (receipt : Receipt source KemSK) (reached : receipt ∈ reads) (returned : receipt.reply = some (.rootInput input))
    (forbidden : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue crypto.crypto input ∈ blocked crypto target) :
    ¬ Fresh crypto rules priorKnowledge target reads := by
  apply derived_not_fresh crypto rules priorKnowledge target reads _ forbidden
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.whole_derived crypto.crypto input rules _ actual
  apply normalized_known priorKnowledge reads receipt reached
  rw [returned]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.input_present input

/-- Even without a whole-input reveal, six components accumulated under distinct fields reconstruct the actual protected root. -/
theorem mixed_components_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) (input : pqxdh.RootKeyInput)
    (actual : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components crypto.crypto input ∈ rules)
    (components : ∀ index : Fin 6, Derivable rules (known priorKnowledge reads)
      (Value.bytes (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input index)))
    (forbidden : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.rootValue crypto.crypto input ∈ blocked crypto target) :
    ¬ Fresh crypto rules priorKnowledge target reads :=
  derived_not_fresh crypto rules priorKnowledge target reads _ forbidden
    (RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_derived crypto.crypto input rules _ actual components)

/-- Before authentication, an ML secret read under any owner with the same opaque authority invalidates the target. -/
theorem mldsa_before_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) (secret : source.SigningKey)
    (authority : secret ∈ target.mlAuthorities) (receipt : Receipt source KemSK) (reached : receipt ∈ reads)
    (early : receipt.sourceOrdinal < target.authenticated) (returned : receipt.reply = some (.mldsa secret)) :
    ¬ Fresh crypto rules priorKnowledge target reads := by
  intro fresh
  apply fresh.2.2 secret authority
  apply Derivable.given
  apply normalized_known priorKnowledge (beforeAuthentication target reads) receipt
    (List.mem_filter.mpr ⟨reached, by simpa using early⟩)
  rw [returned]
  exact RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.mldsa_present secret

/-- Before authentication, raw32 aliases of an Ed seed grant its authority even when disclosed through a DH, chain or material field. -/
theorem ed_before_not_fresh (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (Rule source KemSK)) (priorKnowledge : List (Value source KemSK))
    (target : Target source) (reads : List (Receipt source KemSK)) (seed : PqxdhJointIdentity.IdentitySeed)
    (authority : seed ∈ target.edAuthorities) (receipt : Receipt source KemSK) (reached : receipt ∈ reads)
    (early : receipt.sourceOrdinal < target.authenticated)
    (returned : Value.bytes ⟨PqxdhRootTableInitialization.rootArray seed⟩ ∈ normalize receipt.reply) :
    ¬ Fresh crypto rules priorKnowledge target reads := by
  intro fresh
  apply fresh.2.1 seed authority
  exact Derivable.given _ (normalized_known priorKnowledge (beforeAuthentication target reads) receipt
    (List.mem_filter.mpr ⟨reached, by simpa using early⟩) _ returned)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.known_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.known_append

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.normalized_known' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.normalized_known

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.exposed_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.exposed_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.late_authority_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.late_authority_history

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.late_authority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.late_authority

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.initial_descriptor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.initial_descriptor

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.known_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.known_mono

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.history_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.history_retained

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.derived_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.derived_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.whole_input_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.whole_input_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.mixed_components_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.mixed_components_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.mldsa_before_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.mldsa_before_not_fresh

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.ed_before_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.ed_before_not_fresh
