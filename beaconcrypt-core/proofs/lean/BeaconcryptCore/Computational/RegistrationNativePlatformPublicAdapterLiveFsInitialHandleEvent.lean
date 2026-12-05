-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandleClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialCompileTargetEvent
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitnessWorldBlocked
/-! Initial event components retain the original public designation and earliest actual KEM-key match. Structural freshness uses the original protected addresses without byte material; the byte freshness gate remains in the world-side event, and the captured root-handle condition remains explicit. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open RegistrationNativePlatformPublicAdapterLiveFsHandleWord (StateH)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (History)
open PqxdhSecretInputKdf (RootOutput)
open ratchet (RatchetChain)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

/-- The initial handle witness retains the same selected session, token, owner and opaque root. -/
structure WitnessH (budget : PqxdhDeploymentInterface.Budget) (Root : Type) where
  session : Session budget
  token : Nat
  owner : Nat
  root : Root

/-- Only the explicit blocked-byte field is absent from the handle witness. -/
def sourceWitnessH {budget : PqxdhDeploymentInterface.Budget} (held : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget) : WitnessH budget RatchetChain :=
  ⟨held.session, held.token, held.owner, held.root⟩

/-- Root realization changes no selected address or public coordinate. -/
def mapWitnessH {Root : Type} {budget : PqxdhDeploymentInterface.Budget}
    (f : Root → RatchetChain) (held : WitnessH budget Root) : WitnessH budget RatchetChain :=
  ⟨held.session, held.token, held.owner, f held.root⟩

open Classical in
/-- The original deterministic decoder uses the actual pre-Build view and earliest public-key match. -/
noncomputable def witnessH {Root : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI Root source KemSK) : Option (WitnessH budget Root) := do
  let held ← before.selected
  let root ← held.view.tokens held.session
  let transcript := RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix held.publicBefore
  let accept ← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript held.session
  let publicKey ← RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey crypto.crypto
    (RegistrationNativeWire.ledgerCodec wire) transcript held.session
  let creation ← held.view.roster.keys.findIdx? fun key => decide (key = publicKey)
  if creation < held.view.roster.keys.length then
    if acceptFits : accept < budget.accept then
      if creationFits : creation < budget.capacity then
        some ⟨(⟨accept, acceptFits⟩, ⟨creation, creationFits⟩), held.session, creation, root⟩
      else none
    else none
  else none

/-- The structural record witness retains only original owner/token addresses and initial position. -/
def publicWitnessH {Root : Type} {budget : PqxdhDeploymentInterface.Budget}
    (held : WitnessH budget Root) : RegistrationNativePlatformPublicAdapterLiveFsEvents.Witness budget :=
  ⟨⟨held.session, .serverToBeacon, ⟨0, by unfold RegistrationNativePlatformPublicAdapterLiveFsEvents.depthBound; omega⟩⟩, held.owner, [held.token], []⟩

/-- Original successful-address structural freshness is independent of root bytes and blocked byte lists. -/
def StructFreshH {Root : Type} {budget : PqxdhDeploymentInterface.Budget}
    (held : WitnessH budget Root) (history : History source KemSK) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveFsEvents.StructFresh (publicWitnessH held) history

open Classical in
/-- Original public J uses the retained actual token presence and original designation transcript. -/
noncomputable def jH {Root : Type} (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (before : StateGI Root source KemSK) : Bool :=
  before.selected.any fun held => decide (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.PublicJ crypto (RegistrationNativeWire.ledgerCodec wire)
    ⟨held.session, (held.view.tokens held.session).isSome, held.publicBefore⟩)

open Classical in
/-- Handle eligibility retains original J and structural freshness; byte freshness remains world-side. -/
noncomputable def eligibleH {Root : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (before : StateGI Root source KemSK) : Bool :=
  jH crypto.crypto wire before && decide (∃ held, witnessH crypto wire budget before = some held ∧ StructFreshH held before.core.history)

open Classical in
/-- Original correctness compares the actual final application guess to the external bit argument. -/
noncomputable def eligibleCorrectH {Root Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (guess : Value → Bool) (bit : Bool) (value : Value) (before : StateGI Root source KemSK) : Bool :=
  eligibleH crypto wire budget before && decide (guess value = bit)

/-- The root gate reads precisely the selected pre-Build token root, never a later root table. -/
def capturedRoot {Root : Type} (before : StateGI Root source KemSK) : Option Root :=
  before.selected.bind fun held => held.view.tokens held.session

/-- The complete initial outcome keeps the complete current client and Word state. -/
abbrev IPoint (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK Value : Type) :=
  Value × (StateGI Handle source KemSK × StateH n source P KemSK)

open Classical in
/-- The public initial decision retains sticky stop, original eligibility/correctness, session and captured-root gates. -/
noncomputable def okI {P Value : Type} (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (wire : RegistrationNativeWire.Wire) (budget : PqxdhDeploymentInterface.Budget)
    (target : Session budget) (winning : Bool) (guess : Value → Bool) (bit : Bool)
    (point : IPoint n source P KemSK Value) : Bool :=
  !point.2.1.core.flag &&
    (if winning then eligibleCorrectH crypto wire budget guess bit point.1 point.2.1 else eligibleH crypto wire budget point.2.1) &&
    decide (∃ held, witnessH crypto wire budget point.2.1 = some held ∧ held.session = target) &&
    decide (capturedRoot point.2.1 = some .root)

/-- The initial payload always selects the first Server-to-Beacon lineage position. -/
def tposI {P Value : Type} (_point : IPoint n source P KemSK Value) : Option (Direction × Nat) :=
  some (.serverToBeacon, 0)

/-- Both initial lineages have exactly the original position-zero span. -/
def spanI {P Value : Type} (_direction : Direction) (_point : IPoint n source P KemSK Value) : Nat := 1

/-- Every chronological disclosed value contributes its original candidate, including all root-input blocks. -/
noncomputable def candsI {P Value : Type} (point : IPoint n source P KemSK Value) : List RootOutput :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known [] point.2.1.core.history).map
    RawCtxSelectedQueryTrace.rootVector

/-- The byte projection computes the original deterministic witness, forgetting only blocked byte metadata. -/
theorem witnessH_source (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    witnessH crypto wire budget (projI before) = sourceWitnessH <$> RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness crypto wire budget before := by
  rcases before with ⟨lowerState, selected, transcript, application, ordinal⟩
  cases selected with
  | none => rfl
  | some held =>
    simp only [witnessH, RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientWitness, projI,
      Option.map_some, Option.bind_eq_bind, Option.bind_some, dispatchI, sourceView,
      RegistrationNativePlatformPublicAdapterLiveFsCellKernelWitnessPublic.roster, List.length_map, Option.map_eq_map, Option.map_bind, Function.comp_def]
    congr 1
    funext root
    congr 1
    funext accepted
    congr 1
    funext publicKey
    congr 1
    funext creation
    by_cases ownerFits : creation < held.opening.beacons.length <;>
      by_cases acceptFits : accepted < budget.accept <;>
      by_cases creationFits : creation < budget.capacity <;>
      simp [ownerFits, acceptFits, creationFits, sourceWitnessH]

/-- The structural source freshness gate is exactly the world-free address gate. -/
theorem structFreshH_source {budget : PqxdhDeploymentInterface.Budget} (held : RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness budget)
    (history : History source KemSK) :
    StructFreshH (sourceWitnessH held) history ↔ RegistrationNativePlatformPublicAdapterLiveFsInitialEvents.StructFresh held history := Iff.rfl

/-- Public J is unchanged by the complete initial source projection. -/
theorem jH_source (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire) (before : RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.ClientState n source KemSK) :
    jH crypto wire (projI before) = RegistrationNativePlatformPublicAdapterLiveFsInitialCompile.clientJ crypto wire before := by
  rcases before with ⟨lowerState, selected, transcript, application, ordinal⟩
  cases selected <;> rfl

/-- Position-zero spans are exactly the original public directionSpan, for either direction. -/
theorem spanI_directionSpan {P Value : Type} (direction : Direction) (point : IPoint n source P KemSK Value) :
    spanI direction point = RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.directionSpan .serverToBeacon 0 direction := by
  cases direction <;> rfl

#guard_full_output_values okI includes [eligibleCorrectH, eligibleH, capturedRoot, witnessH]
#guard_full_output_values eligibleH includes [jH, witnessH]
#guard_full_output_values candsI includes [RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.known, RawCtxSelectedQueryTrace.rootVector]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.WitnessH' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.WitnessH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.sourceWitnessH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.sourceWitnessH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.mapWitnessH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.mapWitnessH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.witnessH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.witnessH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.publicWitnessH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.publicWitnessH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.StructFreshH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.StructFreshH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.jH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.jH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.eligibleH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.eligibleH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.eligibleCorrectH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.eligibleCorrectH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.capturedRoot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.capturedRoot

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.IPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.IPoint

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.okI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.okI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.tposI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.tposI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.spanI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.spanI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.candsI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.candsI

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.witnessH_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.witnessH_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.structFreshH_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.structFreshH_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.jH_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.jH_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.spanI_directionSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialHandle.spanI_directionSpan
