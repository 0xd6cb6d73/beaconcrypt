-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSourceStart
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterKemTargetRouting
import BeaconcryptCore.Computational.RawCtxSourceChainHandles

/-! The initial-payload witness is read deterministically from the actual selected source opening and retained pre-Build token. The physical opening supplies the KEM pool; its matching creation index is the source-derived owner handle. The forbidden byte values are the actual token root, the two initial-label chain halves and the initial Server-to-Beacon record key. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource
open RegistrationNativePlatformPublicAdapterSourceEvents (Event Log)
variable {n : Nat} {KemSK R P : Type}

/-- Private data of the challenged initial record; no field is returned by the public oracle. -/
structure Witness (budget : PqxdhDeploymentInterface.Budget) where
  session : RegistrationNativePlatformPublicAdapterTargetCoordinates.Target budget
  token : Nat
  owner : Nat
  root : ratchet.RatchetChain
  blocked : List ratchet.RatchetChain

/-- Exactly the actual root, both initial halves and the initial Server-to-Beacon record key are byte-blocked. -/
noncomputable def initialBlocks (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (root : ratchet.RatchetChain) : List ratchet.RatchetChain :=
  let parent : RawCtxSourceChainHandles.Chain ratchet.RatchetChain := .root root
  [root, RawCtxSourceChainHandles.chainOf source id (.initialFirst parent),
    RawCtxSourceChainHandles.chainOf source id (.initialSecond parent),
    RawCtxSourceChainHandles.chainOf source id (.first (.initialFirst parent))]

section Decode
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]

open Classical in
/-- Decode the selected literal Build opening, present token and smallest matching actual KEM pool row. Owner identity is the row's recorded index, whose source correctness is proved separately. -/
noncomputable def decode (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (trace : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Private R)
    (clock : Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock) (log : Log n KemSK R P) :
    Option (Witness budget) := do
  let dispatch ← trace.selected
  let marked ← clock
  let opened ← openingAt marked.sourceOrdinal log
  match opened.query with
  | .inl (.inr (.build session (some _payload))) =>
    if session = dispatch.session ∧ marked.session = dispatch.session then
      let token ← dispatch.before.tokens session
      let transcript := RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore
      let accept ← RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire transcript session
      let publicKey ← RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey source.crypto
        (RegistrationNativeWire.ledgerCodec wire) transcript session
      let creation ← (opened.stored.backend.1.pool.keys.map Prod.fst).findIdx? fun key => decide (key = publicKey)
      if creation < opened.stored.nextOwner then
        if acceptFits : accept < budget.accept then
          if creationFits : creation < budget.capacity then
            let root := token.registration.agreement.root
            some ⟨(⟨accept, acceptFits⟩, ⟨creation, creationFits⟩), session, creation, root, initialBlocks source root⟩
          else none
        else none
      else none
    else none
  | _ => none

/-- Missing private dispatch means that no initial-record witness exists. -/
theorem decode_no_dispatch (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (trace : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Private R)
    (clock : Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock) (log : Log n KemSK R P)
    (missing : trace.selected = none) : decode source wire budget trace clock log = none := by
  simp only [decode, missing]
  rfl

/-- Missing actual dispatch clock means that no source opening can be selected. -/
theorem decode_no_clock (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (trace : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Private R)
    (log : Log n KemSK R P) : decode source wire budget trace none log = none := by
  cases chosen : trace.selected <;> simp only [decode, chosen] <;> rfl

/-- The successful deterministic decoder retains every exact source selector and the root-derived forbidden list. -/
structure Decoded (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (trace : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Private R)
    (clock : Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock) (log : Log n KemSK R P)
    (w : Witness budget) where
  dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R
  marked : RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock
  opened : Opening n KemSK R P
  payload : Slice U8
  token : beaconcrypt_public_wrapper.server.RegistrationOutput
  publicKey : PqxdhKemIndCca.MlKem768PublicKey
  selected : trace.selected = some dispatch
  timed : clock = some marked
  opening : openingAt marked.sourceOrdinal log = some opened
  command : opened.query = .inl (.inr (.build w.token (some payload)))
  session : w.token = dispatch.session
  clockSession : marked.session = dispatch.session
  present : dispatch.before.tokens w.token = some token
  parsed : RegistrationNativePlatformPublicAdapterTargetCoordinates.parsedOrdinal wire
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore) w.token = some w.session.1.val
  encapsulation : RegistrationNativePlatformPublicAdapterKemTargetRouting.encapsulationKey source.crypto
    (RegistrationNativeWire.ledgerCodec wire)
    (RegistrationNativePlatformPublicAdapterInitialPayloadEligibility.designationPrefix dispatch.publicBefore) w.token = some publicKey
  creation : (opened.stored.backend.1.pool.keys.map Prod.fst).findIdx? (fun key => decide (key = publicKey)) = some w.session.2.val
  owner : w.owner = w.session.2.val
  ownerBound : w.owner < opened.stored.nextOwner
  root : w.root = token.registration.agreement.root
  blocked : w.blocked = initialBlocks source w.root

/-- A returned witness uses only its actual selected source opening, literal frozen token and matching physical pool row. -/
theorem decode_receipt (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (wire : RegistrationNativeWire.Wire)
    (budget : PqxdhDeploymentInterface.Budget) (trace : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Private R)
    (clock : Option RegistrationNativePlatformPublicAdapterLiveDisclosureInitialClock.Clock) (log : Log n KemSK R P)
    (w : Witness budget) (found : decode source wire budget trace clock log = some w) :
    Nonempty (Decoded source wire budget trace clock log w) := by
  simp only [decode, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨dispatch, selected, marked, timed, opened, opening, continued⟩ := found
  split at continued
  · rename_i session payload command
    split at continued
    · rename_i agrees
      simp only [Option.bind_eq_some_iff] at continued
      obtain ⟨token, present, accept, parsed, publicKey, encapsulation, creation, row, continued⟩ := continued
      split_ifs at continued with ownerFits acceptFits creationFits; cases continued
      exact ⟨⟨dispatch, marked, opened, payload, token, publicKey, selected, timed, opening, command,
        agrees.1, agrees.2, present, parsed, encapsulation, row, rfl, ownerFits, rfl, rfl⟩⟩
    · cases continued
  · cases continued

end Decode
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Witness

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.initialBlocks

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_no_dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_no_dispatch

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_no_clock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_no_clock

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Decoded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.Decoded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsInitialWitnessSource.decode_receipt
