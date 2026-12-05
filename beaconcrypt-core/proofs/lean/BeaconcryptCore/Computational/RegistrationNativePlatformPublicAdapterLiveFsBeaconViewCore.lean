-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsRootFreeSide
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureLineageClockBounds
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsWitness
/-! Root birth metadata kept privately by the live FS reduction. Beacon metadata has no Server session; Server metadata retains its actual consumed Build session. The blocked lineage is computed from the role and root, without exposing source receipts to the external adversary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore
open BeaconcryptCore.Refinement
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner)
open RegistrationNativePlatformPublicAdapterLiveDisclosureLineageShadow (Birth Origin scan empty)
open RegistrationNativePlatformPublicAdapterLiveFsRootFree (Obs)
open RegistrationNativePlatformPublicAdapterSourceEvents (Log)
open RawCtxSourceChainHandles (Chain chainOf)
open ratchet (RatchetChain)

inductive Kind where
  | server
  | beacon
  deriving DecidableEq

structure RootInfo where
  kind : Kind
  root : RatchetChain
  session : Option Nat

abbrev ClientRoots := RecordOwner → Option RootInfo

def kindOf : Birth → Kind
  | .server _ _ => .server
  | .beacon _ _ => .beacon

def lastFixed (obs : Obs) : Option RatchetChain :=
  obs.foldl (fun previous reply => match reply with
    | .None => previous
    | .Some bytes => some ⟨bytes⟩) none

/-- A single successful actual root reply selects its literal bytes. -/
theorem lastFixed_singleton (root : RatchetChain) : lastFixed [.Some root.bytes] = some root := by
  cases root
  rfl

/-- A successful root in an observation with at most one reply is exactly the root selected by the client. -/
theorem lastFixed_unique (obs : Obs) (root : RatchetChain)
    (short : obs.length ≤ 1) (present : .Some root.bytes ∈ obs) : lastFixed obs = some root := by
  cases obs with
  | nil => simp at present
  | cons first rest =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at present
      rw [← present]
      exact lastFixed_singleton root
    | cons second rest =>
      simp only [List.length_cons] at short
      omega

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations]
variable {n : Nat} {KemSK R P : Type}

noncomputable def info (log : Log n KemSK R P) (origin : Origin) : RootInfo :=
  ⟨kindOf origin.birth, origin.birth.root, match origin.birth with
    | .beacon _ _ => none
    | .server _ _ => ((RegistrationNativePlatformPublicAdapterLiveDisclosureRootBuildAuthentication.scan log).builds origin.callback).map (·.session)⟩

noncomputable def roots (log : Log n KemSK R P) : ClientRoots :=
  fun owner => ((scan log empty).roots owner).map (info log)

noncomputable def finishUpdate (index : Nat) (reply : Option Pqxdh.Bytes) (obs : Obs) (before : ClientRoots) : ClientRoots :=
  match reply with
  | none => before
  | some _ => Function.update before (.beacon index) ((lastFixed obs).map fun root => ⟨.beacon, root, none⟩)

omit material platform ed in
/-- The public callback result alone determines whether the private Beacon birth table changes. -/
theorem finish_none (index : Nat) (obs : Obs) (before : ClientRoots) :
    finishUpdate index none obs before = before := rfl

noncomputable def sendOriginOf (kind : Kind) (root : RatchetChain) : Chain RatchetChain :=
  match kind with
  | .server => .initialFirst (.root root)
  | .beacon => .initialSecond (.root root)

noncomputable def blockedOf (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (kind : Kind) (root : RatchetChain) (position : Nat) : List RatchetChain :=
  RawCtxLiveLineage.forbidden crypto id (RawCtxSourceLineagePositions.inputAt (sendOriginOf kind root) position) ++
    [chainOf crypto id (.initialFirst (.root root)), chainOf crypto id (.initialSecond (.root root))]

omit material platform ed in
/-- The source witness's blocked byte list uses only the private client birth role, root and tested send position. -/
theorem blocked_info (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (birth : Birth) (position : Nat) :
    RegistrationNativePlatformPublicAdapterLiveFsWitness.blocked crypto birth position =
      blockedOf crypto (kindOf birth) birth.root position := by
  cases birth <;> rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.kindOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.kindOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed_singleton

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.lastFixed_unique

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.info

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.roots

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finishUpdate

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finish_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.finish_none

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.sendOriginOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blockedOf

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blocked_info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsBeaconViewCore.blocked_info
