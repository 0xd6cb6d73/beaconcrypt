-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordClasses
/-! Class-wise preservation and projection assemble into the three promoted client-layer premises. This intermediate assembly keeps five explicit local-proof contracts; the later unconditional endpoint must discharge every contract. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient (VSpec VQuery tau)
open RegistrationNativePlatformPublicAdapterLiveFsCellService.CellService (Handle)
open PqxdhSecretInputKdf (RootOutput)
section Assembly
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)
variable (roots : ClassLaws cfg rootIndex target .roots)
variable (birth : ClassLaws cfg rootIndex target .birth)
variable (ordinary : ClassLaws cfg rootIndex target .ordinary)
variable (reads : ClassLaws cfg rootIndex target .reads)
variable (frames : ClassLaws cfg rootIndex target .frames)

include roots birth ordinary reads frames

private theorem lawsFor : (kind : QueryClass) → ClassLaws cfg rootIndex target kind
  | .roots => roots
  | .birth => birth
  | .ordinary => ordinary
  | .reads => reads
  | .frames => frames

/-- Each actual handle query preserves the local invariant by its assigned class law. -/
theorem presH : ∀ root query state, InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg rootIndex target query).run state)),
      InvW cfg.setup.hmac result.2 :=
  fun root query state inv =>
    (lawsFor cfg rootIndex target roots birth ordinary reads frames (queryClass query)).presH root query state rfl inv

/-- Every lowered byte query preserves the same invariant by its assigned class law. -/
theorem presB : ∀ root query state, InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg rootIndex target) (tau (interp cfg root) query)).run state)),
      InvW cfg.setup.hmac result.2 :=
  fun root query state inv =>
    (lawsFor cfg rootIndex target roots birth ordinary reads frames (queryClass query)).presB root query state rfl inv

/-- The complete Word projection follows from the five scheduled query-class laws. The later unconditional assembly supplies all five proofs. -/
theorem word_lift : ∀ root query state, InvW cfg.setup.hmac state →
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg rootIndex target) (tau (interp cfg root) query)).run state) =
      (wordB cfg rootIndex target root query).run (projW cfg.setup.source root state) :=
  fun root query state inv =>
    (lawsFor cfg rootIndex target roots birth ordinary reads frames (queryClass query)).word root query state rfl inv

/-- The promoted client layer uses the concrete handler and fixed byte service; its bookkeeping law is the already-proved world-free client naturality. -/
noncomputable def clientLayer (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) :=
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.clientLayer
    (cells cfg) (interp cfg) cfg.setup.source.crypto serverKid bounds (some target.2.val)
    (wordB cfg rootIndex target) (wordH cfg rootIndex target) (projW cfg.setup.source) (InvW cfg.setup.hmac)
    (presH cfg rootIndex target roots birth ordinary reads frames)
    (presB cfg rootIndex target roots birth ordinary reads frames)
    (word_lift cfg rootIndex target roots birth ordinary reads frames)

end Assembly
#guard_full_output_values clientLayer includes [
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.clientLayer, wordH, wordB,
  RegistrationNativePlatformPublicAdapterLiveFsHandleClient.ledger_natural, word_lift]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.presH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.presH

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.presB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.presB

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.word_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.word_lift

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.clientLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.clientLayer
