-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordInvariant
/-! Five public query classes name the later source-proof obligations. They are contracts for the scheduled local proofs, with the same concrete Word handler, byte comparison and world-free invariant. No endpoint assumes these contracts. -/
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

/-- Accept proves root retention; Build/Finish prove births; record commands prove ordinary kernels; reads and remaining frames have their own proofs. -/
inductive QueryClass where
  | roots | birth | ordinary | reads | frames

/-- This partition uses the actual public command syntax and never inspects secret roots, interpreted bytes or success. -/
def queryClass : VQuery → QueryClass
  | .read _ _ => .reads
  | .low _ (.inl (.inr (.accept _))) => .roots
  | .low _ (.inl (.inr (.build _ _))) => .birth
  | .low _ (.inl (.inr (.finish _ _))) => .birth
  | .low _ (.inl (.inr (.serverSend _ _))) => .ordinary
  | .low _ (.inl (.inr (.serverRaw _))) => .ordinary
  | .low _ (.inl (.inr (.beaconSend _ _))) => .ordinary
  | .low _ (.inl (.inr (.beaconRaw _ _))) => .ordinary
  | .low _ (.inr _) => .ordinary
  | _ => .frames

section Classes
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]
variable (cfg : Runtime n source P KemSK E base) (rootIndex : Nat)
variable {budget : PqxdhDeploymentInterface.Budget}
variable (target : RegistrationNativePlatformPublicAdapterLiveFsEvents.Session budget)

/-- The three source obligations for one public query class; later packages prove these at the actual controller leaves. -/
structure ClassLaws (kind : QueryClass) : Prop where
  presH : ∀ root query state, queryClass query = kind → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root) ((wordH cfg rootIndex target query).run state)),
      InvW cfg.setup.hmac result.2
  presB : ∀ root query state, queryClass query = kind → InvW cfg.setup.hmac state →
    ∀ result ∈ support (simulateQ (cells cfg root)
      ((simulateQ (wordH cfg rootIndex target) (tau (interp cfg root) query)).run state)),
      InvW cfg.setup.hmac result.2
  word : ∀ root query state, queryClass query = kind → InvW cfg.setup.hmac state →
    Prod.map id (projW cfg.setup.source root) <$> simulateQ (cells cfg root)
      ((simulateQ (wordH cfg rootIndex target) (tau (interp cfg root) query)).run state) =
      (wordB cfg rootIndex target root query).run (projW cfg.setup.source root state)

end Classes
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.QueryClass' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.QueryClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.queryClass' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.queryClass

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ClassLaws
