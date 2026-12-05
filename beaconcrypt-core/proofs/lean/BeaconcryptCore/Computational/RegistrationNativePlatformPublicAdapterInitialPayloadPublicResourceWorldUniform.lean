-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins
import BeaconcryptCore.Computational.PqxdhRecordLiftCtxBills
/-! A weighted source-tree uniform bill closes the actual saved canonical World: one per public coin and sixty-four per administrative capability. Actual installations alone may draw persistent seed bytes; charging all administration is conservative. Ordinary native records draw no internal source coins under the canonical reservation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform
open PqxdhRecordLiftInterface (WorldSpec EnvEffects effectKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins (Coin Install Installation)
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
open PqxdhServerAuthExperiment (Setup Codec)
variable {n : Nat} {P E ι KemSK Reader Response A : Type} {base : OracleSpec ι}

def effectBill (query : (EnvEffects n).Domain) : Nat :=
  match effectKind query with
  | .coin => 1
  | .hash => 0
  | .administrative => 64

def bill : (WorldSpec n).Domain → Nat
  | .inr (.inl effect) => effectBill effect
  | _ => 0

/-- The genuine saved-World callback has a conservative source coin/seed bill on every refusal and success branch. -/
theorem query (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (request : (WorldSpec n).Domain)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) (platform : P) :
    (((RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route request).run before).run platform).IsQueryBoundP
        UniformRoute (bill request) := by
  apply (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldCoins.guarded (E := E) setup codec route request before platform).mono
  rcases request with created | (effect | record)
  · simp [Coin, Install, bill]
  · cases effect with
    | inl coin => simp [Coin, Install, bill, effectBill, effectKind]
    | inr capability => cases capability <;> simp [Coin, Install, Installation, bill, effectBill, effectKind]
  · simp [Coin, Install, bill]

/-- Weighted whole-program accounting follows the actual query tree and retains the complete World/platform result. -/
theorem program (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (cap : Nat) (bounded : Weighted bill work cap)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n × P) :
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.guarded setup codec
      (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.reserve (E := E)) route).flattenStateT work).run before).IsQueryBoundP UniformRoute cap := by
  apply PqxdhRecordLiftCtxBills.run_bound _ UniformRoute bill _ work cap bounded before
  intro request current
  simpa only [QueryImpl.flattenStateT, StateT.run, StateT.mk, isQueryBoundP_map_iff] using
    query (E := E) setup codec route request current.1 current.2

/-- The literal executable canonical World client inherits its weighted source uniform allowance without an effect-counter premise. -/
theorem client (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (work : OracleComp (WorldSpec n) A) (cap : Nat) (bounded : Weighted bill work cap)
    (before : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    (RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client setup codec route work before).IsQueryBoundP UniformRoute cap := by
  simpa only [RegistrationNativePlatformPublicAdapterInitialPayloadStaticWorld.client,
    RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.client, isQueryBoundP_map_iff] using
    program (P := Unit) (E := Unit) setup codec route work cap bounded (before, ())

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceWorldUniform.client
