-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform
/-! The actual selected initial stage embeds source coins, response signing and source packet writing into the same weighted uniform ledger. Hidden installation retains its conservative persistent-seed allowance. Every native failure remains an original source result. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform
open BeaconcryptCore.Refinement
open PqxdhRecordLiftInterface (Slot)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add weighted_indicator)
open RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform (bill)
open RegistrationNativePlatformBoundCompiler (PublicState)
open CtxRomAuth AdaptiveCtxDynamicKnownKeys
open AdaptiveCtxDynamicKnownBounds (UniformRoute)
variable {n : Nat} {P E A : Type}

/-- The actual selected-component embedding preserves the literal public uniform bill. -/
theorem ctx_program (work : OracleComp Spec A) (cap : Nat) (bounded : work.IsQueryBoundP UniformRoute cap) :
    Weighted bill (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.ctx (n := n)) work) cap := by
  have original := weighted_indicator UniformRoute 1 work cap bounded
  apply PqxdhRecordLiftCtxProgramBounds.weighted_simulate (fun query => if UniformRoute query then 1 else 0) bill _ work cap
    (by simpa only [Nat.one_mul] using original)
  intro query
  exact RegistrationNativeWeightedContext.query_bound (source := RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.Spec n) bill (.inr query)

/-- The actual hidden installer has its conservative64-byte persistent-seed allowance on every source branch. -/
theorem install (control : pqxdh.ServerState) (slot : Slot n)
    (published : RustM (RegistrationWorldServerPublication.Result (alloc.vec.Vec U8))) :
    Weighted bill (simulateQ RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.world
      (RegistrationHiddenInstall.after control slot published)) 64 := by
  apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.environment
  have combined := weighted_add _ _ (RegistrationHiddenInstall.after control slot published) _ _
    (RegistrationNativeBuildCosts.hidden_after_bound control slot published .coin)
    (RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.scale 64 _ _ _
      (RegistrationNativeBuildCosts.hidden_after_bound control slot published .administrative))
  convert combined using 1
  · funext query
    simpa only [RegistrationNativeBuildCosts.envCost] using
      RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceUniformBills.effect_expansion query
  · rfl

/-- Complete actual response publication retains individual signing and source packet-reservation bounds. -/
theorem publish (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (qSign packetCap : Nat) (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound packetCap)
    (completed : RustM RegistrationServerRecordExecutor.Result) (before : PublicState P) :
    Weighted (bill (n := n))
      ((RegistrationNativePlatformServerPublication.continueResult completed fun response =>
        RegistrationNativePlatformPublicAdapterInitialPayloadStageCompiler.lower
          (simulateQ (RegistrationNativePlatformPublicationCompiler.target source (fun _ => none) sign
            (RegistrationNativePlatformConcreteSource.writer reservePackets))
            (RegistrationNativePlatformPublicationCompiler.program response))).run before)
      (3 * qSign + 3 * packetCap) := by
  cases completed with
  | fail error | div => trivial
  | ok value => cases value with
    | Err previous => trivial
    | Ok response =>
      apply RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.lower
      have coins := RegistrationNativePlatformNativeBuildBills.publication_bound (n := n) source sign qSign signing
        (RegistrationNativePlatformConcreteSource.writer reservePackets) .coin response before
      have admin := RegistrationNativePlatformNativeBuildBills.publication_bound (n := n) source sign qSign signing
        (RegistrationNativePlatformConcreteSource.writer reservePackets) .administrative response before
      have external := RegistrationNativePlatformPublicExternalBuild.publication_bound (n := n) source reservePackets packetCap packetsBound sign response before
      simpa [RegistrationNativePublicationCosts.hashCost, RegistrationNativePrimitiveCosts.coinCost, Nat.mul_comm] using
        RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceStageUniform.source_budget _ _ _ _ coins admin external

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.ctx_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.ctx_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.install' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.install

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.publish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadPublicResourceSelectedUniform.publish
