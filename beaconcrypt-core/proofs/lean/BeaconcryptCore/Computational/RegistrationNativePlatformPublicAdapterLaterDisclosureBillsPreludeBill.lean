-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsHashLedger
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsStartup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds
/-! The actual archival startup and full KEM preparation have separately derived World CTX bills. Primitive sampling is forwarded through the actual World coin compiler; no startup success, selected-key support shortcut or caller execution bill is assumed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (WorldSpec EffectKind coinLift)
open PqxdhRecordLiftCtxProtocolBounds (BudgetKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_indicator weighted_add weighted_simulate)
open PqxdhRecordLiftCtxBills (worldBill effectBill)
open PqxdhRecordLiftBudget (RecordKind WorldRecord WorldEffect)
variable {n : Nat} {X : Type}
private theorem combine_world (work : OracleComp (WorldSpec n) X) (kind : BudgetKind)
    (effects : EffectKind → Nat) (records : RecordKind → Nat)
    (effectCounts : ∀ selected, work.IsQueryBoundP (WorldEffect selected) (effects selected))
    (recordCounts : ∀ selected, work.IsQueryBoundP (WorldRecord selected) (records selected)) :
    Weighted (worldBill kind) work
      (effectBill kind .coin * effects .coin + effectBill kind .hash * effects .hash +
        effectBill kind .administrative * effects .administrative +
        PqxdhRecordLiftCtxProgramBounds.operationBill kind .send * records .send +
        PqxdhRecordLiftCtxProgramBounds.operationBill kind .raw * records .raw) := by
  have effect := fun selected : EffectKind => weighted_indicator (WorldEffect selected)
    (effectBill kind selected) work _ (effectCounts selected)
  have record := fun selected : RecordKind => weighted_indicator (WorldRecord selected)
    (PqxdhRecordLiftCtxProgramBounds.operationBill kind selected) work _ (recordCounts selected)
  have joint := weighted_add _ _ work _ _ (weighted_add _ _ work _ _ (weighted_add _ _ work _ _
    (weighted_add _ _ work _ _ (effect .coin) (effect .hash)) (effect .administrative)) (record .send)) (record .raw)
  rw [PqxdhRecordLiftCtxBills.worldBill_split]
  exact joint
/-- Forwarding an individually bounded source probability sampler to actual World coins retains its exact CTX coin coefficient and all source reply branches. -/
theorem coins_world_billed (work : ProbComp X) (count : Nat) (bounded : work.IsTotalQueryBound count)
    (kind : BudgetKind) :
    Weighted (worldBill (n := n) kind) (simulateQ coinLift work) (effectBill kind .coin * count) := by
  have counted := weighted_indicator (fun _ : Nat => True) (effectBill kind .coin) work count
    ((isQueryBoundP_true_iff work count).mpr bounded)
  apply weighted_simulate (fun _ => effectBill kind .coin) (worldBill kind) coinLift work _
    (by simpa only [ite_true] using counted)
  intro query
  simp [coinLift, Weighted, worldBill, PqxdhRecordLiftInterface.effectKind, isQueryBound_query_iff]
variable {I KemSK : Type} {base : OracleSpec I}
/-- The complete actual archival KEM preparation bills every one of the C+1 key generations and its genuine encapsulation under the original individual sampler bounds. -/
theorem prepare_world_billed (setup : PqxdhServerAuthExperiment.Setup base KemSK) (count : Nat)
    (selected : Fin (count + 1)) (qKeygen qEncap : Nat)
    (keygen : (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen).IsTotalQueryBound qKeygen)
    (encap : ∀ publicKey, (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (setup.kem.encaps publicKey)).IsTotalQueryBound qEncap) (kind : BudgetKind) :
    Weighted (worldBill (n := n) kind)
      (simulateQ coinLift (RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.prepare setup count selected))
      (effectBill kind .coin * (qKeygen + qKeygen * count + qEncap)) :=
  coins_world_billed _ _
    (RegistrationNativePlatformPublicAdapterArchivalIndexedExtractBounds.prepare_uniform setup count selected qKeygen qEncap keygen encap) kind
/-- The initialized actual startup bill retains its source coin cost and the original conservative one-hash envelope unit. -/
def startupBill (qGenerate : Nat) : BudgetKind → Nat
  | .uniform => 32 + qGenerate
  | .hash => 1
  | .seal | .raw => 0
/-- Actual initialized World startup has its CTX bill from the original Server generation sampler, including construction and generation failure; the stored-pin startup hash allowance is conservative. -/
theorem startup_world_billed (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (identityIndex : Nat) (serverKeyId : Aeneas.Std.U64) (qGenerate : Nat)
    (generation : source.generate.IsTotalQueryBound qGenerate) (kind : BudgetKind) :
    Weighted (worldBill (n := n) kind)
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW setup source (pure true) identityIndex serverKeyId)
      (startupBill qGenerate kind) := by
  have bounded := combine_world
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.startW (n := n) setup source (pure true) identityIndex serverKeyId)
    kind (fun selected => if selected = .coin then 32 + qGenerate else 0) (fun _ => 0)
    (startup_effect_initialized setup source identityIndex serverKeyId qGenerate generation)
    (startup_records setup source (pure true) identityIndex serverKeyId)
  apply PqxdhRecordLiftCtxProgramBounds.weighted_mono _ _ _ _ bounded
  cases kind <;> simp [startupBill, effectBill]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.coins_world_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.coins_world_billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_world_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.prepare_world_billed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startupBill' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startupBill
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_world_billed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.startup_world_billed
