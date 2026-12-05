-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootKemSecurity
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalPostBounds
/-! Honest root derivations have explicit local primitive/operand bills. Real instrumentation consumes zero primitive uniform calls; one R1 cache read consumes at most64. The two HMAC operand submissions total367 bytes, and the private analysis receipt retains334 bytes of input/label/PRK/root material. These are symbolic primitive and submitted/stored-byte bills, not CPU/runtime claims. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterArchivalRootService (State Read Fixed interpreter publicHmac)

/-- The actual real root callback makes no primitive uniform query, even when the incoming cache or private history is nonempty. -/
theorem real_uniform (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (request : agreement.RootKdfRequest) (before : State) :
    ((interpreter source hmac (PqxdhJointDhExtractFamily.actualExtract hmac) request).run before).IsTotalQueryBound 0 := by
  by_cases fixed : Fixed request
  · rw [RegistrationNativePlatformPublicAdapterArchivalRootService.real_fixed source hmac request fixed before]
    trivial
  · simp only [interpreter, StateT.run, fixed, ite_false]
    trivial

/-- An admitted honest R1 root reads the one shared Extract table once; cache hits and missing entries fit the same64-primitive-call allowance. -/
theorem rom_uniform (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (request : agreement.RootKdfRequest) (before : State) :
    ((interpreter source hmac HmacOracle.randomOracle request).run before).IsTotalQueryBound 64 := by
  by_cases fixed : Fixed request
  · simp only [interpreter, StateT.run, fixed, ite_true]
    exact isTotalQueryBound_bind (n₂ := 0)
      (RegistrationNativePlatformPublicAdapterArchivalPostBounds.service_rom_uniform hmac zeroSalt (absBytes request.input) before.1.family)
      (fun _ => by trivial)
  · simp only [interpreter, StateT.run, fixed, ite_false]
    trivial

/-- Root and post share the same persistent private Book without changing the public-HMAC R1 primitive allowance. -/
theorem public_uniform (hmac : HmacSha512) (key : HmacBlock) (message : Pqxdh.Bytes) (before : State) :
    ((publicHmac hmac HmacOracle.randomOracle key message).run before).IsTotalQueryBound 64 := by
  simpa only [publicHmac, StateT.run, IsTotalQueryBound, isQueryBound_map_iff] using
    RegistrationNativePlatformPublicAdapterArchivalPostBounds.instrument_rom_uniform hmac key message before.1

def hmacInputCost (request : agreement.RootKdfRequest) : Nat :=
  (64 + (absBytes request.input).length) + (64 + rootExpandInput.length)

/-- Actual typed root operands charge both64-byte HMAC keys, the complete192-byte input and the47-byte root Expand message. -/
theorem hmac_input_bill (request : agreement.RootKdfRequest) : hmacInputCost request = 367 := by
  simp [hmacInputCost, absBytes, rootExpandInput, Pqxdh.INFO_PQ]

def receiptBytes (read : Read) : Nat :=
  (absBytes read.request.input).length + (absBytes read.request.info).length + read.prk.toList.length + read.root.toList.length

/-- The private analysis receipt stores literal input/label/PRK/root bytes; it is excluded from the advertised classical reveal. -/
theorem receipt_bill (read : Read) : receiptBytes read = 334 := by
  simp [receiptBytes, absBytes]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.real_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.real_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.rom_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.rom_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.public_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.public_uniform

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.hmac_input_bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.hmac_input_bill

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.receipt_bill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootResources.receipt_bill
