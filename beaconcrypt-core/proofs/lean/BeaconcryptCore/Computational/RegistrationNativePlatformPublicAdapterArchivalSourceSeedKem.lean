-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootTyped

/-! The actual ordinary indexed KEM source retains the same untouched seed table and role-use map. The proof consumes the exact physical callback compiler and preserves all private pool and platform outcomes; it does not declare the rest of Native state public. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
variable {n : Nat} {I KemSK P E A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "Native" => RegistrationNativeExperiment.State n KemSK source
abbrev Backend := ((RegistrationNativeKemServerState.State n source × P) × PqxdhLiveKemBirth.Pool KemSK)
def fields (before : Backend (n := n) (source := source) (P := P) (KemSK := KemSK)) :=
  RegistrationNativePlatformPublicAdapterArchivalSourceSeedOrdinary.clientFields before.1.1

variable [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

local notation "impl" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation (n := n) setup checks wire route representation created credential view failure allocation
  reserveRegistration reservePeer reserveFrame erased helper writer

/-- The complete ordinary source compiler retains the same seed table and role-use map at its exact projected physical starting state. -/
theorem program (work : OracleComp RegistrationNativeRawAdapter.TypedSpec A) (before : Native) (previous : P)
    (result : A × Backend (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ impl
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks wire) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (before, previous)))) :
    fields result.2 = RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.nativeFields before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalKemTyped.program_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer work before previous] at supported
  simp only [support_map] at supported
  obtain ⟨inner,reached,same⟩ := supported
  cases same
  simp only [RegistrationNativePlatformPackedState.pack, StateT.run, support_map] at reached
  obtain ⟨physical,stepped,samePhysical⟩ := reached
  cases samePhysical
  exact RegistrationNativePlatformPublicAdapterArchivalSourceSeedTyped.program setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer work before previous physical.1 physical.2 stepped

/-- Exact concrete low parsing preserves the fields through the same ordinary source compiler. -/
theorem low_program (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec A) (before : Native) (previous : P)
    (result : A × Backend (n := n) (source := source) (P := P) (KemSK := KemSK))
    (supported : result ∈ support ((simulateQ
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.implementation (n := n) setup checks RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer)
      (simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.free (setup := setup) (checks := checks)) work)).run
        (RegistrationNativePlatformPublicAdapterArchivalKemNative.project (before, previous)))) :
    fields result.2 = RegistrationNativePlatformPublicAdapterArchivalSourceSeedBeaconFrame.nativeFields before := by
  have parsed : simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemSource.free (n := n) (source := source) (E := E) (setup := setup) (checks := checks)) work =
      simulateQ (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
        (simulateQ (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
          (simulateQ RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter work)) := by
    change simulateQ (QueryImpl.compose (RegistrationNativePlatformPublicAdapterArchivalKemTyped.handler setup checks RegistrationNativeConcreteCodec.wire)
      (QueryImpl.compose (RegistrationNativeRawAdapter.adapter RegistrationNativeConcreteCodec.wire)
        RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter)) work = _
    simp only [QueryImpl.simulateQ_compose]
  rw [parsed] at supported
  exact program setup checks RegistrationNativeConcreteCodec.wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer _ before previous result supported

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.low_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSourceSeedKem.low_program
