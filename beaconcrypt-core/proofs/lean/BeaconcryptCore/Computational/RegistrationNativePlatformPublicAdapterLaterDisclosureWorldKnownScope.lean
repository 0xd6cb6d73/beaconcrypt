-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnownCoins
/-! The actual archival startup emits only private Server installation and coin requests. The restricted projection rule therefore applies to that complete source syntax, preserving the actual successful reached World through eraseCoin. Original Native.start failures will be compared only through the final false continuation. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown
open PqxdhRecordLiftInterface (WorldSpec coinLift)
open RegistrationWorldCoinCompiler (eraseCoin)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (startW)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow (worldImpl)
variable {n : Nat} {I KemSK A Reader Response : Type} {base : OracleSpec I}

/-- An arbitrary actual sampler lifted by startup reaches only World coin requests. -/
theorem startup_coin_queries (work : ProbComp A) :
    (simulateQ (coinLift (n := n)) work).AllQueriesSatisfy StartupQuery := by
  induction work using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, coinLift, allQueriesSatisfy_query_bind_iff]
      exact ⟨trivial, ih⟩

/-- Every branch of the complete actual startup has the proved coin/private-installation scope. -/
theorem startup_queries (setup : PqxdhServerAuthExperiment.Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat) (serverKeyId : U64) :
    (startW (n := n) setup source ensureInit identityIndex serverKeyId).AllQueriesSatisfy StartupQuery := by
  unfold startW
  apply allQueriesSatisfy_bind (startup_coin_queries _)
  rintro ⟨_ | created, _⟩
  · trivial
  · apply allQueriesSatisfy_bind (startup_coin_queries _)
    rintro (_ | credential)
    · trivial
    · apply allQueriesSatisfy_bind
      · simp [StartupQuery]
      · intro _
        apply allQueriesSatisfy_bind (startup_coin_queries _)
        intro initialized
        split <;> trivial

/-- The original empty World already has zero coin-effect accounting. -/
theorem eraseCoin_initial : eraseCoin (PqxdhRecordLiftWorld.initial : PqxdhRecordLiftWorld.State n) =
    PqxdhRecordLiftWorld.initial := by
  simp only [eraseCoin, PqxdhRecordLiftWorld.initial, PqxdhRecordLiftWorld.Counts.empty]
  congr 1
  congr 1
  congr 1
  funext kind
  cases kind <;> rfl

/-- Applying the source-derived query scope gives exact reached-World coin normalization for the actual startup AST. -/
theorem startup_erased (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool)
    (identityIndex : Nat) (serverKeyId : U64) :
    Prod.map id eraseCoin <$> (simulateQ (worldImpl setup codec route)
      (startW (n := n) setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial =
      (simulateQ (nativeStartup setup codec route)
        (startW setup source ensureInit identityIndex serverKeyId)).run PqxdhRecordLiftWorld.initial := by
  rw [startup_program _ _ _ _ (startup_queries setup source ensureInit identityIndex serverKeyId), eraseCoin_initial]
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_coin_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_coin_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_queries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseCoin_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.eraseCoin_initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.startup_erased
