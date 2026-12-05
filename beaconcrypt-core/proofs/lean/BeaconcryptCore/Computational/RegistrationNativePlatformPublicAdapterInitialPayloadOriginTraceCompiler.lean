-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace
/-! Pairing the original native ledger with the initial-payload monitor is an exact monadic compiler. The complete adaptive original native client is preserved, including private application observations and every original ledger entry. These laws connect the structural prefix invariant to the actual original native probability experiment. -/
open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler
open RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient (Monitor Native)
open RegistrationNativePlatformPublicAdapterInitialPayloadOriginTrace (pair native handler)
variable {Reader Response A B : Type}
variable (crypto : Pqxdh.Crypto) (codec : PqxdhServerAuthExperiment.Codec Reader Response)
variable (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)

theorem pure_source (value : A) :
    pair crypto codec serverKid bounds (pure value) = pure value := by
  funext before
  simp only [pair, StateT.run_pure, simulateQ_pure, map_pure]
  rfl

theorem bind_source (first : StateT Monitor (OracleComp Native) A)
    (next : A → StateT Monitor (OracleComp Native) B) :
    pair crypto codec serverKid bounds (first >>= next) =
      (pair crypto codec serverKid bounds first >>= fun value => pair crypto codec serverKid bounds (next value)) := by
  funext before
  change (pair crypto codec serverKid bounds (first >>= next)).run before =
    (pair crypto codec serverKid bounds first >>= fun value => pair crypto codec serverKid bounds (next value)).run before
  rw [StateT.run_bind]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (native crypto codec serverKid bounds) ((first >>= next).run before.1)).run before.2 = _
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, map_bind]
  change _ = ((fun result => (result.1.1, (result.1.2, result.2))) <$>
      (simulateQ (native crypto codec serverKid bounds) (first.run before.1)).run before.2) >>=
    fun current => (pair crypto codec serverKid bounds (next current.1)).run current.2
  rw [bind_map_left]
  apply bind_congr
  rintro ⟨⟨value, monitor⟩, ledger⟩
  rfl

/-- The whole paired adaptive program is exactly the same original monitor/client executed with the original native ledger. -/
theorem program_source (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A) :
    pair crypto codec serverKid bounds
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.handler bit) work) =
      simulateQ (handler crypto codec serverKid bounds bit) work := by
  induction work using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using pure_source crypto codec serverKid bounds value
  | query_bind query next ih =>
    simp only [simulateQ_query_bind]
    rw [bind_source]
    apply bind_congr
    intro reply
    exact ih reply

/-- Pairing retains the complete literal original native ledger alongside the same executable initial client. -/
theorem wrapped_source (bit : Bool)
    (work : OracleComp RegistrationNativePlatformPublicAdapterInitialPayloadInterface.Spec A)
    (monitor : Monitor) (ledger : RegistrationNativeLedger.State) :
    (simulateQ (handler crypto codec serverKid bounds bit) work).run (monitor, ledger) =
      (fun result => (result.1.1, (result.1.2, result.2))) <$>
        (simulateQ (RegistrationNativeLedger.handler crypto codec serverKid bounds)
          (RegistrationNativeInterface.asModeO .P
            (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile bit work monitor))).run ledger := by
  rw [← program_source]
  change (fun result => (result.1.1, (result.1.2, result.2))) <$>
    (simulateQ (native crypto codec serverKid bounds)
      ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.handler bit) work).run monitor)).run ledger = _
  simp only [native, QueryImpl.simulateQ_compose,
    RegistrationNativeInterface.asModeO, RegistrationNativePlatformPublicAdapterInitialPayloadNativeClient.compile]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.pure_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.pure_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.bind_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.bind_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.program_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.program_source
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.wrapped_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler.wrapped_source
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadOriginTraceCompiler
