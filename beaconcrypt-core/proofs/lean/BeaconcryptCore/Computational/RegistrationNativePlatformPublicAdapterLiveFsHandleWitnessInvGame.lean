-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer
/-! The existing opacity layer preserves its invariant through the actual adaptive program. Event agreement is therefore needed only on reached invariant states. Support-sensitive exact bind congruence retains the same sampled games and full result carriers. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (Layer)

/-- The original exact sampled-game equality needs event agreement only on the layer's preserved invariant. -/
theorem layer_game_inv {ι κ : Type} {spec : OracleSpec ι} {cellSpec : OracleSpec κ}
    {W σh σb : Type} {cells : W → QueryImpl cellSpec ProbComp}
    {implB : W → QueryImpl spec (StateT σb ProbComp)}
    (layer : Layer spec cellSpec W σh σb cells implB) (sample : ProbComp W) {Value : Type}
    (work : OracleComp spec Value) (before : σh) (initial : layer.inv before)
    (eventB : Value × σb → Bool) (eventH : W → Value × σh → Bool)
    (agree : ∀ world point, layer.inv point.2 → eventB (Prod.map id (layer.proj world) point) = eventH world point) :
    (sample >>= fun world => eventB <$> (simulateQ (implB world) work).run (layer.proj world before)) =
      (sample >>= fun world => eventH world <$> simulateQ (cells world) ((simulateQ layer.implH work).run before)) := by
  congr 1
  funext world
  rw [← layer.run world work before initial, Functor.map_map]
  simp only [map_eq_bind_pure_comp]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro point supported
  apply congrArg pure
  apply agree world point
  have kept := OracleComp.simulateQ_run_preserves_inv_of_query
    ((cells world).mapStateTBase layer.implH) layer.inv (layer.preserves world) work before initial
  rw [QueryImpl.simulateQ_mapStateTBase_run] at supported
  exact kept point supported

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.layer_game_inv' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness.layer_game_inv
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWitness
