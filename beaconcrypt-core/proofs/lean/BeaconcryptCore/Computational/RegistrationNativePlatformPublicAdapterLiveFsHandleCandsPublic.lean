-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCandsLow
/-! Every original public command preserves the final disclosure observations. The proof follows its actual ledger interpreter and arbitrary low callbacks, retaining the reached client and Word states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
open RegistrationNativePlatformPublicAdapterLiveFsHandleClient
open RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer (stack stack_apply)
variable {source : RegistrationNativeMldsa.Source} {KemSK Root ObsT WordState : Type}

theorem public_observations
    (word : QueryImpl (VSpec Root ObsT source KemSK) (StateT WordState ProbComp))
    (lastOf : ObsT → Option Root) (crypto : Pqxdh.Crypto) (serverKid : U64)
    (bounds : PqxdhDeploymentInterface.FreshBounds)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Domain)
    (before : StateG Root source KemSK × WordState)
    (result : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec .P).Range query ×
      (StateG Root source KemSK × WordState))
    (supported : result ∈ support ((stack (ledgerLowG lastOf crypto serverKid bounds) word query).run before)) :
    result.2.1.history.observations = before.1.history.observations := by
  rcases before with ⟨client, privateState⟩
  rw [stack_apply] at supported
  change result ∈ support ((fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ word
      ((simulateQ (lowG lastOf (scopeG query client))
        (((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
          (RegistrationNativeWire.ledgerCodec
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire RegistrationNativeConcreteCodec.wire))
          serverKid bounds .P) query).run client.ledger)).run client >>= fun reached =>
        pure (reached.1.1, { reached.2 with ledger := reached.1.2 }))).run privateState) at supported
  simp only [bind_pure_comp, simulateQ_map, StateT.run_map,
    RegistrationNativePlatformPublicAdapterLiveFsOpacityLayer.stack_run,
    Functor.map_map, support_map] at supported
  rcases supported with ⟨actual, ran, rfl⟩
  exact low_program_observations word lastOf (scopeG query client) _ (client, privateState) actual ran
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.public_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleCands.public_observations
