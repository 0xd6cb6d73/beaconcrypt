-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWordRoutePhase
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow
/-! The actual client obtains its indexed selector from the source Get. Its counter and phase window are derived from complete source callbacks, retaining every private backend coordinate. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord
open BeaconcryptCore.Refinement
open PqxdhKemIndCca
open RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric (Ambient Native)
variable {n : Nat} {I KemSK P E Cache : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
local notation "WordState" => RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.State
  (T := Native (n := n) (source := source) (P := P)) (KemSK := KemSK)
local notation "WordSpec" => RegistrationNativePlatformPublicAdapterArchivalWordServerInterface.Spec
  (n := n) (source := source) (E := E) (KemSK := KemSK)

/-- Before the selected parsed attempt, the exposed getter has not been consumed. -/
def PhaseWindow (selectedAccept : Nat) (state : WordState × Cache) : Prop :=
  state.1.1.1.parsedAccepts ≤ selectedAccept → state.1.2.1.2 = none

variable [primitives : AdapterSealPrimitive.Operations]
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitives.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
local notation "nativeAmbient" => RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService
  setup checks wire route representation created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
variable (selected : Nat) (pairs : List (MlKem768PublicKey × KemSK)) (publicKey : MlKem768PublicKey)
    (challenge : MlKem768Ciphertext) (candidate : MlKemSharedSecret)


local notation "ModelState" => WordState × Cache
variable (root : QueryImpl RegistrationNativePlatformPublicAdapterArchivalWordRootModel.RootSpec (StateT Cache ProbComp))
variable (selectedAccept : Nat)
local notation "modelService" => RegistrationNativePlatformPublicAdapterArchivalWordRootModel.service
  setup nativeAmbient selected pairs publicKey challenge candidate root



local notation "Indexed" => RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.Spec
  (n := n) (source := source) (KemSK := KemSK)
local notation "indexedService" => fun query => simulateQ
  (modelService (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed selectedAccept query))
  (RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord setup checks query)

/-- The client's actual Get returns and installs the exact mask, without changing provider phase, private history or root cache. -/
theorem client_get (before : ModelState) :
    (simulateQ indexedService RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient).run before =
      pure (RegistrationNativeKemServerState.mask before.1.1.1,
        (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)) := by
  exact root_model_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root true before


/-- The actual opening Get supplies the callback ordinal and client metadata from the same source transition. -/
theorem client_low_source
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : ModelState) :
    (simulateQ indexedService
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope query).run clientBefore)).run before =
      (do
        let result ← (simulateQ (modelService (decide (before.1.1.1.parsedAccepts = selectedAccept)))
          ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
            (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run [])).run
            (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2)
        pure ((result.1.1, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow
          currentScope query result.1.1 result.1.2 (RegistrationNativeKemServerState.mask before.1.1.1) clientBefore), result.2)) := by
  change (simulateQ indexedService (do
    let opening ← RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.getClient
    let result ← liftM ((Indexed).query (.inl (.inl (opening.parsedAccepts, query))))
    pure ((result.1, RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow
      currentScope query result.1 result.2 opening clientBefore) :
        RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
        RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK))).run before = _
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  rw [client_get setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept before]
  simp only [pure_bind, simulateQ_spec_query, RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.liveWord,
    RegistrationNativePlatformPublicAdapterLiveFsRootFreeIndexed.exposed, RegistrationNativeKemServerState.mask]
  rfl


/-- A callback indexed by its actual opening selector preserves the selected-attempt phase window. -/
theorem self_low_window (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query × RegistrationNativePlatformPublicAdapterLiveFsRootFree.Obs) × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ (modelService (decide (before.1.1.1.parsedAccepts = selectedAccept)))
      ((simulateQ RegistrationNativePlatformPublicAdapterLiveFsRootFree.observeWord
        (RegistrationNativePlatformPublicAdapterArchivalWordTyped.free setup checks query)).run [])).run before)) :
    PhaseWindow selectedAccept result.2 := by
  have counter := observed_low_counter setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
    (decide (before.1.1.1.parsedAccepts = selectedAccept)) query [] before result called
  intro reached
  have earlier : before.1.1.1.parsedAccepts ≤ selectedAccept := by omega
  by_cases zero : low_increment query = 0
  · exact (observed_low_zero_phase setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root
      (decide (before.1.1.1.parsedAccepts = selectedAccept)) query zero [] before result called).trans (prior earlier)
  · have hidden : decide (before.1.1.1.parsedAccepts = selectedAccept) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    exact (ordinary_model_program_phase setup nativeAmbient selected pairs publicKey challenge candidate root
      _ before result (by simpa only [hidden] using called)).trans (prior earlier)


/-- Actual Get-derived clientLow preserves the window; no supplied selector equality or Get purity law is needed. -/
theorem client_low_window
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : ModelState)
    (result : (RegistrationNativePlatformPublicAdapterLowSpec.Spec.Range query ×
      RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ indexedService
      ((RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope query).run clientBefore)).run before)) :
    PhaseWindow selectedAccept result.2 := by
  rw [client_low_source setup checks wire route representation created credential view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
    currentScope query clientBefore before] at called
  simp only [mem_support_bind_iff, mem_support_pure_iff] at called
  exact let ⟨actual, step, same⟩ := called
    same ▸ self_low_window setup checks wire route representation created credential view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
      query (((RegistrationNativeKemServerState.mask before.1.1.1, before.1.1.2), before.1.2), before.2) actual prior step


/-- Arbitrarily adaptive Low programs preserve the Get-derived source window and complete private client/backend execution. -/
theorem client_low_program_window {Value : Type}
    (currentScope : Option RegistrationNativePlatformPublicAdapterLiveDisclosureRootTestTrace.Scope)
    (work : OracleComp RegistrationNativePlatformPublicAdapterLowSpec.Spec Value)
    (clientBefore : RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK)
    (before : ModelState)
    (result : (Value × RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.ClientState n source KemSK) × ModelState)
    (prior : PhaseWindow selectedAccept before)
    (called : result ∈ support ((simulateQ indexedService
      ((simulateQ (RegistrationNativePlatformPublicAdapterLiveFsClientLoweringLow.clientLow currentScope) work).run clientBefore)).run before)) :
    PhaseWindow selectedAccept result.2 := by
  induction work using OracleComp.inductionOn generalizing clientBefore before result with
  | pure value =>
    simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using called ▸ prior
  | query_bind query next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at called
    exact let ⟨actual, first, rest⟩ := called
      ih actual.1.1 actual.1.2 actual.2 result
        (client_low_window setup checks wire route representation created credential view failure allocation
          reserveRegistration reservePeer reserveFrame erased helper writer selected pairs publicKey challenge candidate root selectedAccept
          currentScope query clientBefore before actual prior first) rest

#guard_full_output_values client_get includes [root_model_get]
#guard_full_output_values client_low_source includes [client_get,
  RegistrationNativePlatformPublicAdapterLiveFsClientLoweringCore.afterLow]
#guard_full_output_values self_low_window includes [observed_low_counter, observed_low_zero_phase,
  ordinary_model_program_phase]
#guard_full_output_values client_low_window includes [client_low_source, self_low_window]
#guard_full_output_values client_low_program_window includes [client_low_window]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.PhaseWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.PhaseWindow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_get' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_get

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_low_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_low_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.self_low_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.self_low_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_low_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_low_window

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_low_program_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelServerWord.client_low_program_window
