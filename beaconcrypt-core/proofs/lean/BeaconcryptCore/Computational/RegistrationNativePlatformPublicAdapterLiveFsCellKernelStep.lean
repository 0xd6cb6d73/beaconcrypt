-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernel
import BeaconcryptCore.Computational.RawCtxSelectedParentPrivatePatch
import BeaconcryptCore.Computational.PqxdhLaterParentAlias
import BeaconcryptCore.Computational.FullOutputValidationValueGuards
/-! One KDF step of the opaque handle kernel issues a handle-cell query without reading lineage bytes. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.refined ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep
open PqxdhJointKdf PqxdhJointKdfGame PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhOrderedChainHybrids
open RawCtxSelectedParentEntry RawCtxFullPreimageTester
open RegistrationNativePlatformPublicAdapterLiveFsLazyLineage (CellSpec chainAt cellAt lineageImpl)
open RegistrationNativePlatformPublicAdapterLiveFsCellKernel (Handle interpret)

/-- An opaque lineage query returns only its material and the next opaque handle. Known input uses its literal public KDF address. -/
noncomputable def step : Handle → OracleComp CellSpec (Handle × RatchetMaterial)
  | .known chain => do
      let output ← CellSpec.query (.known (RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain)))
      pure (.known (RawCtxFreshChainCut.concreteChain (nextChain output)), RawCtxFreshChainCut.concreteMaterial (material output))
  | .lineage index => do
      let value ← CellSpec.query (.step index)
      pure (.lineage (index + 1), RawCtxFreshChainCut.concreteMaterial value)

/-- A selected step is a literal single material query; no selected lineage bytes or next chain are returned to the client. -/
theorem lineage_step (index : Nat) :
    step (.lineage index) = (do
      let value ← CellSpec.query (.step index)
      pure (.lineage (index + 1), RawCtxFreshChainCut.concreteMaterial value)) := rfl

/-- In the all-production world the lineage coordinate advances by exactly the native source KDF. -/
theorem lineage_source (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (index : Nat) :
    Prod.map (interpret source start []) id <$>
      simulateQ (lineageImpl source start [] 0) (step (.lineage index)) =
      pure (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response source.crypto
        (RawCtxChainSend.nativeRequest (interpret source start [] (.lineage index))))) := by
  simp only [step, bind_pure_comp, Prod.map_def, id_eq, interpret, simulateQ_map, simulateQ_spec_query, lineageImpl, map_pure, cellAt, List.getD_nil, chainAt]
  have same := RawCtxFreshChainCut.decoded_parts (production source (chainAt source start [] index))
  unfold production at same
  have address : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest
      (RawCtxFreshChainCut.concreteChain (chainAt source start [] index))) =
      FixedHkdfDomain.ratchet.address (chainAt source start [] index).toList := by
    exact PqxdhLaterParentAlias.target_address _
  rw [← address, RawCtxKdfRequestTable.fullResponse_source] at same
  rw [address] at same
  exact congrArg pure same.symm

/-- A client-known input uses the same actual source response and returns its decoded native state. -/
theorem known_source (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (chain : RatchetChain) :
    Prod.map (interpret source start []) id <$>
      simulateQ (lineageImpl source start [] 0) (step (.known chain)) =
      pure (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response source.crypto (RawCtxChainSend.nativeRequest chain))) := by
  simp only [step, bind_pure_comp, Prod.map_def, id_eq, interpret, simulateQ_map, simulateQ_spec_query, lineageImpl, map_pure]
  have address : RawCtxKdfRequestTable.address (RawCtxChainSend.nativeRequest chain) =
      RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain) :=
    (RawCtxSelectedParentPrivatePatch.address_eq _ chain).mpr rfl
  have same := RawCtxFreshChainCut.decoded_parts (productionStream source.crypto
    (RawCtxSelectedParentPrivatePatch.targetAddress (RawCtxSelectedQueryTrace.rootVector chain)))
  rw [← address, RawCtxKdfRequestTable.fullResponse_source] at same
  rw [address] at same
  exact congrArg pure same.symm


/-- Both handle cases recover the full decoded source KDF at world zero without a new premise. -/
theorem step_source (source : FixedHkdfSha512NoSaltSource) (start : RootOutput) (handle : Handle) :
    Prod.map (interpret source start []) id <$> simulateQ (lineageImpl source start [] 0) (step handle) =
      pure (RawCtxInterpretedReceive.decodeResponse (RawCtxSourceHkdf.response source.crypto
        (RawCtxChainSend.nativeRequest (interpret source start [] handle)))) := by
  cases handle with
  | known chain => exact known_source source start chain
  | lineage index => exact lineage_source source start index

#guard_full_output_values lineage_source includes [
  RawCtxFreshChainCut.decoded_parts, RawCtxKdfRequestTable.fullResponse_source, PqxdhLaterParentAlias.target_address]
#guard_full_output_values known_source includes [
  RawCtxFreshChainCut.decoded_parts, RawCtxKdfRequestTable.fullResponse_source, RawCtxSelectedParentPrivatePatch.address_eq]
#guard_full_output_values step_source includes [lineage_source, known_source]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.lineage_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.lineage_step

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.lineage_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.lineage_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.known_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.known_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCellKernelStep.step_source
