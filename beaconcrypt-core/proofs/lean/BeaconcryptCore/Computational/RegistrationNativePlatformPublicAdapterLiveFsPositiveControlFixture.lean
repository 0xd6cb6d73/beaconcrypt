-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControlProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedCold
/-! The interim positive-control experiment is the literal initialized probed Handle game of the accepted deliberately insecure fixture configuration. It keeps physical startup, its actual Ready, one Prepared, root sampling, the keyed event and the exact public depth selector. No positivity or source-history eligibility is assumed by these data definitions. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl
open PqxdhSecretInputKdf (RootOutput HmacSha512)
open RegistrationNativePlatformPublicAdapterLiveFsEvents (Direction Session)
open RegistrationNativePlatformPublicAdapterInitialPayloadControlTypes
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore (cryptography originalCrypto)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlOperations (localOperations)
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling (originalLocal)
attribute [local instance] material platform allocator ed
  RegistrationNativePlatformPublicAdapterInitialPayloadControlOperations.sealing
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.containers
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlContainers.originalContainers
  RegistrationNativePlatformPublicAdapterInitialPayloadControlContainers.lookup
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlSampling.originalGenerators
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlStartup.serverStandard

/-- A deterministic insecure byte counter keeps the local control's source-lineage descendants explicit; no secrecy or injectivity law is assumed. -/
def controlHmac : HmacSha512 := ⟨fun key message =>
  let byte := if key = List.Vector.replicate 64 0 then message.headD 0 else key.toList.headD 0
  ⟨List.replicate 32 (byte + 100) ++ List.replicate 32 (byte + 1), by simp⟩⟩

/-- The toy KEM's fixed shared word is data, not the hidden root of the cell-world sampler. -/
def controlTag : RootOutput := List.Vector.replicate 32 0

/-- The control has one registration, capacity for its honest owner and enough ordinary sends for depth two. -/
def controlBudget : PqxdhDeploymentInterface.Budget :=
  ⟨0, 1, 1, 1, 1, 1, 0, 0, 2, 0, 2, 0, 1, 0⟩

/-- The private target is the first parsed acceptance and first honest KEM creation. -/
def controlTarget : Session controlBudget := (⟨0, by decide⟩, ⟨0, by decide⟩)

/-- The private selected root ordinal is zero, distinct from its byte value and from the KEM target's type. -/
def controlIndex : Fin (controlBudget.accept + controlBudget.finish) := ⟨0, by decide⟩

/-- The actual same-startup depth-two experiment keeps the original final probe and every public and byte gate. -/
noncomputable def compiled (direction : Direction) (winning : Bool) : ProbComp Bool :=
  letI : PublicWrapperPlatform.CryptoOperations := cryptography controlTag controlHmac
  letI : PublicWrapperPlatform.LocalOperations := localOperations controlHmac
  letI : AdapterPublicWrapperRequestMonad.CryptoOperations (AdapterPublicWrapperRustT.RustT ProbComp) :=
    originalCrypto controlTag controlHmac
  letI : AdapterPublicWrapperRequestMonad.LocalOperations (AdapterPublicWrapperRustT.RustT (StateT Unit ProbComp)) :=
    originalLocal controlHmac
  RegistrationNativePlatformPublicAdapterLiveFsLineageWorld.atDepth (n := 1)
    (RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedConfiguration.configuration controlTag controlHmac)
    0 0#u64 () ⟨0, 0⟩ (controlAdversary direction) controlBudget (fun _ => true) (fun _ => false) ()
    controlTarget controlIndex direction 2 2 winning

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlHmac' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlHmac

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlTag' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlTag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlBudget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlBudget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlTarget

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.controlIndex

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsPositiveControl.compiled
