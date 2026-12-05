-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordOrdinary
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWordReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsIndexedWord
/-! Runtime parameters name the actual original source services and prepared KEM inputs. The record contains no source-equality, secrecy or populated-state invariant field. The raw low compiler keeps its fixed concrete wire independently of the native ambient's configured wire. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord
open PqxdhKemIndCca

structure Runtime (n : Nat) (source : RegistrationNativeMldsa.Source) (P KemSK E : Type)
    {I : Type} (base : OracleSpec I) [primitives : AdapterSealPrimitive.Operations] where
  setup : PqxdhServerAuthExperiment.Setup base KemSK
  checks : PqxdhServerAuthExperiment.Checks
  wire : RegistrationNativeWire.Wire
  route : RawCtxServerRouting.SenderDecoder
  representation : RegistrationServerRoleBackend.ConvertedIdentity setup
  created : PqxdhLiveServerConstruction.Created (Array U8 151#usize)
  credential : RegistrationNativeMldsa.Credential source
  view : RegistrationNativePlatformSourceSeal.KeyView
  failure : primitives.Error
  allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp)
  reserveRegistration : StateT P ProbComp Bool
  reservePeer : StateT P ProbComp Bool
  reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)
  erased : commitment.CommitmentTranscript
  helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp)
  writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp)
  selected : Nat
  pairs : List (MlKem768PublicKey × KemSK)
  publicKey : MlKem768PublicKey
  challenge : MlKem768Ciphertext
  selectedAccept : Nat

section Runtime
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {P KemSK E I : Type} {base : OracleSpec I}
variable [primitives : AdapterSealPrimitive.Operations]

/-- The fixed byte comparison uses the original complete native ambient and all configured stateful source callbacks. -/
noncomputable def ambientB (cfg : Runtime n source P KemSK E base) :
    QueryImpl (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Ambient
      (n := n) (source := source) (E := E))
      (StateT (RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.Native
        (n := n) (source := source) (P := P)) ProbComp) :=
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService cfg.setup cfg.checks cfg.wire
    cfg.route cfg.representation cfg.created cfg.credential cfg.view cfg.failure cfg.allocation
    cfg.reserveRegistration cfg.reservePeer cfg.reserveFrame cfg.erased cfg.helper cfg.writer

end Runtime
#guard_full_output_values ambientB includes [
  RegistrationNativePlatformPublicAdapterArchivalKemInterface.ambientService]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.Runtime

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ambientB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsHandleWord.ambientB
