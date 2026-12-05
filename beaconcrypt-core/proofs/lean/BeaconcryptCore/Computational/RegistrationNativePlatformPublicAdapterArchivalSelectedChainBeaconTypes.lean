-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRecordLiftBeacon
/-! Kernel-parametric Beacon storage retains the complete current established shell, including its stored per-session AD, and changes only the kernel representation. Operational handler and source-correspondence proofs remain in ArchivalSelectedChainBeacon. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
inductive Phase (Kernel : Type) where
  | inactive (phase : PqxdhRecordLiftInterface.InactivePhase)
  | established (shell : PqxdhRecordLiftInterface.BeaconShell) (kernel : Kernel)

def nativePhase {Kernel : Type} (interpret : Kernel → ConcreteRatchetKernel) : Phase Kernel → PqxdhRecordLiftBeacon.Phase
  | .inactive phase => .inactive phase
  | .established shell kernel => .established shell (interpret kernel)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon
