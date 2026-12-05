-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeInitializerFields
import BeaconcryptCore.Computational.RawCtxSourceHkdf
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore
import BeaconcryptCore.Refinement.PqxdhConcreteSession

/-! The tagged fixture uses its original functional initial KDF at both role partitions. For any common root, the extracted initialization phases construct concrete kernels with opposite directional chains and fresh counters. This local fact precedes the initial record and does not claim successful Finish or an installed session. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAux
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (RootOutput HmacSha512)
local notation "taggedSetup" => RegistrationNativePlatformPublicAdapterLiveDisclosureControlTaggedKemCore.setup

/-- The actual fixed initial KDF gives complementary chains and fresh counters at both roles. -/
theorem initial_pair (sharedTag : RootOutput) (hmac : HmacSha512) (root : Std.Array U8 32#usize) :
    ∃ beacon server,
      PqxdhConcreteSession.initializeBeacon root (RawCtxSourceHkdf.initialResponse (taggedSetup sharedTag hmac).source.crypto) = .ok beacon ∧
      PqxdhConcreteSession.initializeServer root (RawCtxSourceHkdf.initialResponse (taggedSetup sharedTag hmac).source.crypto) = .ok server ∧
      beacon.refined.send_chain = server.refined.receive_chain ∧
      beacon.refined.receive_chain = server.refined.send_chain ∧
      beacon.refined.control.send_sequence = 0#u64 ∧ beacon.refined.control.receive_sequence = 0#u64 ∧
      server.refined.control.send_sequence = 0#u64 ∧ server.refined.control.receive_sequence = 0#u64 := by
  obtain ⟨beaconOrigin, serverOrigin, beacon, server, hb, hs, _bo, _so, beaconRefines, serverRefines⟩ :=
    PqxdhConcreteSession.initial_kernels_refine
      (RepresentationBridge.concreteCrypto (taggedSetup sharedTag hmac).source.crypto (RawCtxSourceHkdf.response (taggedSetup sharedTag hmac).source.crypto))
      root (RawCtxSourceHkdf.initialResponse (taggedSetup sharedTag hmac).source.crypto)
  refine ⟨beacon, server, hb, hs, beaconRefines.sendChain.trans serverRefines.receiveChain.symm,
    beaconRefines.receiveChain.trans serverRefines.sendChain.symm, ?_, ?_, ?_, ?_⟩
  · exact UScalar.eq_of_val_eq beaconRefines.sendSequence
  · exact UScalar.eq_of_val_eq beaconRefines.receiveControl.seq
  · exact UScalar.eq_of_val_eq serverRefines.sendSequence
  · exact UScalar.eq_of_val_eq serverRefines.receiveControl.seq
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAux

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAux.initial_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterRecordReachabilityFinishAux.initial_pair
