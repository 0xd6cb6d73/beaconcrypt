-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore
import BeaconcryptCore.Computational.RegistrationServerReferenceSourceLookup
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel
/-! Actual completion lookup carries a root reference and public admission data. Source restoration alone fills the root field. Native key allocation, complete-message size admission and occupancy do not inspect that field; no source success or allocator premise is supplied. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore (token zeroRoots)
open RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel (rust)

structure Lookup where
  control : pqxdh.ServerState
  pin : session.ServerAuthenticationPin
  ready : Server
  application : Slice U8
  keyId : U64

def native (roots : Roots) (lookup : Lookup) : peer.CompletionLookup :=
  ⟨lookup.control, lookup.pin, token roots lookup.ready, lookup.application, lookup.keyId⟩

def begin (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (ready : Server) (application : Slice U8) : RustM (core.result.Result Lookup pqxdh.ServerState) := do
  let next ← pqxdh.server_next_key_id control
  match next with
  | .Err _ => pure (.Err control)
  | .Ok keyId => pure (.Ok ⟨control, pin, ready, application, keyId⟩)

/-- Actual allocator refusal, failure or divergence is retained before every KDF callback. -/
theorem begin_source (roots : Roots) (control : pqxdh.ServerState) (pin : session.ServerAuthenticationPin)
    (ready : Server) (application : Slice U8) :
    peer.begin_completion_lookup control pin (token roots ready) application =
      rust (native roots) (begin control pin ready application) := by
  cases next : pqxdh.server_next_key_id control with
  | fail error | div => simp only [peer.begin_completion_lookup, begin, next, bind_tc_fail, bind_tc_div]; rfl
  | ok result => cases result <;> simp only [peer.begin_completion_lookup, begin, next, bind_tc_ok,
      rust, RegistrationNativePlatformPublicAdapterLiveDisclosurePublicationKernel.successful] <;> rfl

/-- The literal assigned identifier is available before private root interpretation. -/
theorem request_source (roots : Roots) (lookup : Lookup) :
    (native roots lookup).request = .ok lookup.keyId := rfl

def resume (lookup : Lookup) (occupied : Bool) :
    RustM (core.result.Result RegistrationBoundKeySchedule.PublicAd pqxdh.ServerState) :=
  RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
    (native zeroRoots lookup).resume occupied

/-- Occupancy, pin and application admission return the same actual public pre-hash descriptor for every privately restored root, including every refusal and enclosing Rust failure. -/
theorem resume_source (roots : Roots) (lookup : Lookup) (occupied : Bool) :
    RegistrationPublicationKernelErasure.mapOk RegistrationBoundKeySchedule.publicAd <$>
      (native roots lookup).resume occupied = resume lookup occupied := by
  have same : native roots lookup = RegistrationServerReferenceSourceLookup.withRoot
      (native zeroRoots lookup) (RegistrationBoundSource.rootValue (roots lookup.ready.reference)) := by
    simp only [native, RegistrationServerReferenceSourceLookup.withRoot,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.token,
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceRetain.native,
      RegistrationBoundSource.root_value_array]
  rw [same]
  exact RegistrationServerReferenceSourceLookup.resume_public _ _ occupied

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.request_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.request_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume_source
