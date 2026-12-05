-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes
/-! Opaque-chain reads follow the literal public-frontend route into the same live source World. Mathematical source restoration alone receives prior private roots, source scalar and backend snapshots. The executable record getter sees only the route and opaque live World; stopping and other-field knowledge are not silently converted to a native failure reply. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldStorage
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldRecords (World)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes (route)
open RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads (reply interpret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind request)
variable {n : Nat} {source : RegistrationNativeMldsa.Source} {KemSK : Type}

def selected : RecordOwner → World n → Option RawCtxSelectedChain.Kernel
  | .serverPeer keyId, before => before.server.bind fun server => (server.records.server.peers keyId).map (·.kernel)
  | .beacon owner, before => (before.owners[owner]?).bind fun phase => match phase with
      | .inactive _ => none
      | .established _ current => some current

def kernel (frontend : RegistrationNativePublicFrontend.State source) (before : World n) (owner : RecordOwner) :
    Option RawCtxSelectedChain.Kernel := (route frontend owner).bind fun internal => selected internal before

/-- Native kernel interpretation preserves the complete actual assigned owner, including inactive and absent entries and every public/internal handle alias. -/
theorem selected_source (target : RatchetChain) (owner : RecordOwner) (before : World n) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel owner
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase (native (RawCtxSelectedChain.nativeKernel target) before)) =
      (selected owner before).map (RawCtxSelectedChain.nativeKernel target) := by
  cases owner with
  | serverPeer keyId =>
    cases found : before.server with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
        selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native, found]
    | some server =>
      cases peer : server.records.server.peers keyId <;>
        simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
          selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native, nativeServer,
          RawCtxGenericRoleStorage.nativeServer, found, peer]
  | beacon owner =>
    cases found : before.owners[owner]? with
    | none => simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
        selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native, found]
    | some phase => cases phase <;>
        simp [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.currentKernel,
          selected, RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase, native,
          RegistrationNativePlatformPublicAdapterArchivalSelectedChainBeacon.nativePhase, found]

/-- The same literal frontend route selects the interpreted opaque kernel; public owner indices are never identified with internal World slots. -/
theorem kernel_source (target : RatchetChain) (frontend : RegistrationNativePublicFrontend.State source)
    (before : World n) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel frontend
      (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase (native (RawCtxSelectedChain.nativeKernel target) before)) owner =
      (kernel frontend before owner).map (RawCtxSelectedChain.nativeKernel target) := by
  cases found : route frontend owner with
  | none => simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel,
      kernel, found, Option.bind_none, Option.map_none]
  | some internal =>
    simpa only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.nativeKernel,
      kernel, found, Option.bind_some] using selected_source target internal before

/-- Full mathematical native restoration derives the exact live opaque kernel internally; source roots, scalar and prior snapshots are not arguments of the executable getter. -/
theorem restored_kernel (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (target : RatchetChain) (before : World n) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        { backend with world := native (RawCtxSelectedChain.nativeKernel target) before }) =
      (kernel frontend before owner).map (RawCtxSelectedChain.nativeKernel target) :=
  (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel privateRoots scalar frontend
    { backend with world := native (RawCtxSelectedChain.nativeKernel target) before } owner).trans
      (kernel_source target frontend before owner)

/-- Every live record read is the interpretation of the same target-free opaque getter, including inactive/missing owners and the complete guarded skipped-material result. -/
theorem read_source (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (target : RatchetChain) (before : World n) (owner : RecordOwner) (kind : Kind) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        { backend with world := native (RawCtxSelectedChain.nativeKernel target) before }) =
      interpret target (reply kind (kernel frontend before owner)) := by
  cases kind with
  | sendChain =>
    simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      restored_kernel]
    cases found : kernel frontend before owner <;> rfl
  | receiveChain =>
    simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      restored_kernel]
    cases found : kernel frontend before owner <;> rfl
  | skipped sequence =>
    simp only [request, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      restored_kernel]
    cases found : kernel frontend before owner with
    | none => rfl
    | some current =>
      simp only [Option.map_some, Option.bind_some, RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.skipped_source]
      cases selected : RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.skipped current sequence <;>
        simp only [reply, selected, interpret]

/-- Every emitted optional value equals the complete actual source read, without giving the emitter any private source snapshot or selected input. -/
theorem admitted (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (target : RatchetChain) (before : World n) (owner : RecordOwner) (kind : Kind)
    (actual : Option (Secret source KemSK))
    (emitted : RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.emit
      (reply kind (kernel frontend before owner)) = some actual) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        { backend with world := native (RawCtxSelectedChain.nativeKernel target) before }) = actual :=
  (read_source created credential privateRoots scalar frontend backend target before owner kind).trans
    (RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.emit_exact target _ actual emitted)

/-- A withheld record read is an actual successful disclosure of the unavailable current chain, preserving its original request rather than pretending it was a failed read. -/
theorem stopped (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (target : RatchetChain) (before : World n) (owner : RecordOwner) (kind : Kind)
    (withheld : RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.emit
      (source := source) (KemSK := KemSK) (reply kind (kernel frontend before owner)) = none) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
      (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
        { backend with world := native (RawCtxSelectedChain.nativeKernel target) before }) = some (.chain target) := by
  rw [read_source, (RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.stopped_iff _).mp withheld]
  rfl

/-- A reached unavailable-chain read falsifies reconstruction-aware freshness for every target whose protected dependency set contains that chain. The actual source getter and original receipt are used internally. -/
theorem stopped_not_fresh (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (privateRoots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (backend : RegistrationNativePublicInterpreter.State n KemSK)
    (chain : RatchetChain) (before : World n) (owner : RecordOwner) (kind : Kind)
    (crypto : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (rules : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Rule source KemSK)))
    (facts : List (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Timed
      (RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Value source KemSK)))
    (target : RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.Target source)
    (reads : List (RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
    (apiPosition sourceOrdinal : Nat)
    (protectedChain : chain ∈ RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.blocked crypto target)
    (withheld : RegistrationNativePlatformPublicAdapterArchivalSelectedChainReads.emit
      (source := source) (KemSK := KemSK) (reply kind (kernel frontend before owner)) = none) :
    ¬ RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.Fresh crypto rules facts target
      (reads ++ [⟨apiPosition, sourceOrdinal, request owner kind,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
          (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
            { backend with world := native (RawCtxSelectedChain.nativeKernel chain) before })⟩]) := by
  have actual := stopped created credential privateRoots scalar frontend backend chain before owner kind withheld
  intro fresh
  apply fresh.1 chain protectedChain
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.Derivable.given
  apply RegistrationNativePlatformPublicAdapterLiveDisclosureReconstructionFreshness.normalized_known
    (RegistrationNativePlatformPublicAdapterLiveDisclosureTimedFreshness.all facts) _
    ⟨apiPosition, sourceOrdinal, request owner kind,
      RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential (request owner kind)
        (RegistrationNativePublicSourceState.restore privateRoots scalar frontend
          { backend with world := native (RawCtxSelectedChain.nativeKernel chain) before })⟩
    (by simp)
  rw [actual]
  simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge.normalize,
    RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.recordValues, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.selected_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.selected_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.kernel_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.kernel_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.restored_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.restored_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.read_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.stopped

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.stopped_not_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalSelectedChainWorldReads.stopped_not_fresh
