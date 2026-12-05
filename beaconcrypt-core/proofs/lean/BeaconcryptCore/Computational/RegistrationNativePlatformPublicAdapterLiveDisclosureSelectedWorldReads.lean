-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution
/-! The selected-material client reads ordinary live fields from their current frontend, owned pool and retained token map; it reads record fields from the opaque World through the public owner's stored route. Its executable answer and history contain no selected key. Private root and scalar parameters are ordinary retained inputs of this material hop; this module does not supply unavailable secrets of an earlier root or identity hybrid. Mathematical restoration interprets only opaque record material. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads
open PqxdhSecretInputKdf (RootOutput)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (RecordOwner Request Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes (State)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads (Kind)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory (Answer)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type} {n : Nat}

def record : Request → Option (RecordOwner × Kind)
  | .sendChain owner => some (owner, .sendChain)
  | .receiveChain owner => some (owner, .receiveChain)
  | .skipped owner sequence => some (owner, .skipped sequence)
  | _ => none

def restore (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (world : RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.State n) :
    RegistrationNativeExperiment.State n KemSK source :=
  RegistrationNativePublicSourceState.restore roots scalar frontend
    ⟨RegistrationNativeReferenceInterpreter.initial,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore world (PqxdhRecordLiftWorld.initial (n := n)).primitive.2,
      pool, []⟩

noncomputable def answer (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (world : State n) (request : Request) : Option (Answer source KemSK) :=
  match record request with
  | some (owner, kind) =>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.reply kind
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel frontend world owner)).map Answer.record
  | none =>
      (RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
        (restore roots scalar frontend pool
          (RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase (PqxdhRecordLiftWorld.initial (n := n))))).map Answer.known

private theorem interpret_known (key : RootOutput) (value : Option (Secret source KemSK)) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.interpret key (value.map Answer.known) = value := by
  cases value <;> rfl

/-- The interpreted source record getter reaches the exact opaque slot via the literal stored frontend route, without equating public and internal owner indices. -/
theorem restored_kernel (key : RootOutput) (roots : RegistrationServerReferenceRestore.Roots)
    (scalar : PqxdhJointGapDh.ScalarBytes) (frontend : RegistrationNativePublicFrontend.State source)
    (pool : PqxdhLiveKemBirth.Pool KemSK) (world : State n) (owner : RecordOwner) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.kernel owner
      (restore roots scalar frontend pool
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key world)) =
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel frontend world owner).map
        (RawCtxSelectedMessageReveals.nativeKernel key) := by
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.restored_kernel roots scalar frontend
    (⟨RegistrationNativeReferenceInterpreter.initial,
      RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorldExecution.restore
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key world)
        (PqxdhRecordLiftWorld.initial (n := n)).primitive.2, pool, []⟩ : RegistrationNativePublicInterpreter.State n KemSK) owner
  exact actual.trans
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel_native key frontend world owner)

/-- Every live read is exactly the mathematical interpretation of its key-free answer, including all missing fields, consumed token handles, source phase restrictions and complete skipped material. -/
theorem read_exact (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (key : RootOutput)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (world : State n) (request : Request) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
      (restore roots scalar frontend pool
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key world)) =
      RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.interpret key
        (answer created credential roots scalar frontend pool world request) := by
  cases request with
  | identity owner =>
    simp only [answer, record, interpret_known]
    cases owner <;> rfl
  | mldsa owner =>
    simp only [answer, record, interpret_known]
    cases owner <;> rfl
  | beacon index field => simp only [answer, record, interpret_known]; rfl
  | tokenRoot handle => simp only [answer, record, interpret_known]; rfl
  | tokenInput handle => simp only [answer, record, interpret_known]; rfl
  | sendChain owner =>
    simp only [answer, record, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      restored_kernel, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.reply]
    cases found : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel frontend world owner <;> rfl
  | receiveChain owner =>
    simp only [answer, record, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      restored_kernel, RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.reply]
    cases found : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel frontend world owner <;> rfl
  | skipped owner sequence =>
    simp only [answer, record, RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read,
      restored_kernel]
    cases found : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadRoutes.kernel frontend world owner with
    | none => rfl
    | some current =>
      simp only [Option.map_some, Option.bind_some, RawCtxSelectedMessageReveals.skipped_map]
      cases selected : RawCtxSelectedMessageReveals.skipped current sequence <;>
        simp only [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.reply, selected,
          RawCtxMaterialInterpretation.mapOption, Option.map_none, Option.map_some,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.interpret,
          RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedReads.interpret]

/-- Successful emission returns the full literal current source value without taking the selected key as an executable input. -/
theorem admitted (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (key : RootOutput)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (world : State n) (request : Request) (actual : Option (Secret source KemSK))
    (emitted : RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit
      (answer created credential roots scalar frontend pool world request) = some actual) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
      (restore roots scalar frontend pool
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key world)) = actual :=
  (read_exact created credential key roots scalar frontend pool world request).trans
    (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.emit_exact key _ actual emitted)

noncomputable def entry (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (world : State n) (apiPosition sourceOrdinal : Nat) (request : Request) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.Entry source KemSK :=
  ⟨apiPosition, sourceOrdinal, request, answer created credential roots scalar frontend pool world request⟩

/-- Private receipt construction uses the actual distinct API/source clocks and retains the exact interpreted current read; no source tape or disposed field is copied into the answer. -/
theorem entry_exact (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (key : RootOutput)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (frontend : RegistrationNativePublicFrontend.State source) (pool : PqxdhLiveKemBirth.Pool KemSK)
    (world : State n) (apiPosition sourceOrdinal : Nat) (request : Request) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.receipt key
      (entry created credential roots scalar frontend pool world apiPosition sourceOrdinal request) =
      ⟨apiPosition, sourceOrdinal, request,
        RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential request
          (restore roots scalar frontend pool
            (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key world))⟩ := by
  exact congrArg (fun value =>
    (⟨apiPosition, sourceOrdinal, request, value⟩ :
      RegistrationNativePlatformPublicAdapterLiveDisclosureReadChronology.Receipt source KemSK))
      (read_exact created credential key roots scalar frontend pool world request).symm

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads


/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.restored_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.restored_kernel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.read_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.read_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.admitted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.entry_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.entry_exact
