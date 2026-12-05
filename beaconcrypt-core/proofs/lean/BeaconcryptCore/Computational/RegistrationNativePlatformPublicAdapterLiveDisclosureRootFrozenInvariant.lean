-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules
/-! The complete initial challenge snapshot is linked to its own original root demand, including after actual token consumption. Both the frozen source Carrier and the continuing private root membership are maintained inside the actual high execution. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRequestMonad
open AdapterPublicWrapperRustT (RustT)
open RegistrationNativePlatformPublicAdapterSourceRuntime (run embed)
variable {n : Nat} {I KemSK P E R Error A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}
variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [primitives : AdapterSealPrimitive.Operations]
variable [PublicWrapperPlatform.Allocator] [PublicWrapperPlatform.LocalOperations] [PublicWrapperPlatform.ContainerOperations]
variable [PublicWrapperPlatform.CryptoOperations] [AdapterPublicOrdinaryPlatform.LookupOperations] [FrameDispatchFallback.Operations]
variable [originalGenerators : AdapterBeaconConstructorRequestMonad.Operations (RustT ProbComp)]
variable [originalCrypto : CryptoOperations (RustT ProbComp)]
variable [originalLocal : LocalOperations (RustT (StateT P ProbComp))]
variable [originalContainers : ContainerOperations (RustT (StateT P ProbComp))]
variable {setup : PqxdhServerAuthExperiment.Setup base KemSK} {checks : PqxdhServerAuthExperiment.Checks}
variable (configuration : RegistrationNativePlatformPublicAdapterConfiguration.Configuration
  (P := P) (E := E) (R := R) (Error := Error) (source := source) setup checks)
variable (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)


variable (correct : PqxdhSecretInputKdf.SourceRootCorrect setup.source setup.hmac)
open RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh
local notation "High" => RegistrationNativePlatformPublicAdapterLiveDisclosureRootHigh.State (n := n) configuration created credential

noncomputable def Invariant (current : High) : Prop :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighAssociation.Invariant configuration created credential current ∧
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen.Snapshot configuration created credential current ∧
    RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.Snapshot configuration created credential
      (erase configuration created credential current)

/-- Every actual high operation retains both the exact frozen source Carrier and its original root-demand association. -/
theorem query (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (selected : (Spec (source := source) (KemSK := KemSK)).Domain)
    (before : High) (result : (Spec (source := source) (KemSK := KemSK)).Range selected × High)
    (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((handler configuration created credential correct serverKid bounds bit selected).run before)) :
    Invariant configuration created credential result.2 := by
  refine ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureRootHighAssociation.query
    configuration created credential correct serverKid bounds bit selected before result prior.1 supported,
    RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozen.query_snapshot
      configuration created credential correct serverKid bounds bit selected before result prior.1.2 prior.2.1 supported, ?_⟩
  have actual : (result.1, erase configuration created credential result.2) ∈ support
      ((RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.handler configuration created credential serverKid bounds bit selected).run
        (erase configuration created credential before)) := by
    rw [← query_erase configuration created credential correct serverKid bounds bit selected before, support_map]
    exact Set.mem_image_of_mem _ supported
  exact RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.query_snapshot
    configuration created credential serverKid bounds bit selected (erase configuration created credential before)
      (result.1, erase configuration created credential result.2) prior.1.1.2 prior.2.2 actual

/-- Arbitrary adaptive complete high programs preserve the original frozen token/root relation without replacing source failure or disclosure branches. -/
theorem program (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds) (bit : Bool)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK)) A)
    (before : High) (result : A × High) (prior : Invariant configuration created credential before)
    (supported : result ∈ support ((simulateQ (handler configuration created credential correct serverKid bounds bit) work).run before)) :
    Invariant configuration created credential result.2 :=
  PqxdhRecordLiftFlat.support_keep_oracle (handler configuration created credential correct serverKid bounds bit)
    (Invariant configuration created credential)
    (fun selected current proof actual called => query configuration created credential correct serverKid bounds bit selected current actual proof called)
    work before prior result supported

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The selected actual frozen source token recovers its exact original private root request, authentication ordinal and fresh native session frontier, even after Build consumes it. -/
theorem lookup (current : High) (maintained : Invariant configuration created credential current)
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : current.2.1.initial.selected = some dispatch)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (present : dispatch.before.tokens dispatch.session = some token) :
    ∃ authentication : RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.Receipt,
    ∃ accepted birth, ∃ receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootReceipt.Receipt
      (n := n) (source := source) (KemSK := KemSK) (P := P) setup.source setup.hmac accepted birth,
      token.registration = (⟨accepted⟩ : peer.ConsumedRegistration) ∧
      receipt.root ∈ current.1.2.2.roots ∧
      authentication.callback = receipt.root.sourceOrdinal ∧
      receipt.root.callback = some (.inl (.inr (.accept authentication.packet))) ∧
      ∃ opening : RegistrationNativePlatformPublicAdapterLiveDisclosureRootKnowledgeRules.RootState
        (n := n) (source := source) (P := P) (KemSK := KemSK),
        receipt.root.callbackStart = some opening ∧ dispatch.session = opening.1.1.1.server.sessions.length := by
  obtain ⟨frozen, authentication, stored, _source, recorded, equal⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.lookup configuration created credential
      (erase configuration created credential current) maintained.2.2 dispatch selected token present
  obtain ⟨accepted, birth, receipt, reached, matched, ordinal, command, frontier⟩ :=
    maintained.2.1 frozen stored dispatch.session authentication recorded
  exact ⟨authentication, accepted, birth, receipt, equal.symm.trans matched, reached, ordinal, command, frontier⟩

omit [PublicWrapperPlatform.CryptoOperations] [FrameDispatchFallback.Operations] in
/-- The actual frozen Carrier's full authentication receipt and the current root occurrence are recovered together from the selected source token. -/
theorem lookup_auth (current : High) (maintained : Invariant configuration created credential current)
    (dispatch : RegistrationNativePlatformPublicAdapterInitialPayloadRuntime.Dispatch R)
    (selected : current.2.1.initial.selected = some dispatch)
    (token : beaconcrypt_public_wrapper.server.RegistrationOutput)
    (present : dispatch.before.tokens dispatch.session = some token) :
    ∃ frozen authentication, current.2.2 = some frozen ∧
      dispatch.before = RegistrationNativePlatformPublicAdapterLiveDisclosureInitialLedgerModel.sourceObjects configuration created credential frozen ∧
      (RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.scan frozen.2
        RegistrationNativePlatformPublicAdapterInitialPayloadTokenChronology.empty).tokens dispatch.session = some authentication ∧
      authentication.registration = token.registration ∧
      RegistrationNativePlatformPublicAdapterLiveDisclosureRootAssociation.Linked (setup := setup) current.1.2.2 dispatch.session authentication := by
  obtain ⟨frozen, authentication, stored, source, recorded, equal⟩ :=
    RegistrationNativePlatformPublicAdapterInitialPayloadHighFrozen.lookup configuration created credential
      (erase configuration created credential current) maintained.2.2 dispatch selected token present
  exact ⟨frozen, authentication, stored, source, recorded, equal,
    maintained.2.1 frozen stored dispatch.session authentication recorded⟩

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.query

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.lookup

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.lookup_auth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootFrozenInvariant.lookup_auth
