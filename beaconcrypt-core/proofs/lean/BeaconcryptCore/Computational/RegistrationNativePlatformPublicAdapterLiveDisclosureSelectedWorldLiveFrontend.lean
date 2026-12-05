-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript
/-! The original record mode O/P plus all live reads compiles through its unchanged complete secrecy ledger, public-adapter lowerer, raw parser and current typed frontend. Public Finish bytes and every repeated same-bit test remain literal. Private clocks count high API calls and original lower callbacks separately; a malformed raw callback still has its source ordinal although it may make no typed call. This saved-client construction is not yet the complete physical-source compiler or cryptographic freshness/event correspondence. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure (ReadCall)
variable {n : Nat} {KemSK P Reader Response A : Type} {source : RegistrationNativeMldsa.Source}

abbrev Spec (mode : PqxdhDeploymentInterface.Mode) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.Spec (source := source) (KemSK := KemSK) mode
abbrev Component (n : Nat) (KemSK : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.Spec n KemSK source
abbrev Front (source : RegistrationNativeMldsa.Source) (P : Type) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State source P
abbrev Frontend (n : Nat) (KemSK P : Type) (source : RegistrationNativeMldsa.Source) :=
  QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (Front source P) (OracleComp (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)))

structure Local (source : RegistrationNativeMldsa.Source) (KemSK P : Type) (mode : PqxdhDeploymentInterface.Mode) where
  ledger : RegistrationNativeLedger.State
  frontend : Front source P
  apiPosition : Nat
  sourceOrdinal : Nat
  transcript : List (RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.Receipt source KemSK mode)

abbrev M (n : Nat) (KemSK P : Type) (source : RegistrationNativeMldsa.Source) (mode : PqxdhDeploymentInterface.Mode) :=
  StateT (Local source KemSK P mode) (OracleComp (Component n KemSK source))

def embed : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
    (OracleComp (Component n KemSK source)) := fun query => (Component n KemSK source).query (.inl query)

noncomputable def typed (implementation : Frontend n KemSK P source) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl RegistrationNativeRawAdapter.TypedSpec (M n KemSK P source mode) := fun query before =>
  (fun result => (result.1, { before with frontend := result.2 })) <$>
    simulateQ embed ((implementation query).run before.frontend)

noncomputable def low (wire : RegistrationNativeWire.Wire) (implementation : Frontend n KemSK P source)
    (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl RegistrationNativePlatformPublicAdapterLowSpec.Spec (M n KemSK P source mode) := fun query before =>
  (simulateQ (typed implementation mode)
    (simulateQ (RegistrationNativeRawAdapter.adapter wire)
      (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))).run
        { before with sourceOrdinal := before.sourceOrdinal + 1 }

noncomputable def ordinary (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (implementation : Frontend n KemSK P source) (mode : PqxdhDeploymentInterface.Mode)
    (query : (RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Domain) :
    M n KemSK P source mode ((RegistrationNativePlatformPublicAdapterInterface.ModeSpec mode).Range query) := fun before => do
  let result ← (simulateQ (low wire implementation mode)
    ((RegistrationNativePlatformPublicAdapterLiveDisclosureLedger.originalHandler crypto
      (RegistrationNativeWire.ledgerCodec wire) serverKid bounds mode query).run before.ledger)).run before
  let receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.Receipt source KemSK mode :=
    ⟨before.sourceOrdinal, result.2.sourceOrdinal, ⟨.inl query, result.1.1⟩⟩
  pure (result.1.1, { result.2 with ledger := result.1.2, apiPosition := before.apiPosition + 1, transcript := before.transcript ++ [receipt] })

noncomputable def disclosure (mode : PqxdhDeploymentInterface.Mode) (request : Request) :
    M n KemSK P source mode (Option (Secret source KemSK)) := fun before => do
  let reply ← (Component n KemSK source).query (.inr
    ⟨before.frontend.1.1, before.apiPosition, before.sourceOrdinal, request⟩)
  let receipt : RegistrationNativePlatformPublicAdapterLiveDisclosureRootRecordTranscript.Receipt source KemSK mode :=
    ⟨before.sourceOrdinal, before.sourceOrdinal, ⟨.inr request, reply⟩⟩
  pure (reply, { before with apiPosition := before.apiPosition + 1, transcript := before.transcript ++ [receipt] })

noncomputable def handler (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (implementation : Frontend n KemSK P source) (mode : PqxdhDeploymentInterface.Mode) :
    QueryImpl (Spec (source := source) (KemSK := KemSK) mode) (M n KemSK P source mode)
  | .inl query => ordinary crypto wire serverKid bounds implementation mode query
  | .inr request => disclosure mode request

noncomputable def compile (crypto : Pqxdh.Crypto) (wire : RegistrationNativeWire.Wire)
    (serverKid : U64) (bounds : PqxdhDeploymentInterface.FreshBounds)
    (implementation : Frontend n KemSK P source) (mode : PqxdhDeploymentInterface.Mode)
    (work : OracleComp (Spec (source := source) (KemSK := KemSK) mode) A) (before : Local source KemSK P mode) :
    OracleComp (Component n KemSK source) (A × Local source KemSK P mode) :=
  (simulateQ (handler crypto wire serverKid bounds implementation mode) work).run before

/-- A read forwards the current retained frontend route with separate public API/source clocks, adds no lower callback, and retains the original optional reply. It forwards no private source tape, root demand or semantic DAG. -/
theorem disclosure_tree (mode : PqxdhDeploymentInterface.Mode) (request : Request) (before : Local source KemSK P mode) :
    (disclosure (n := n) mode request).run before = (do
      let reply ← (Component n KemSK source).query (.inr
        ⟨before.frontend.1.1, before.apiPosition, before.sourceOrdinal, request⟩)
      pure (reply, { before with apiPosition := before.apiPosition + 1, transcript := before.transcript ++ [⟨before.sourceOrdinal, before.sourceOrdinal, ⟨.inr request, reply⟩⟩] })) := rfl

/-- Each original lower callback advances the source-prefix clock exactly once before its literal raw/typed controller, including callbacks which parse to a pure rejection. -/
theorem low_tree (wire : RegistrationNativeWire.Wire) (implementation : Frontend n KemSK P source)
    (mode : PqxdhDeploymentInterface.Mode) (query : RegistrationNativePlatformPublicAdapterLowSpec.Spec.Domain)
    (before : Local source KemSK P mode) :
    (low wire implementation mode query).run before =
      (simulateQ (typed implementation mode)
        (simulateQ (RegistrationNativeRawAdapter.adapter wire)
          (RegistrationNativePlatformPublicAdapterLowSpec.nativeAdapter query))).run
            { before with sourceOrdinal := before.sourceOrdinal + 1 } := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.disclosure_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.disclosure_tree

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.low_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveFrontend.low_tree
