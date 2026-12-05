-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads
/-! The ongoing opaque World and literal current frontend share one key-free component interpreter with every live getter. Reads use the current retained frontend/pool and actual opaque record routes; exact private read receipts are appended before selected-material stopping. Original profile compilers can supply their own public clocks and observation interface. This construction supplies no hidden target key, semantic DAG or source tape to the executable read observer. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure
open PqxdhServerAuthExperiment (Setup)
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame
open RawCtxSelectedParentTable RawCtxSelectedParentEntry
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterLiveDisclosure (Request Secret)
open RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory (emit)
variable {n : Nat} {I KemSK ProviderState P A : Type} {base : OracleSpec I} {source : RegistrationNativeMldsa.Source}

structure ReadCall (source : RegistrationNativeMldsa.Source) where
  frontend : RegistrationNativePublicFrontend.State source
  apiPosition : Nat
  sourceOrdinal : Nat
  request : Request

abbrev ReadSpec (source : RegistrationNativeMldsa.Source) (KemSK : Type) :=
  ReadCall source →ₒ Option (Secret source KemSK)
abbrev Spec (n : Nat) (KemSK : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK + ReadSpec source KemSK
abbrev State (n : Nat) (KemSK ProviderState : Type) (source : RegistrationNativeMldsa.Source) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.State n KemSK ProviderState ×
    List (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReadHistory.Entry source KemSK)
abbrev M (n : Nat) (KemSK ProviderState : Type) (source : RegistrationNativeMldsa.Source) (A : Type) :=
  OptionT (StateT (State n KemSK ProviderState source) (OracleComp AdaptiveCtxDynamicKnownKeys.Spec)) A

noncomputable def ordinary
    (implementation : QueryImpl (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.M n KemSK ProviderState))
    (query : (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Domain) :
    M n KemSK ProviderState source ((RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.Spec n KemSK).Range query) :=
  OptionT.mk fun before => (fun result => (result.1, (result.2, before.2))) <$> (implementation query).run.run before.1

noncomputable def read (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : ReadCall source) : M n KemSK ProviderState source (Option (Secret source KemSK)) :=
  OptionT.mk fun before =>
    let entry := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.entry created credential roots scalar
      query.frontend before.1.1.pool before.1.2 query.apiPosition query.sourceOrdinal query.request
    pure (emit entry.answer, (before.1, before.2 ++ [entry]))

noncomputable def handler (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) : QueryImpl (Spec n KemSK source) (M n KemSK ProviderState source)
  | .inl query => ordinary (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldClosure.handler
      setup wire sign seed scalar candidate provider nonces prior parent target nonce next route decode) query
  | .inr query => read created credential roots scalar query

/-- A live read appends its complete opaque receipt before emission, including unavailable material, and makes no component query. The selected key is absent from this executable formula. -/
theorem read_run (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : ReadCall source) (before : State n KemSK ProviderState source) :
    (read created credential roots scalar query).run.run before =
      let entry := RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.entry created credential roots scalar
        query.frontend before.1.1.pool before.1.2 query.apiPosition query.sourceOrdinal query.request
      pure (emit entry.answer, (before.1, before.2 ++ [entry])) := rfl

/-- Every successfully emitted reply is the full literal getter of the current mathematically interpreted native state for every selected key. No key is supplied to the executable closure. -/
theorem read_source (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential source) (key : RootOutput)
    (roots : RegistrationServerReferenceRestore.Roots) (scalar : PqxdhJointGapDh.ScalarBytes)
    (query : ReadCall source) (before : State n KemSK ProviderState source) (reply : Option (Secret source KemSK))
    (emitted : emit (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.answer created credential roots scalar
      query.frontend before.1.1.pool before.1.2 query.request) = some reply) :
    RegistrationNativePlatformPublicAdapterLiveDisclosureNativeFields.read created credential query.request
      (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.restore roots scalar query.frontend before.1.1.pool
        (RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldTypes.native key before.1.2)) = reply :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldReads.admitted created credential key roots scalar
    query.frontend before.1.1.pool before.1.2 query.request reply emitted

/-- The entire literal frontend, ongoing World and all live read interfaces ignore replacement of the selected full76 table cell, while retaining every opaque stopping receipt. -/
theorem selected_cell (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (nonces : Slot n → CtxRomAuth.CtxNonce)
    (prior : Prior) (parent : Option Entry) (target : RootOutput) (nonce : NonceOutput) (next : RootOutput) (replacement : FullOutput)
    (route : RawCtxServerRouting.SenderDecoder) (decode : RawCtxReceive.FrameDecoder)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize)) (credential : RegistrationNativeMldsa.Credential source)
    (roots : RegistrationServerReferenceRestore.Roots) :
    handler setup wire sign seed scalar candidate provider nonces
      (Function.update prior (RawCtxSelectedParentPrivatePatch.targetAddress target) replacement) parent target nonce next route decode created credential roots =
      handler setup wire sign seed scalar candidate provider nonces prior parent target nonce next route decode created credential roots := by
  funext query
  cases query with
  | inl query =>
    unfold handler
    rw [RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldPriorProgram.closure_handler]
  | inr query => rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.read_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.read_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.read_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.read_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.selected_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureSelectedWorldLiveClosure.selected_cell
