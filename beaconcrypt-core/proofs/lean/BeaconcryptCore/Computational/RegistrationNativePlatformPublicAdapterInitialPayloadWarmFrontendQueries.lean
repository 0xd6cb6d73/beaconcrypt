-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource

/-! All literal frontend callbacks share one native source dictionary, including the full corrected Finish. Their returned local state uses an explicit projection of the fine record-request journal. The input state is literal; the separately proved journal frame is needed to compose adaptive calls on projected local states. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries
open CtxRomAuth AdaptiveCtxReceive
open AdaptiveCtxDynamicKnownKeys hiding project erase
open PqxdhServerAuthExperiment (Setup Codec)
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeHiddenInterpreter (Provider)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (Source)
open RegistrationNativePlatformPublicAdapterInitialPayloadStageClosureSource (erase)
open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredStageInterpreter (implementation)
variable {n : Nat} {ι KemSK ProviderState Reader Response A : Type} {base : OracleSpec ι}



open BeaconcryptCore.Refinement
open RegistrationNativePlatformBoundCompiler (PublicState)
open RegistrationNativePlatformPublicAdapterInitialPayloadCtxProviderChoice (Choice)
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (setup : Setup base KemSK) (codec : Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (wire : RegistrationNativeWire.Wire) (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : Provider KemSK ProviderState) (key : CtxKey)





open RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmServer (view)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmBackendJournal (State Source embed)
open RegistrationNativePlatformPublicAdapterInitialPayloadWarmMaterialJournal (table)
open RegistrationNativePlatformPublicAdapterInitialPayloadStagePublicationSource (evaluate)

open RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish (project cleanLocal)

variable (checks : PqxdhServerAuthExperiment.Checks) (mldsa : RegistrationNativeMldsa.Source)
    (selectedOwner selectedAccept : Nat) (publicPrekey : PqxdhJointIdentity.PeerEncoding)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (selectedSlot : Nat) (knownKeys : Nat → CtxKey) (placeholder : ratchet.RatchetMaterial)

def cleanResult {X : Type}
    (result : X × RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) :=
  (result.1,(cleanLocal result.2.1,result.2.2))

noncomputable def native : QueryImpl RegistrationNativeRawAdapter.TypedSpec
    (StateT (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.State n KemSK ProviderState P mldsa) ProbComp)
  | .inr (.build handle application) => fun before => (cleanResult mldsa) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native setup codec route wire sign seed scalar candidate provider
        keyView failure allocation erased helper writer reservePeer mldsa handle application).run before
  | .inr (.finish index packet) => RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.native setup codec route wire sign seed scalar candidate provider key mldsa index packet
  | query => fun before => (cleanResult mldsa) <$>
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native setup codec route wire sign seed scalar candidate provider key
        checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run before

private theorem other_source (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : Source n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query)).run (localState,before) =
      (cleanResult mldsa) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.native setup codec route wire sign seed scalar candidate provider key
          checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
          (RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project (localState,before)) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.source setup codec route wire sign seed scalar candidate provider key
    checks mldsa selectedOwner selectedAccept publicPrekey keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query localState before
  have observed := congrArg (Functor.map (cleanResult (mldsa := mldsa))) actual
  simp only [Functor.map_map, cleanResult, RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project, Prod.map, id_eq] at observed ⊢
  convert observed using 1; rfl

private theorem build_source
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (handle : Nat) (application : Option (Slice U8))
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.build setup mldsa sign keyView failure allocation reservePeer erased helper writer
          selectedSlot knownKeys placeholder handle application)).run (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (cleanResult mldsa) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native setup codec route wire sign seed scalar candidate provider
          keyView failure allocation erased helper writer reservePeer mldsa handle application).run
          (localState,view (embed (table selectedSlot key knownKeys nonces) before)) := by
  have actual := RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.source setup codec route wire sign seed scalar candidate provider key
    keyView failure allocation erased helper writer reservePeer selectedSlot knownKeys placeholder converted length nonces mldsa handle application localState before
  have observed := congrArg (Functor.map (cleanResult (mldsa := mldsa))) actual
  simp only [Functor.map_map, cleanResult, RegistrationNativePlatformPublicAdapterInitialPayloadWarmOtherSource.project, Prod.map, id_eq] at observed ⊢
  convert observed using 1; rfl

-- Keep fallback matching at its proved source boundary instead of expanding the complete transcript encoder.
attribute [local irreducible] RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.other

/-- Every actual frontend callback retains its exact source result and native state, with the private journal projection explicit and no caller source-image premise. -/
theorem query_source_raw
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion keyView)
    (length : RegistrationNativePlatformOrdinarySourceWorld.AeadLength setup.source.crypto)
    (nonces : Slot n → CtxNonce) (query : RegistrationNativeRawAdapter.TypedSpec.Domain)
    (localState : RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.State mldsa P)
    (before : State n KemSK ProviderState) :
    Prod.map id project <$>
      (evaluate (RegistrationNativePlatformPublicAdapterInitialPayloadUnfilteredWarmClosure.actual setup codec route wire sign seed scalar candidate provider key)
        (RegistrationNativePlatformPublicAdapterInitialPayloadFrontend.handler setup checks wire mldsa sign selectedOwner selectedAccept publicPrekey
          keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer selectedSlot knownKeys placeholder query)).run
        (localState,embed (table selectedSlot key knownKeys nonces) before) =
      (native setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer query).run
        (localState,view (embed (table selectedSlot key knownKeys nonces) before)) := by
  cases query with
  | inl coin =>
    exact other_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
      keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer (.inl coin) localState _
  | inr command => cases command <;> first
    | exact build_source setup codec route wire sign seed scalar candidate provider key mldsa keyView failure allocation reservePeer erased helper writer
        selectedSlot knownKeys placeholder converted length nonces _ _ localState before
    | exact RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.source setup codec route wire sign seed scalar candidate provider key
        selectedSlot knownKeys nonces mldsa _ _ localState before
    | exact other_source setup codec route wire sign seed scalar candidate provider key checks mldsa selectedOwner selectedAccept publicPrekey
        keyView failure allocation reserveRegistration reservePeer reserveFrame erased helper writer _ localState _

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.query_source_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.query_source_raw
