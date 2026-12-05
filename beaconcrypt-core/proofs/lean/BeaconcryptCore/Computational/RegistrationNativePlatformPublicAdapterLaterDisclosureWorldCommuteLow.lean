-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowInv
/-! Route A' per-low-query commutation of the World client with the archival entry service (A-FA-16g).

The archival later-disclosure middle hop compares the archival first phase, in which every native query is lowered to low queries and each low query is annotated by the archival template and answered by the callback-level entry family under the lazy uniform entry table (`codexNative`), with the World client, in which the same native query is answered by the gated native entropy program of the route-A' environment and the shared guarded record World (`jointLow`). The two state spaces are related through a common view (`viewC`, `viewJ`): the analysis projection of the entry state, World and entry cache, and the disclosed archive together with the startup fields.

`low_commute` is the per-query statement for every native query (coins, the public hash, the six environment commands and the four record commands): from every joint state satisfying the joint invariant `Inv`, the World client's query seen through the view is the common view-level step `implNative` at the viewed state; raw record traffic additionally needs the native scope premise `LedgerScope.Allowed`, which every query of the Codex first program satisfies. `LaterDisclosureWorldCommuteLow.codex_view` (no premise) is the Codex side of the same equation. Together they say that the two sides are projections of one view-level execution, which is what the composition of the first phase needs (VCVio's state-projection rule, `OracleComp.map_run_simulateQ_eq_of_query_map_eq` and its query-restricted form `map_run_allowed`). -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (JointA)

variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

section Low
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (start : RegistrationNativeKemServerState.State n mlSource)
variable [primitive : AdapterSealPrimitive.Operations]
variable (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (keyView : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (selectedAccept selected : Nat) (prepared : RegistrationNativePlatformPublicAdapterArchivalIndexedExtract.Prepared KemSK)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E))

/-- Every native query of the World client agrees with the common native step under the views, from every joint state satisfying the joint invariant (memo section 7: `env_commute`, `coin_commute`, `hash_commute` and `send_commute` together); raw record traffic needs the native scope premise. -/
theorem low_commute (query : RegistrationNativeInterface.Spec.Domain)
    (allowed : RegistrationNativePlatformPublicAdapterLedgerScope.Allowed query) (s : JointA n mlSource KemSK P)
    (inv : Inv created start s) :
    Prod.map id (viewJ created start) <$>
        (jointLow setup checks representation writer credential keyView failure allocation reserveRegistration reservePeer erased helper
          selectedAccept selected prepared wire route reserveFrame query).run s =
      (implNative setup checks representation created selected prepared wire route reserveFrame writer credential keyView failure
        allocation reserveRegistration reservePeer erased helper selectedAccept start query).run (viewJ created start s) := by
  obtain ⟨_, aligned, covered, fixed, started⟩ := inv
  rcases query with coin | command
  · exact coin_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
      reservePeer erased helper selectedAccept selected prepared wire route reserveFrame coin s fixed started covered
  · cases command with
    | hash bytes =>
        exact hash_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame bytes s fixed started covered
    | serverSend keyId bytes =>
        exact serverSend_commute setup checks representation created start writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame keyId bytes s fixed
          started covered
    | beaconSend owner bytes =>
        exact beaconSend_commute setup checks representation created start writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame owner bytes s fixed
          started covered aligned
    | serverRaw raw =>
        exact serverRaw_commute setup checks representation created start writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame raw allowed s fixed
          started covered
    | beaconRaw owner raw =>
        exact beaconRaw_commute setup checks representation created start writer credential keyView failure allocation
          reserveRegistration reservePeer erased helper selectedAccept selected prepared wire route reserveFrame owner raw allowed s
          fixed started covered aligned
    | create edPin mlPin keyId =>
        exact env_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame ⟨.create edPin mlPin keyId, trivial⟩ s fixed
    | bundle owner =>
        exact env_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame ⟨.bundle owner, trivial⟩ s fixed
    | accept raw =>
        exact env_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame ⟨.accept raw, trivial⟩ s fixed
    | build session payload =>
        exact env_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame ⟨.build session payload, trivial⟩ s fixed
    | finish owner raw =>
        exact env_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame ⟨.finish owner raw, trivial⟩ s fixed
    | hmac key message =>
        exact env_commute setup checks representation created start writer credential keyView failure allocation reserveRegistration
          reservePeer erased helper selectedAccept selected prepared wire route reserveFrame ⟨.hmac key message, trivial⟩ s fixed

end Low

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.low_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.low_commute
