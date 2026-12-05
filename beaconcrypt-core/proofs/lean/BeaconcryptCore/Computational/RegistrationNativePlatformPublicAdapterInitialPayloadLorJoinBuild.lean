-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves
/-! Join of the Server Build callback for the initial-payload left-or-right bound.

The tracked hidden-game callback `LorJoinOther.tracked` at the Build query `.inr (.build handle application)` runs the literal public frontend Build (`PublicFrontend.build`): it compiles the literal Server SDK controller `ServerFrontendProgram.program handle application` from the current Server state through the literal source compiler `ServerFrontendCompiler.target`, embeds the resulting Server frontend queries with `PublicFrontend.buildEmbedding` and `PublicFrontend.embedLocal`, answers them by the selective-entropy backend `SelectiveEntropyBackend.handler` under the canonical guarded protocol World, and finally stores the new Server state and receipts and clears the write-only record-request journal. The warm native callback `LorJoinOther.native` (literally `WarmFrontendQueries.native`) answers the same query by `WarmFrontendBuild.native`: the same compiled controller evaluated by `WarmNativeServer.evaluateNative` over the native Server dictionary, followed by the same bookkeeping (`WarmFrontendBuild.install`) and the clean-up `WarmFrontendQueries.cleanResult`.

`build_join` proves that the tracked Build callback followed by the join state map `LorJoinState.pi stop` has exactly the same output distribution as the warm native Build callback run from the mapped state, for every handle, every application payload, every constant private stop flag and every tracked start state. The proof strips the Build wrapper on both sides and applies the program-level Server leaf join `LorJoinServerLeaves.server_program` (built from `server_leaf`, which covers every leaf of `ServerFrontendCompiler.Spec`) together with the selective-backend projection `LorJoinOther.tracked_program`. `build_join_warm` restates it with the literal `WarmFrontendQueries.native` on the right, and `build_join_frontend` with the literal `WarmFrontendBuild.native` and `cleanResult`.

Because the statements are equalities of full output distributions of the whole callback, every branch of the Build callback is covered: the refusal of an unknown or already used handle (`ServerMaterialFrontend.take`) and of an absent application payload, the pre-seal refusals of the controller (authentication pin, reservation, occupancy and material demand refusal), the sealing step, the signing step, the platform writer failures, and Server installation with its occupied or exhausted refusal. There is no hypothesis beyond data, no probability bound, no loss term and no cryptographic premise. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild
open BeaconcryptCore.Refinement
open PqxdhServerAuthExperiment (Setup Checks)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState (TState CState proj pi)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinOther (tracked native tracked_unfold tracked_program)

private theorem map_apply {M : Type → Type} [Monad M] [LawfulMonad M] {S X Y : Type}
    (observe : X → Y) (work : StateT S M X) (before : S) :
    (observe <$> work) before = Prod.map observe id <$> work before := StateT.run_map observe work before

variable {n : Nat} {ι KemSK : Type} {base : OracleSpec ι}
variable {ProviderState Platform E : Type} [primitive : AdapterSealPrimitive.Operations]

variable (setup : Setup base KemSK) (checks : Checks) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (source : RegistrationNativeMldsa.Source)
    (credential : RegistrationNativeMldsa.Credential source)
    (seed : PqxdhJointIdentity.IdentitySeed) (scalar : PqxdhJointGapDh.ScalarBytes)
    (candidate : PqxdhKemIndCca.MlKemSharedSecret) (provider : RegistrationNativeHiddenInterpreter.Provider KemSK ProviderState)
    (key : CtxRomAuth.CtxKey) (selectedOwner selectedAccept : Nat)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT Platform ProbComp))
    (reserveRegistration reservePeer : StateT Platform ProbComp Bool)
    (reserveFrame : Nat → StateT Platform ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT Platform ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT Platform ProbComp))

/-- The Build callback join: the tracked Build callback (literal public frontend Build over the selective-entropy backend and the guarded World) followed by the join state map is the warm native Build callback from the mapped state, on every branch. -/
theorem build_join (handle : Nat) (application : Option (Slice U8))
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before =
      (native setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run (pi stop before) := by
  have hT := tracked_program setup wire route seed scalar candidate provider (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
    (RegistrationNativeMldsa.owned source credential) key
    ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
      source (RegistrationNativeMldsa.owned source credential) selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation
      reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before.1.1) before.1.2 before.2
  have hD := fun {X : Type} (work : OracleComp (RegistrationNativePlatformServerFrontendCompiler.Spec n) X) current =>
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinServerLeaves.server_program setup wire route seed scalar candidate provider
      (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) work current :
        (_ : ProbComp _) = _)
  rw [tracked_unfold]
  calc _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$>
        ((fun r => (r.1.1, (r.1.2, proj r.2))) <$>
          (simulateQ (CborRecordWorldSimulation.guarded setup (CborRawCanonicalBuild.canonical (RegistrationNativeWire.ledgerCodec wire)) route)
            ((simulateQ (RegistrationNativePlatformSelectiveEntropyBackend.handler setup (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)
              (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider)
              ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks
                (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner
                selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
                (.inr (.build handle application))).run before.1.1)).run before.1.2)).run before.2) := by
          simp only [simulateQ_map, StateT.run_map, Functor.map_map]; rfl
    _ = (fun y => (y.1.1, (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendFinish.cleanLocal (y.1.2, stop), y.2))) <$>
        (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadFrontendOrdinarySource.actual setup (RegistrationNativeWire.ledgerCodec wire) route
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider)
          ((RegistrationNativePlatformPublicFrontend.handler (n := n) (KemSK := KemSK) setup checks
            (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) source (RegistrationNativeMldsa.owned source credential) selectedOwner
            selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer
            (.inr (.build handle application))).run before.1.1)).run (before.1.2, proj before.2) := by rw [hT]
    _ = _ := by
          simp only [RegistrationNativePlatformPublicFrontend.handler, RegistrationNativePlatformPublicFrontend.executeLocal,
            RegistrationNativePlatformPublicFrontend.build, StateT.run] at hD ⊢
          simp only [simulateQ_map, map_apply, Functor.map_map]
          rw [hD]
          simp only [native, RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native,
            RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native,
            RegistrationNativePlatformPublicAdapterInitialPayloadWarmNativeServer.evaluateNative,
            RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult, pi, StateT.run, Functor.map_map]
          rfl

/-- The Build callback join with the literal warm native dictionary `WarmFrontendQueries.native` on the right. -/
theorem build_join_warm (handle : Nat) (application : Option (Slice U8))
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.native (n := n) setup (RegistrationNativeWire.ledgerCodec wire) route
        (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider key
        checks source selectedOwner selectedAccept (setup.dh.publicKey scalar) view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer (.inr (.build handle application))).run (pi stop before) :=
  build_join setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer handle application stop before

include key in
/-- The Build callback join with the literal warm frontend Build `WarmFrontendBuild.native` and the clean-up `WarmFrontendQueries.cleanResult` on the right. The CTX key `key` occurs on neither side (the native Build does not read it); it is a parameter only because `build_join` is stated for the key-indexed `LorJoinOther.native`. -/
theorem build_join_frontend (handle : Nat) (application : Option (Slice U8))
    (stop : Bool) (before : TState n KemSK ProviderState Platform source) :
    Prod.map id (pi stop) <$>
      (tracked setup checks wire route source credential seed scalar candidate provider selectedOwner selectedAccept view failure allocation
        reserveRegistration reservePeer reserveFrame erased helper writer (.inr (.build handle application))).run before =
      (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendQueries.cleanResult source) <$>
        (RegistrationNativePlatformPublicAdapterInitialPayloadWarmFrontendBuild.native setup (RegistrationNativeWire.ledgerCodec wire) route
          (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire) (RegistrationNativeMldsa.owned source credential) seed scalar candidate provider
          view failure allocation erased helper writer reservePeer source handle application).run (pi stop before) :=
  build_join setup checks wire route source credential seed scalar candidate provider key selectedOwner selectedAccept view failure allocation
    reserveRegistration reservePeer reserveFrame erased helper writer handle application stop before

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join_warm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join_warm

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join_frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinBuild.build_join_frontend
