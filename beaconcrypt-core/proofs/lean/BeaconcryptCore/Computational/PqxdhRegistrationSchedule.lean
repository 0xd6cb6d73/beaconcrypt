-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.PqxdhRegistrationAdmission
import BeaconcryptCore.Computational.PqxdhRegistrationPending
import BeaconcryptCore.Computational.PqxdhRegistrationResponse
import BeaconcryptCore.Computational.PqxdhRegistrationBeacon

/-! An operational registration scheduler runs the existing complete Server and Beacon source programs. Owner indices are public addresses, not cryptographic identities. The single live Server and dynamically created Beacons share the original Extract and CTX tables. Each owner retains the exact Phase 1 bundle it handed to the writer, and its finish hashes the 2638-byte registration transcript (that bundle followed by the decoded response fields) with the shared BLAKE2b oracle before running the unchanged native owner at the completed binding `PqxdhTranscriptAd.completedOf control digest`, exactly where the Rust Beacon hashes (`registration.rs:320-397`). Since the registration-retry change this finish is the single-shot finish of a response that passed the pre-verification checks: the Rust now rejects every response that fails before the pinned Server signature verifies and keeps the pending owner, which `PqxdhRegistrationScheduleAttempt.ownerAttempt` models on top of `ownerFinish`. The Server builds through `PqxdhServerAuthNative.nativeBuild`, which hashes its own transcript the same way. The root slice and CTX ROM are inherited idealizations; this module supplies no cryptographic soundness or applied-pi compiler theorem. -/

open OracleComp OracleSpec CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core PqxdhRefinement
set_option autoImplicit false
namespace BeaconcryptCore.Computational.PqxdhRegistrationSchedule
open PqxdhJointIdentity PqxdhJointGapDh PqxdhServerAuthExperiment PqxdhServerAuthNative
open PqxdhBeaconPhase2Preparation (Word32)
variable {ι : Type} {baseSpec : OracleSpec ι} {KemSK Reader Response : Type}

/-- Private keys occur only in the original native fields. Finishing or aborting drops the original prekey, one-time and KEM fields; this registry keeps no auxiliary copy. -/
abbrev Owner (KemSK : Type) := RawCtxBeaconLifecycle.State IdentitySeed ScalarBytes
  (PqxdhKemIndCca.MlKem768PublicKey × KemSK)

/-- Both complete primitive caches and the complete Server remain one shared state across all owners. The unused Beacon coordinate of the existing native Server interpreter is private bookkeeping only. -/
structure State (KemSK : Type) where
  shared : NativeState KemSK
  owners : List (Owner KemSK)
  /-- The Phase 1 bundle each owner last handed to `codec.write1` with a successful write (the Rust Beacon keeps these Init buffers for its transcript hash, `beacon.rs:306-334`); `none` before. -/
  inits : Nat → Option PqxdhEd25519EufCma.Phase1Candidate

abbrev Game (KemSK : Type) := StateT (State KemSK) ProbComp

/-- Lift an actual complete native source operation without copying or resetting either primitive cache. -/
def onShared {Result : Type} (work : NativeGame KemSK Result) : Game KemSK Result := fun state =>
  (fun result => (result.1, { state with shared := result.2 })) <$> work state.shared

/-- All actual callback work survives this lift under an arbitrary full result/state continuation. -/
theorem shared_continuation {Result Next : Type} (work : NativeGame KemSK Result)
    (state : State KemSK) (next : Result × State KemSK → ProbComp Next) :
    (onShared work state >>= next) =
      (work state.shared >>= fun result => next (result.1, { state with shared := result.2 })) := by
  simp only [onShared, bind_map_left]

/-- Complete native preparation with actual identity, scalar and KEM fields, and the same primitive/codec contracts as the existing native interpreter. -/
noncomputable def preparation (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) :
    QueryImpl (PqxdhBeaconPhase2Preparation.Spec IdentitySeed ScalarBytes
      (PqxdhKemIndCca.MlKem768PublicKey × KemSK) IdentitySeed Response) ProbComp
  | .decode raw => pure (codec.read2 raw)
  | .ciphertext response => pure (codec.ciphertext response)
  | .ephemeral response => pure (codec.ephemeral response)
  | .serverIdentity response => pure (codec.serverIdentity response)
  | .publicConversion server => pure ((setup.source.crypto.xpkConv (absBytes server)).bind toWord32)
  | .privateConversion seed => pure (some seed)
  | .decapsulate ciphertext keys => simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl)
      (Option.map PqxdhRootTableInitialization.rootArray <$>
        setup.kem.decaps keys.2 (PqxdhPhase2InputBytes.ciphertext ciphertext))
  | .dhPair scalar point => pure ((sourceScalarDh setup.source.crypto scalar
      (PqxdhPhase2GapDhSource.peer point)).map PqxdhRootTableInitialization.rootArray)
  | .dhIdentity seed point => pure ((setup.joint.staticDh seed
      (PqxdhPhase2GapDhSource.peer point)).map PqxdhRootTableInitialization.rootArray)
  | .assignedId response => pure (codec.assignedId response)
  | .eraseShared _ => pure ()

/-- Root, initializer and receive callbacks reuse the original full source tail. The same shared tables are visible to every owner and public primitive query. -/
noncomputable def callbacks (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) :
    QueryImpl (PqxdhBeaconPhase2Publication.NativeSpec IdentitySeed ScalarBytes
      (PqxdhKemIndCca.MlKem768PublicKey × KemSK) IdentitySeed Response) (NativeGame KemSK)
  | .inl query => nativeCoins (preparation setup codec query)
  | .inr query => sourceBeaconTail setup codec query

/-- One owner's finish on the shared native state. An InitSent owner with its retained Phase 1 bundle and a decodable response hashes the transcript of that bundle and the response's four fields on the shared BLAKE2b cache (the Rust Beacon hashes right after decoding and before agreement, `registration.rs:320-397`), then runs the literal complete native owner at `completedOf control digest`. An undecodable response (or, unreachably, a missing bundle) aborts before hashing, which was the Rust behaviour before the registration-retry change; the Rust now rejects such a response and keeps the owner pending (`PqxdhRegistrationScheduleAttempt.ownerAttempt`, which calls `ownerFinish` only for a decodable response whose digest passed the verification gate, so this abort branch is unreachable from it). A non-InitSent owner answers nothing and is unchanged, which is the native owner's own outcome there (`terminal_native`). -/
noncomputable def ownerFinish (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes) (owner : Owner KemSK) :
    NativeGame KemSK (Option Pqxdh.Bytes × Owner KemSK) :=
  match owner.beacon.phase with
  | .initSent control _ _ _ =>
    match retained, responseOf codec raw with
    | some init, some response => do
        let digest ← nativeHash (PqxdhTranscriptAd.transcript (PqxdhTranscriptAd.initOf init) response)
        simulateQ (callbacks setup codec)
          (PqxdhBeaconPhase2Publication.nativeOwner (completedBinding := PqxdhTranscriptAd.completedOf control digest)
            codec.frameRead raw owner)
    | _, _ => pure (none, PqxdhBeaconPhase2Preparation.abort control owner)
  | _ => pure (none, owner)

/-- Public slot lookup rejects a missing owner before all preparation and receive callbacks. A present slot executes the owner's hashed finish (`ownerFinish`) with its retained Phase 1 bundle and reinstalls only its returned owner. -/
noncomputable def finish (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (raw : Pqxdh.Bytes) : Game KemSK (Option Pqxdh.Bytes) := do
  let state ← get
  match state.owners[index]? with
  | none => pure none
  | some owner => do
      let result ← onShared (ownerFinish setup codec (state.inits index) raw owner)
      modify fun current => { current with owners := current.owners.set index result.2 }
      pure result.1

/-- Public projections read the source owner currently selected for Phase 1. The address is used only to route its three private signing requests. -/
def projection (setup : Setup baseSpec KemSK) (index : Nat) :
    PqxdhLivePhase1Bundle.Public IdentitySeed ScalarBytes
      (PqxdhKemIndCca.MlKem768PublicKey × KemSK) where
  index _ := index
  identity seed := (setup.joint.publicKeys seed).ed25519
  dh scalar := setup.dh.publicKey scalar
  kem keys := keys.1

/-- The one-time generator is called by the source bundle exactly when its current phase requests it. Inactive and retained-coin branches do not draw unused randomness. -/
def bundleCallbacks (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (seed : IdentitySeed) : QueryImpl (PqxdhLivePhase1Bundle.Spec ScalarBytes) ProbComp
  | .inl () => some <$> sampleScalar
  | .inr (.inl (.inl coin)) => (unifSpec.query coin : ProbComp _)
  | .inr (.inl (.inr .create)) => pure none
  | .inr (.inl (.inr (.service _ (.sign message)))) => pure (some (setup.joint.sign seed message))
  | .inr (.inl (.inr (.service _ (.staticDh _)))) => pure none
  | .inr (.inl (.inr (.reveal _))) => pure none
  | .inr (.inr bundle) => pure (codec.write1 bundle)

/-- `bundleCallbacks` with the bundle handed to the writer retained exactly when the write succeeds; every other callback is unchanged (`bundleLog_fst`). -/
def bundleLogCallbacks (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (seed : IdentitySeed) :
    QueryImpl (PqxdhLivePhase1Bundle.Spec ScalarBytes)
      (StateT (Option PqxdhEd25519EufCma.Phase1Candidate) ProbComp)
  | .inl query => StateT.lift (bundleCallbacks setup codec seed (.inl query))
  | .inr (.inl query) => StateT.lift (bundleCallbacks setup codec seed (.inr (.inl query)))
  | .inr (.inr bundle) => fun logged =>
      pure (codec.write1 bundle, if (codec.write1 bundle).isSome then some bundle else logged)

/-- Native bundle generation and all three signatures precede optional publication; the exact returned complete owner is retained even on failure. A successfully written bundle is retained for the owner's transcript hash. -/
def bundle (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) : Game KemSK (Option Pqxdh.Bytes) := do
  let state ← get
  match state.owners[index]? with
  | none => pure none
  | some owner => do
      let result ← StateT.lift ((simulateQ (bundleLogCallbacks setup codec owner.beacon.identity)
        (PqxdhLivePhase1Bundle.bundle (projection setup index) owner)).run (state.inits index))
      modify fun current =>
        { current with owners := current.owners.set index result.1.2, inits := Function.update current.inits index result.2 }
      pure result.1.1

/-- The post-admission constructor body draws identity, prekey and KEM in production order at this schedule position. This typed-pin operation does not establish the preceding runtime/public-key parser admission. Phase-1 one-time material is drawn only by a later bundle call. -/
noncomputable def create (setup : Setup baseSpec KemSK) (pin : Word32) (keyId : Std.U64) :
    Game KemSK Nat := do
  let identity ← StateT.lift sampleSeed
  let prekey ← StateT.lift sampleScalar
  let keys ← StateT.lift (simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen)
  let state ← get
  let owner : Owner KemSK := ⟨⟨identity, keyId, pin, .fresh ⟨⟨pin, keyId⟩⟩ prekey keys⟩, 0⟩
  set { state with owners := state.owners ++ [owner] }
  pure state.owners.length

/-- The old Server analysis interface carries a prekey coordinate used only by its descriptors. Actual Server preparation and the native root address do not obtain a Beacon secret from this fixed coordinate. -/
def observationScalar : ScalarBytes := List.Vector.replicate 32 0

inductive Request where
  | create (pin : Word32) (keyId : Std.U64)
  | bundle (owner : Nat)
  | accept (raw : Pqxdh.Bytes)
  | build (session : Nat) (payload : Option Pqxdh.Bytes)
  | finish (owner : Nat) (raw : Pqxdh.Bytes)
  | hmac (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes)
  | hash (bytes : Pqxdh.Bytes)
  | reveal (keyId : Std.U64)

abbrev QuerySpec : OracleSpec Request
  | .create _ _ => Nat
  | .bundle _ => Option Pqxdh.Bytes
  | .accept _ => Option Nat
  | .build _ _ => Option PqxdhServerRegistrationPublication.Response
  | .finish _ _ => Option Pqxdh.Bytes
  | .hmac _ _ => PqxdhSecretInputKdf.HmacBlock
  | .hash _ => CtxRomAuth.CtxDigest
  | .reveal _ => Option ratchet.concrete.ConcreteRatchetKernel

abbrev Spec := unifSpec + QuerySpec

/-- One shared native Server, any number of dynamically addressed Beacons, arbitrary raw inputs and public primitive queries. No admission branch consults a protocol-origin annotation. -/
noncomputable def handler (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (serverSeed : IdentitySeed) : QueryImpl Spec (Game KemSK)
  | .inl coin => StateT.lift (unifSpec.query coin : ProbComp _)
  | .inr (.create pin keyId) => create setup pin keyId
  | .inr (.bundle index) => bundle setup codec index
  | .inr (.accept raw) => onShared (nativeAccept setup codec checks serverSeed observationScalar raw)
  | .inr (.build index payload) => onShared (nativeBuild setup codec checks index payload)
  | .inr (.finish index raw) => finish setup codec index raw
  | .inr (.hmac key message) => onShared (nativeHmac setup serverSeed observationScalar key message)
  | .inr (.hash bytes) => onShared (nativeHash bytes)
  | .inr (.reveal keyId) => onShared (localState fun state => (revealKernel keyId state, state))

/-- A single callback may update actual primitive caches but never publishes a role or changes consumed IDs, moved tokens, counters, or another owner. -/
theorem callback_fields (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (query : (PqxdhBeaconPhase2Publication.NativeSpec IdentitySeed ScalarBytes
      (PqxdhKemIndCca.MlKem768PublicKey × KemSK) IdentitySeed Response).Domain)
    (state : NativeState KemSK)
    (result : (PqxdhBeaconPhase2Publication.NativeSpec IdentitySeed ScalarBytes
      (PqxdhKemIndCca.MlKem768PublicKey × KemSK) IdentitySeed Response).Range query × NativeState KemSK)
    (supported : result ∈ support ((callbacks setup codec query).run state)) :
    result.2.2 = { state.2 with ctx := result.2.2.ctx } := by
  rcases query with query | query
  · simp only [callbacks, nativeCoins, StateT.run, support_map, Set.mem_image] at supported
    obtain ⟨value, _, rfl⟩ := supported
    rfl
  · rcases query with query | (input | request | response)
    all_goals simp only [callbacks, sourceBeaconTail, PqxdhPhase2DhRootConsumer.withRoot,
      nativeCtx, sourceRoot, StateT.run, support_map, Set.mem_image] at supported
    all_goals obtain ⟨value, _, rfl⟩ := supported
    all_goals rfl

/-- An entire native owner callback program preserves every shared protocol field. It may still perform all its original generation, decapsulation, KDF, hash and AEAD work. -/
theorem program_fields {Result : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (program : OracleComp (PqxdhBeaconPhase2Publication.NativeSpec IdentitySeed ScalarBytes
      (PqxdhKemIndCca.MlKem768PublicKey × KemSK) IdentitySeed Response) Result)
    (state : NativeState KemSK) (result : Result × NativeState KemSK)
    (supported : result ∈ support ((simulateQ (callbacks setup codec) program).run state)) :
    result.2.2 = { state.2 with ctx := result.2.2.ctx } := by
  apply run_rel (callbacks setup codec)
    (fun before after => after.2 = { before.2 with ctx := after.2.ctx })
    (fun _ => rfl) _ (callback_fields setup codec) program state result supported
  intro before middle after left right
  rw [right, left]

theorem onShared_run {Result : Type} (work : NativeGame KemSK Result) (state : State KemSK) :
    (onShared work).run state =
      (fun result => (result.1, { state with shared := result.2 })) <$> work state.shared := rfl

/-- Exact complete finish equation: a present owner runs its hashed finish once with its retained Phase 1 bundle, then publishes precisely its returned owner and both complete shared caches. -/
theorem finish_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) :
    finish setup codec index raw state =
      (fun result => (result.1.1,
        ({ state with shared := result.2, owners := state.owners.set index result.1.2 } : State KemSK))) <$>
      (ownerFinish setup codec (state.inits index) raw owner).run state.shared := by
  change (finish setup codec index raw).run state = _
  simp only [finish, StateT.run_bind, StateT.run_get, pure_bind, found, onShared_run,
    StateT.run_map, StateT.run_modify, map_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- The hashed branch of `ownerFinish`: the transcript query on the shared cache, then the literal native owner at the completed binding of the returned digest. -/
theorem ownerFinish_hashed (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (init : PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes) (owner : Owner KemSK)
    (control : pqxdh.BeaconInitSent) (prekey oneTime : ScalarBytes)
    (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (response : Pqxdh.SessionTranscript.ResponseFields) (decoded : responseOf codec raw = some response) :
    ownerFinish setup codec (some init) raw owner = (do
      let digest ← nativeHash (PqxdhTranscriptAd.transcript (PqxdhTranscriptAd.initOf init) response)
      simulateQ (callbacks setup codec)
        (PqxdhBeaconPhase2Publication.nativeOwner (completedBinding := PqxdhTranscriptAd.completedOf control digest)
          codec.frameRead raw owner)) := by
  simp only [ownerFinish, active, decoded]

/-- Without a decodable response (or a retained bundle) the single-shot finish of an InitSent owner aborts before any callback or hash; the retried finish instead rejects such a response with the owner unchanged (`PqxdhRegistrationScheduleAttempt.ownerAttempt_outcome`). -/
theorem ownerFinish_unhashed (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes) (owner : Owner KemSK)
    (control : pqxdh.BeaconInitSent) (prekey oneTime : ScalarBytes)
    (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (unhashed : retained = none ∨ responseOf codec raw = none) :
    ownerFinish setup codec retained raw owner = pure (none, PqxdhBeaconPhase2Preparation.abort control owner) := by
  rcases unhashed with missing | undecodable
  · subst missing
    simp only [ownerFinish, active]
  · cases retained <;> simp only [ownerFinish, active, undecodable]

/-- An absent owner is an ordinary counted API rejection and performs no hidden preparation work. -/
theorem finish_missing (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK)
    (missing : state.owners[index]? = none) :
    (finish setup codec index raw).run state = pure (none, state) := by
  simp only [finish, StateT.run_bind, StateT.run_get, pure_bind, missing, StateT.run_pure]

/-- Successful or aborted registration is terminal for this owner's bundle/finish capabilities. Established record operations remain outside this registration scheduler. -/
def Terminal (owner : Owner KemSK) : Prop :=
  match owner.beacon.phase with
  | .established _ _ _ | .aborted _ => True
  | _ => False

/-- The original finish operation always installs one of its two actual terminal phases. -/
theorem finish_terminal (control : pqxdh.BeaconInitSent) (owner : Owner KemSK)
    (staged : Option PqxdhBeaconPhase2Publication.Staged) :
    Terminal (PqxdhBeaconPhase2Publication.finish control owner staged).2 := by
  cases staged <;> simp [PqxdhBeaconPhase2Publication.finish, PqxdhBeaconPhase2Publication.publish,
    PqxdhBeaconPhase2Preparation.abort, Terminal]
  split_ifs <;> trivial

/-- A terminal owner rejects every later registration finish as a pure source operation, before any primitive, parser or writer callback, for every completed binding. -/
theorem terminal_native (completedBinding : beaconcrypt_core.session.CompletedRegistrationBinding)
    (decode : RawCtxReceive.FrameDecoder) (raw : Pqxdh.Bytes)
    (owner : Owner KemSK) (terminal : Terminal owner) :
    PqxdhBeaconPhase2Publication.nativeOwner (completedBinding := completedBinding) (X := IdentitySeed)
      (Response := Response) decode raw owner = pure (none, owner) := by
  cases phase : owner.beacon.phase <;>
    simp_all [Terminal, PqxdhBeaconPhase2Publication.nativeOwner,
      PqxdhBeaconPhase2Publication.owner]

/-- A terminal owner's hashed finish is the same pure rejection: no hash, no callback. -/
theorem terminal_owner (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate) (raw : Pqxdh.Bytes)
    (owner : Owner KemSK) (terminal : Terminal owner) :
    ownerFinish setup codec retained raw owner = pure (none, owner) := by
  cases phase : owner.beacon.phase <;> simp_all [Terminal, ownerFinish]

/-- A completed or aborted source owner cannot publish another bundle or draw/sign replacement material through the registration API. -/
theorem terminal_bundle (setup : Setup baseSpec KemSK) (index : Nat)
    (owner : Owner KemSK) (terminal : Terminal owner) :
    PqxdhLivePhase1Bundle.bundle (projection setup index) owner = pure (none, owner) := by
  cases phase : owner.beacon.phase <;> simp_all [Terminal, PqxdhLivePhase1Bundle.bundle]

/-- A later finish at a terminal public slot retains the exact entire registry and both shared caches, not merely the owner's terminal phase. -/
theorem terminal_finish (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner) :
    finish setup codec index raw state = pure (none, state) := by
  rw [finish_source setup codec index raw state owner found,
    terminal_owner setup codec (state.inits index) raw owner terminal]
  simp only [StateT.run_pure, map_pure]
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  rw [← atIndex, List.set_getElem_self bound]

/-- Every supported active source attempt ends in its actual established or aborted owner, regardless of raw input, primitive replies, or writer outcome. This assertion does not apply to a call before InitSent. -/
theorem native_attempt_terminal (completedBinding : beaconcrypt_core.session.CompletedRegistrationBinding)
    (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (raw : Pqxdh.Bytes) (owner : Owner KemSK) (control : pqxdh.BeaconInitSent)
    (prekey oneTime : ScalarBytes) (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (state : NativeState KemSK) (result : (Option Pqxdh.Bytes × Owner KemSK) × NativeState KemSK)
    (supported : result ∈ support ((simulateQ (callbacks setup codec)
      (PqxdhBeaconPhase2Publication.nativeOwner (completedBinding := completedBinding) codec.frameRead raw owner)).run state)) :
    Terminal result.1.2 := by
  rcases result with ⟨⟨reply, next⟩, final⟩
  cases reply with
  | some plaintext =>
      obtain ⟨staged, _, _, published⟩ := PqxdhBeaconPhase2Publication.native_success (completedBinding := completedBinding)
        (callbacks setup codec) codec.frameRead raw plaintext owner next state final supported
      exact (congrArg (fun value => Terminal value.2) published).mp (by trivial)
  | none =>
      have aborted : next = PqxdhBeaconPhase2Preparation.abort control owner := by
        simpa only [active] using PqxdhBeaconPhase2Publication.native_failure (completedBinding := completedBinding)
          (callbacks setup codec) codec.frameRead raw owner next state final supported
      simp only [aborted, PqxdhBeaconPhase2Preparation.abort, Terminal]

/-- Every supported single-shot finish of an active owner ends in its actual established or aborted owner, including the undecodable abort before hashing. For retried responses, a rejected attempt keeps the owner pending instead (`PqxdhRegistrationScheduleAttempt.ownerAttempt_outcome`). -/
theorem owner_attempt_terminal (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (retained : Option PqxdhEd25519EufCma.Phase1Candidate)
    (raw : Pqxdh.Bytes) (owner : Owner KemSK) (control : pqxdh.BeaconInitSent)
    (prekey oneTime : ScalarBytes) (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (state : NativeState KemSK) (result : (Option Pqxdh.Bytes × Owner KemSK) × NativeState KemSK)
    (supported : result ∈ support ((ownerFinish setup codec retained raw owner).run state)) :
    Terminal result.1.2 := by
  cases retained with
  | none =>
      rw [ownerFinish_unhashed setup codec none raw owner control prekey oneTime kem active (Or.inl rfl)] at supported
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
      subst supported
      simp only [PqxdhBeaconPhase2Preparation.abort, Terminal]
  | some init =>
      cases decoded : responseOf codec raw with
      | none =>
          rw [ownerFinish_unhashed setup codec (some init) raw owner control prekey oneTime kem active
            (Or.inr decoded)] at supported
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
          subst supported
          simp only [PqxdhBeaconPhase2Preparation.abort, Terminal]
      | some response =>
          rw [ownerFinish_hashed setup codec init raw owner control prekey oneTime kem active response decoded]
            at supported
          simp only [StateT.run_bind, mem_support_bind_iff] at supported
          obtain ⟨hashed, _, reached⟩ := supported
          exact native_attempt_terminal _ setup codec raw owner control prekey oneTime kem active hashed.2 result reached

/-- An active public single-shot finish reinstalls the same reached terminal owner at its stable numeric address, including every rejection outcome. Since the registration-retry change this holds for the finish of a verified response; for retried responses an undecodable or unverified response leaves the owner pending and only acceptance or a post-verification failure closes it (`PqxdhRegistrationScheduleAttempt.attempt_closes`). -/
theorem finish_closes (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (raw : Pqxdh.Bytes) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) (control : pqxdh.BeaconInitSent)
    (prekey oneTime : ScalarBytes) (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (result : Option Pqxdh.Bytes × State KemSK)
    (supported : result ∈ support (finish setup codec index raw state)) :
    ∃ closed, result.2.owners[index]? = some closed ∧ Terminal closed := by
  rw [finish_source setup codec index raw state owner found] at supported
  simp only [support_map, Set.mem_image] at supported
  obtain ⟨reached, reach, rfl⟩ := supported
  refine ⟨reached.1.2, ?_, owner_attempt_terminal setup codec (state.inits index) raw owner control prekey oneTime kem
    active state.shared reached reach⟩
  simp only [List.getElem?_set_self', found]
  rfl

/-- Every bundle call uses the current source owner and preserves the shared Server and primitive caches. Its complete optional native reply determines the only replaced owner. -/
theorem bundle_source (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) :
    bundle setup codec index state =
      (fun result => (result.1.1,
        { state with owners := state.owners.set index result.1.2, inits := Function.update state.inits index result.2 })) <$>
      (simulateQ (bundleLogCallbacks setup codec owner.beacon.identity)
        (PqxdhLivePhase1Bundle.bundle (projection setup index) owner)).run (state.inits index) := by
  change (bundle setup codec index).run state = _
  simp only [bundle, StateT.run_bind, StateT.run_get, pure_bind, found, StateT.run_lift,
    StateT.run_map, StateT.run_modify, map_pure, bind_pure_comp, Functor.map_map]

/-- The logged bundle run has the original bundle run as its first component. -/
theorem bundleLog_fst (setup : Setup baseSpec KemSK) (codec : Codec Reader Response) (seed : IdentitySeed)
    {α : Type} (work : OracleComp (PqxdhLivePhase1Bundle.Spec ScalarBytes) α)
    (logged : Option PqxdhEd25519EufCma.Phase1Candidate) :
    Prod.fst <$> (simulateQ (bundleLogCallbacks setup codec seed) work).run logged =
      simulateQ (bundleCallbacks setup codec seed) work := by
  induction work using OracleComp.inductionOn generalizing logged with
  | pure value => simp
  | query_bind query next ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        StateT.run_bind, map_bind]
      have step : Prod.fst <$> (bundleLogCallbacks setup codec seed query).run logged =
          bundleCallbacks setup codec seed query := by
        rcases query with query | query | bundle
        · simp [bundleLogCallbacks, StateT.run_lift]
        · simp [bundleLogCallbacks, StateT.run_lift]
        · simp only [bundleLogCallbacks, StateT.run, map_pure, bundleCallbacks]
      rw [← step, bind_map_left]
      exact bind_congr fun result => ih result.1 result.2

/-- A terminal public owner slot cannot run a later Phase-1 generator, signature, or writer callback; its entire shared state and registry are retained. -/
theorem terminal_bundle_call (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (index : Nat) (state : State KemSK) (owner : Owner KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner) :
    bundle setup codec index state = pure (none, state) := by
  rw [bundle_source setup codec index state owner found, terminal_bundle setup index owner terminal]
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp found
  simp only [simulateQ_pure, StateT.run_pure, map_pure, ← atIndex, List.set_getElem_self bound,
    Function.update_eq_self]

/-- The full post-admission constructor runs identity, prekey and KEM generation in that order, then appends the actual fresh owner. The complete prior state and every generator reply remain in the result. -/
theorem create_source (setup : Setup baseSpec KemSK) (pin : Word32) (keyId : Std.U64)
    (state : State KemSK) :
    create setup pin keyId state = (do
      let identity ← sampleSeed
      let prekey ← sampleScalar
      let keys ← simulateQ (PqxdhInitializerSecrecy.kemAmbientImpl setup.baseImpl) setup.kem.keygen
      let owner : Owner KemSK := ⟨⟨identity, keyId, pin, .fresh ⟨⟨pin, keyId⟩⟩ prekey keys⟩, 0⟩
      pure (state.owners.length, { state with owners := state.owners ++ [owner] })) := by
  change (create setup pin keyId).run state = _
  simp only [create, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_map,
    StateT.run_set, bind_pure_comp, bind_map_left, map_pure, Functor.map_map]

/-- Every registration capability preserves an already terminal owner at its exact original numeric slot. Shared caches and other owners may still change through their actual source operations. -/
theorem handler_terminal (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (serverSeed : IdentitySeed) (query : Spec.Domain)
    (index : Nat) (owner : Owner KemSK) (state : State KemSK)
    (result : Spec.Range query × State KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner)
    (supported : result ∈ support ((handler setup codec checks serverSeed query).run state)) :
    result.2.owners[index]? = some owner := by
  cases query with
  | inl coin =>
      simp only [handler, StateT.run_lift, bind_pure_comp, support_map, Set.mem_image] at supported
      obtain ⟨reached, _, rfl⟩ := supported
      exact found
  | inr request =>
      cases request with
      | finish selected raw =>
          by_cases same : selected = index
          · simp only [handler, StateT.run, same, terminal_finish setup codec index raw state owner found terminal,
              support_pure, Set.mem_singleton_iff] at supported
            simpa only [supported] using found
          · cases selectedFound : state.owners[selected]? with
            | none =>
                simp only [handler, finish_missing setup codec selected raw state selectedFound,
                  support_pure, Set.mem_singleton_iff] at supported
                simpa only [supported] using found
            | some selectedOwner =>
                simp only [handler, StateT.run, finish_source setup codec selected raw state selectedOwner selectedFound,
                  support_map, Set.mem_image] at supported
                obtain ⟨reached, _, rfl⟩ := supported
                simpa only [List.getElem?_set_ne same] using found
      | bundle selected =>
          by_cases same : selected = index
          · simp only [handler, StateT.run, same, terminal_bundle_call setup codec index state owner found terminal,
              support_pure, Set.mem_singleton_iff] at supported
            simpa only [supported] using found
          · cases selectedFound : state.owners[selected]? with
            | none =>
                simp only [handler, bundle, StateT.run_bind, StateT.run_get, pure_bind, selectedFound,
                  StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
                simpa only [supported] using found
            | some selectedOwner =>
                simp only [handler, StateT.run, bundle_source setup codec selected state selectedOwner selectedFound,
                  support_map, Set.mem_image] at supported
                obtain ⟨reached, _, rfl⟩ := supported
                simpa only [List.getElem?_set_ne same] using found
      | create pin keyId =>
          simp only [handler, StateT.run, create_source, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at supported
          obtain ⟨identity, _, prekey, _, keys, _, rfl⟩ := supported
          simpa only [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1] using found
      | _ =>
          simp only [handler, onShared_run, support_map, Set.mem_image] at supported
          obtain ⟨reached, _, rfl⟩ := supported
          exact found

/-- Every finite adaptive continuation of the complete registration API retains a terminal owner at its original numeric slot, including arbitrary generation and registration interleavings. -/
theorem program_terminal {Result : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (serverSeed : IdentitySeed) (program : OracleComp Spec Result)
    (index : Nat) (owner : Owner KemSK) (state : State KemSK) (result : Result × State KemSK)
    (found : state.owners[index]? = some owner) (terminal : Terminal owner)
    (supported : result ∈ support ((simulateQ (handler setup codec checks serverSeed) program).run state)) :
    result.2.owners[index]? = some owner := by
  exact run_rel (handler setup codec checks serverSeed)
    (fun before after => before.owners[index]? = some owner → after.owners[index]? = some owner)
    (fun _ present => present) (fun _ _ _ first second present => second (first present))
    (fun query before reached member present =>
      handler_terminal setup codec checks serverSeed query index owner before reached present terminal member)
    program state result supported found

/-- After any active single-shot finish, every later adaptive registration continuation leaves both finish and Phase-1 bundle as exact pure rejections for that owner. This includes the first finish's rejection paths and retains the complete final shared state. Since the registration-retry change this is the statement after a verified response; for retried responses the restatement is `PqxdhRegistrationScheduleAttempt.attempt_no_retry` (after an attempt that closed the owner), and rejected attempts before verification keep the owner pending. -/
theorem no_retry {Result : Type} (setup : Setup baseSpec KemSK) (codec : Codec Reader Response)
    (checks : Checks) (serverSeed : IdentitySeed) (index : Nat) (raw retry : Pqxdh.Bytes)
    (state : State KemSK) (owner : Owner KemSK) (found : state.owners[index]? = some owner)
    (control : pqxdh.BeaconInitSent) (prekey oneTime : ScalarBytes)
    (kem : PqxdhKemIndCca.MlKem768PublicKey × KemSK)
    (active : owner.beacon.phase = .initSent control prekey oneTime kem)
    (first : Option Pqxdh.Bytes × State KemSK)
    (attempted : first ∈ support (finish setup codec index raw state))
    (program : OracleComp Spec Result) (last : Result × State KemSK)
    (continued : last ∈ support ((simulateQ (handler setup codec checks serverSeed) program).run first.2)) :
    finish setup codec index retry last.2 = pure (none, last.2) ∧
      bundle setup codec index last.2 = pure (none, last.2) := by
  obtain ⟨closed, present, terminal⟩ := finish_closes setup codec index raw state owner found
    control prekey oneTime kem active first attempted
  have retained := program_terminal setup codec checks serverSeed program index closed first.2 last
    present terminal continued
  exact ⟨terminal_finish setup codec index retry last.2 closed retained terminal,
    terminal_bundle_call setup codec index last.2 closed retained terminal⟩

end BeaconcryptCore.Computational.PqxdhRegistrationSchedule

/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.shared_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.shared_continuation
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.callback_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.callback_fields
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.program_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.program_fields
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.onShared_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.onShared_run
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_source
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_missing
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_terminal
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_native
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_bundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_bundle
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_finish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_finish
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.native_attempt_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.native_attempt_terminal
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_closes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.finish_closes
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.bundle_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.bundle_source
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_bundle_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_bundle_call
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.create_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.create_source
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.handler_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.handler_terminal
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.program_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.program_terminal
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.no_retry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.no_retry
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.ownerFinish_hashed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.ownerFinish_hashed
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.ownerFinish_unhashed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.ownerFinish_unhashed
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.terminal_owner
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.owner_attempt_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.owner_attempt_terminal
/-- info: 'BeaconcryptCore.Computational.PqxdhRegistrationSchedule.bundleLog_fst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.PqxdhRegistrationSchedule.bundleLog_fst
