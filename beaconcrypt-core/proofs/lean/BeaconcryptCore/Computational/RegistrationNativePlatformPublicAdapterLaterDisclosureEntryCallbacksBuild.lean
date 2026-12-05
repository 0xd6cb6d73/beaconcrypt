-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo
import BeaconcryptCore.Computational.RegistrationNativePlatformPrivateKdfState
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalKemInterface
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent
/-! Executable entry-valued Server Build callback of the later-disclosure entry layer and its exact source equation.

The entry Build reuses the actual monad-generic one-use root-reference frontend `RootReferenceFrontend.build` with the actual stored-pin read, `.peerPresent` occupancy capability, AD transcript hash through the shared World `.hash` cache (`RootReferenceFrontendSource.adHash`) and stateful peer reservation on the platform. Its completion service `entryService` reads the complete 108-byte entry stored at Accept (`EntryCallbacksState.lookup` on the entry table) for the reference the frontend has just taken, and runs the actual first record from that entry: the source's own two-KDF accounting (`PrivateKdfState.initialState`/`ratchetState`), the root-free bound continuation `BoundPublication.record` with the actual dynamic SourceSeal sealing, CTX commitment hash and writer, then signing, encoding, peer installation and the SDK control commit. The order of the current protocol is retained exactly: take (the handle is consumed on every later outcome), application gate, stored pin, completion lookup, preflight, occupancy, owned AD-hash resume, reservation only after a successful AD phase, first record and publication. The entry layer applies the same World uniform-accounting projection as the actual Current Server wrapper.

`build_source` shows that on every well-formed entry state the entry Build restores to the actual archival Current Build (`ArchivalKemInterface.localService` at `.build`, lifted to the complete restored Word state): same reply on every branch and the restored poststate. Its only premises are the entry invariant `WellFormed` and the naming equation `memo.roots = roots`; the entry service's default branch is unreachable on such states (`entryService_live`, `frontend_source`). `build_wellFormed` preserves the invariant, `build_consumed` shows that only the selected handle and the Server control change in the frontend, and `build_value_free` shows that Build issues no entry value request; `build_real` and `build_real_source` lift these statements to the entry oracle under the real entry service. The root map, the native root interpretation and root-valued tokens never occur in the executable Build. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild
open BeaconcryptCore.Refinement
open PqxdhSecretInputKdf (HmacSha512)
open PqxdhJointKdfGame (FixedHkdfSha512NoSaltSource)
open PqxdhServerAuthKeySchedule (Output fromRoot)
open PqxdhServerAuthExperiment (Setup Codec)
open RegistrationServerRootCompiler (Local)
open RegistrationNativePlatformPublicAdapterArchivalRootReference (Roots Server)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend (Service)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage (Reply)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State Entries lookup WellFormed)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo (EntrySpec realImpl)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}
variable {E ι Reader Response : Type} {base : OracleSpec ι}
section Generic
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- The actual first record and publication at a supplied complete entry. -/
noncomputable def entryFinish (coins : QueryImpl unifSpec m)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) (output : Output) :
    StateT (Local n) m (RustM (RegistrationWorldServerCompletion.Result (alloc.vec.Vec U8))) := do
  let record ← (fun before => (RegistrationNativePlatformBoundPublication.record sealing hash
      (RegistrationNativePlatformSourceBuild.write helper) initial output).run
      (RegistrationNativePlatformPrivateKdfState.ratchetState
        (RegistrationNativePlatformPrivateKdfState.initialState before)) :
      StateT (Local n) m (RustM RegistrationServerRecordExecutor.Result))
  RegistrationNativePlatformServerCompletion.continueResult record fun response => do
    let published ← RegistrationNativePlatformServerPublication.program
      (RegistrationNativePlatformServerCompletion.outgoing coins sign)
      (RegistrationNativePlatformSourceBuild.encode writer) response
    RegistrationNativePlatformServerCompletion.continueResult published
      (RegistrationNativePlatformServerCompletion.installWith (RegistrationNativePlatformServerCompletion.capability coins) control)

theorem entryFinish_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    RegistrationNativePlatformSourceBuild.finishSource coins setup codec sealing hash sign helper writer control
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial) =
      entryFinish coins sealing hash sign helper writer control initial
        (fromRoot setup.source (RegistrationBoundSource.rootValue (roots reference))) := by
  unfold RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformSourceCompletion.fromInitialSource
    entryFinish
  have role : (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial).pending =
      PqxdhInitialRatchetComplementarity.serverPending
        (PqxdhRootTableInitialization.rootArray (RegistrationBoundSource.rootValue (roots reference))) := by
    simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native,
      RegistrationBoundSource.root_value_array]
  have first : RegistrationNativePlatformSourceRecord.fromInitialWithHash
      (RegistrationNativePlatformServerCompletion.records coins setup codec) sealing hash
      (RegistrationNativePlatformSourceBuild.write helper)
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native roots reference initial) =
      (fun before => (RegistrationNativePlatformBoundPublication.record sealing hash
        (RegistrationNativePlatformSourceBuild.write helper) initial
        (fromRoot setup.source (RegistrationBoundSource.rootValue (roots reference)))).run
        (RegistrationNativePlatformPrivateKdfState.ratchetState
          (RegistrationNativePlatformPrivateKdfState.initialState before)) :
        StateT (Local n) m (RustM RegistrationServerRecordExecutor.Result)) := by
    funext before
    exact RegistrationNativePlatformPrivateKdfState.source coins setup codec sealing hash
      (RegistrationNativePlatformSourceBuild.write helper) _ _ role before
  rw [first]

/-- The entry-fed completion service. -/
noncomputable def entryService (coins : QueryImpl unifSpec m) (setup : Setup base KemSK)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (hmac : HmacSha512) (entries : Entries) :
    Service (StateT (Local n) m) (alloc.vec.Vec U8) := fun control reference initial =>
  match lookup setup.source hmac entries reference with
  | some output => entryFinish coins sealing hash sign helper writer control initial output
  | none => pure (.ok (.Err control))

/-- An entry service agrees with the private restored service at every reference whose entry is the image of its root. -/
theorem entryService_source (coins : QueryImpl unifSpec m) (setup : Setup base KemSK) (codec : Codec Reader Response)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (hmac : HmacSha512) (entries : Entries) (roots : Roots) (reference : RegistrationNativeSecretWord.Key)
    (found : lookup setup.source hmac entries reference =
      some (fromRoot setup.source (RegistrationBoundSource.rootValue (roots reference))))
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    entryService coins setup sealing hash sign helper writer hmac entries control reference initial =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service roots
        (RegistrationNativePlatformSourceBuild.finishSource coins setup codec sealing hash sign helper writer)
        control reference initial := by
  unfold entryService RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service
  rw [found, entryFinish_source coins setup codec sealing hash sign helper writer roots reference control initial]

omit [LawfulMonad m] in
/-- At every live reference of a well-formed entry state the entry service runs the entry continuation at the restored output; its default branch is unreachable there. -/
theorem entryService_live (coins : QueryImpl unifSpec m) (setup : Setup base KemSK)
    (sealing : record_effects.AeadSealRequest → StateT (Local n) m
      (RustM (core.option.Option (Slice U8 × Std.Array U8 16#usize))))
    (hash : commitment.CommitmentTranscript → StateT (Local n) m RegistrationNativePlatformCommitment.HashReply)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) m)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) m)
    (hmac : HmacSha512) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (ready : Server)
    (prior : WellFormed setup.source hmac memo before) (live : some ready ∈ before.front.sessions)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial) :
    entryService coins setup sealing hash sign helper writer hmac before.entries control ready.reference initial =
      entryFinish coins sealing hash sign helper writer control initial
        (fromRoot setup.source (RegistrationBoundSource.rootValue (memo.roots ready.reference))) := by
  unfold entryService
  rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.live_available setup.source hmac memo before
    ready prior live]

end Generic

section Frontend
variable {m : Type → Type} [Monad m] [LawfulMonad m] {Encoded : Type}

private theorem take_live (handle : Nat) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (ready : Server) (after : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (found : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before = (some ready, after)) :
    some ready ∈ before.sessions := by
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take at found
  split at found
  · cases found
  · cases found
  · rename_i chosen selected
    cases found
    exact List.mem_of_getElem? selected

private theorem complete_congr
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (left right : Service m Encoded)
    (ready : Server) (application : Slice U8) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (same : ∀ control initial, left control ready.reference initial = right control ready.reference initial) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present left ready application).run before =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present right ready application).run before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run]
  apply bind_congr
  intro response
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases response with
  | fail error | div => rfl
  | ok result =>
    cases result with
    | none => rfl
    | some chosenPin =>
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin
      cases next : pqxdh.server_next_key_id before.control with
      | fail error | div => rfl
      | ok allocation =>
        cases allocation with
        | Err error => rfl
        | Ok keyId =>
          simp only [bind_tc_ok]
          have made : (pure (.Ok ⟨before.control, chosenPin, ready, application, keyId⟩) : RustM (core.result.Result RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.Lookup pqxdh.ServerState)) = .ok (.Ok ⟨before.control, chosenPin, ready, application, keyId⟩) := rfl
          simp only [made]
          split
          · simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]
            apply bind_congr
            intro occupied
            unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
            split <;> try rfl
            simp only [StateT.run_bind]
            apply bind_congr
            intro hashed
            rcases hashed with ⟨hashed, afterHash⟩
            cases hashed with
            | fail error | div => rfl
            | ok value =>
              cases value with
              | Err error => rfl
              | Ok initial =>
                simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]
                apply bind_congr
                intro admitted
                cases admitted <;> simp [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished, same]
          · rfl

/-- The one-use frontend reaches its completion service only at the reference it has just taken from a live handle. -/
theorem build_congr
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (left right : Service m Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State)
    (same : ∀ ready, some ready ∈ before.sessions →
      ∀ control initial, left control ready.reference initial = right control ready.reference initial) :
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present left handle application).run before =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present right handle application).run before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases found : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk reply after =>
    cases reply with
    | none => rfl
    | some ready =>
      cases application with
      | none => rfl
      | some bytes =>
        exact complete_congr hash pin reserve present left right ready bytes after
          (same ready (take_live handle before ready after found))

private theorem map_apply {T A B : Type} (observe : A → B) (work : StateT T m A) (before : T) :
    (observe <$> work) before = Prod.map observe id <$> work before :=
  StateT.run_map observe work before

private theorem derive_lift
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pending : RegistrationBoundKeySchedule.PublicAd) :
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
        (fun request => StateT.lift (hash request)) pending =
      (StateT.lift (RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive hash pending) :
        StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State m _) := by
  funext before
  cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive,
    requested, map_apply, StateT.lift, bind_pure_comp, Functor.map_map, map_pure, Prod.map_def, id_eq]
  all_goals rfl

private theorem commit_frame (result : RustM (core.result.Result (peer.PublishedPeer Encoded) pqxdh.ServerState))
    (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (fun reply : Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State =>
      (reply.1, {before with control := reply.2.control}))
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result before) =
      RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit result before := by
  cases result with
  | fail error | div => rfl
  | ok outcome => cases outcome <;> rfl

private theorem complete_frame
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (ready : Server) (application : Slice U8) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (fun reply : Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State =>
      (reply.1, {before with control := reply.2.control})) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application).run before =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete hash pin reserve present service ready application).run before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete_run, map_bind]
  apply bind_congr
  intro response
  unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
  cases response with
  | fail error | div => simp only [StateT.run_pure, map_pure]
  | ok result =>
    cases result with
    | none => simp only [StateT.run_pure, map_pure]
    | some chosenPin =>
      dsimp only
      cases began : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin before.control chosenPin ready application with
      | fail error | div => simp only [StateT.run_pure, map_pure]
      | ok outcome =>
        cases outcome with
        | Err previous => simp only [StateT.run_pure, map_pure]
        | Ok lookup =>
          dsimp only
          split
          · simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp, map_bind]
            apply bind_congr
            intro occupied
            unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
            cases resumed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
            | fail error | div => simp only [StateT.run_pure, map_pure]
            | ok value =>
              cases value with
              | Err previous => simp only [StateT.run_pure, map_pure]
              | Ok pending =>
                dsimp only
                simp only [derive_lift, StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp, map_bind]
                apply bind_congr
                intro hashed
                cases hashed with
                | fail error | div => simp only [StateT.run_pure, map_pure]
                | ok derived =>
                  cases derived with
                  | Err previous => simp only [StateT.run_pure, map_pure]
                  | Ok initial =>
                    dsimp only
                    simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp, map_bind]
                    apply bind_congr
                    intro admitted
                    cases admitted with
                    | false => simp only [Bool.false_eq_true, ite_false, StateT.run_pure, map_pure]
                    | true =>
                      simp only [ite_true, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished,
                        StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp, map_bind]
                      apply bind_congr
                      intro published
                      change (fun reply : Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State =>
                        (reply.1, {before with control := reply.2.control})) <$>
                          (pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit published before) : m _) =
                        pure (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.commit published before)
                      rw [map_pure]
                      exact congrArg pure (commit_frame published before)
          · simp only [StateT.run_pure, map_pure]

/-- Build changes the frontend only by consuming the selected handle and committing a Server control. -/
theorem build_frame
    (hash : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.Hash m)
    (pin : session.ServerAuthenticationPin → m (RustM (core.option.Option session.ServerAuthenticationPin)))
    (reserve : m Bool) (present : U64 → m Bool) (service : Service m Encoded)
    (handle : Nat) (application : Option (Slice U8)) (before : RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State) :
    (fun reply : Reply Encoded × RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State =>
      (reply.1, {(RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before).2 with
        control := reply.2.control})) <$>
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application).run before =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build hash pin reserve present service handle application).run before := by
  rw [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run]
  cases found : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before with
  | mk reply after =>
    cases reply with
    | none => simp only [map_pure]
    | some ready =>
      cases application with
      | none => simp only [map_pure]
      | some bytes => exact complete_frame hash pin reserve present service ready bytes after

end Frontend

section Concrete
variable [primitive : AdapterSealPrimitive.Operations]

/-- The World uniform-accounting projection that the actual Current Server wrapper applies after every callback. -/
def maskWorld (world : Local n) : Local n :=
  { world with world := (RegistrationNativeKemWorldUniform.mask world.world.1, world.world.2) }

/-- The executable root-reference Build frontend over the entry table. -/
noncomputable def frontend (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (entries : Entries) (handle : Nat) (application : Option (Slice U8)) :
    StateT RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.State
      (StateT (Local n) (StateT P ProbComp)) (Reply (alloc.vec.Vec U8)) :=
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
    (StateT.lift reservePeer)
    (fun keyId => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent keyId))
    (entryService RegistrationNativePlatformMldsaProgram.coins setup
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
      sign helper writer hmac entries)
    handle application

/-- The executable entry Build on the root-free entry state. -/
noncomputable def buildLocal (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) :
    StateT (State n mlSource KemSK P) ProbComp (RustM (Option (U64 × alloc.vec.Vec U8))) := fun before =>
  (fun result => (result.1.1.1, { before with
      front := result.1.1.2
      world := maskWorld result.1.2
      platform := result.2
      inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight })) <$>
    (((frontend setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
      view failure allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac
      before.entries handle application).run before.front).run before.world).run before.platform

/-- The entry Build as a callback over the entry oracle; it issues no entry query. -/
noncomputable def build (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) :
    StateT (State n mlSource KemSK P) (OracleComp EntrySpec) (RustM (Option (U64 × alloc.vec.Vec U8))) := fun before =>
  OracleComp.liftComp ((buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac
    handle application).run before) EntrySpec

/-- The actual archival Current Build, lifted to the complete restored Word state. -/
noncomputable def sourceBuild (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    StateT (RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := mlSource) (KemSK := KemSK) (P := P)) ProbComp (RustM (Option (U64 × alloc.vec.Vec U8))) :=
  fun before => (fun result => (result.1, (result.2, before.2))) <$>
    (RegistrationNativePlatformPackedState.pack
      (RegistrationNativePlatformPublicAdapterArchivalKemInterface.localService setup wire route created credential view failure
        allocation reserveRegistration reservePeer reserveFrame erased helper writer (.build handle application))).run before.1

theorem sourceBuild_run (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterArchivalWordBeaconFreePrimitive.WordState
      (n := n) (source := mlSource) (KemSK := KemSK) (P := P)) :
    (sourceBuild setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer handle application).run before =
      (fun result => (result.1.1, ((RegistrationNativeKemServerState.mask { before.1.1 with server := result.1.2 }, result.2),
        before.2))) <$>
        ((RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup
          (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure
          allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer handle application).run
          before.1.1.server).run before.1.2 := by
  change (fun result => (result.1, (result.2, before.2))) <$>
      ((fun result => (result.1.1, (result.1.2, result.2))) <$>
        (((fun result => (result.1, RegistrationNativeKemServerState.mask { before.1.1 with server := result.2 })) <$>
          (RegistrationNativePlatformSourceSeal.build RegistrationNativePlatformMldsaProgram.coins setup
            (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure
            allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer handle
            application).run before.1.1.server).run before.1.2)) = _
  rw [StateT.run_map, Functor.map_map, Functor.map_map]

theorem buildLocal_run (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P) :
    (buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before =
      (fun result => (result.1.1.1, { before with
        front := result.1.1.2
        world := maskWorld result.1.2
        platform := result.2
        inFlight := (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight })) <$>
      (((frontend setup (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire))
        view failure allocation erased reservePeer (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac
        before.entries handle application).run before.front).run before.world).run before.platform := rfl

/-- On every well-formed entry state the entry frontend is the private restored frontend; its unreachable default is never reached. -/
theorem frontend_source (setup : Setup base KemSK) (codec : Codec Reader Response)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (before : State n mlSource KemSK P) (handle : Nat) (application : Option (Slice U8))
    (prior : WellFormed setup.source hmac memo before) :
    (frontend (n := n) setup codec view failure allocation erased reservePeer sign helper writer hmac before.entries handle
      application).run before.front =
      (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash RegistrationNativePlatformMldsaProgram.coins)
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
        (StateT.lift reservePeer)
        (fun keyId => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent keyId))
        (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.service memo.roots
          (RegistrationNativePlatformSourceBuild.finishSource RegistrationNativePlatformMldsaProgram.coins setup codec
            (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup codec view failure allocation)
            (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup codec erased)
            sign helper writer))
        handle application).run before.front := by
  apply build_congr
  intro ready live control initial
  exact entryService_source _ setup codec _ _ sign helper writer hmac before.entries memo.roots ready.reference
    (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.live_available setup.source hmac memo before
      ready prior live) control initial

/-- Exact Build source equation: the entry Build restores to the actual Current Build on the complete Word state. -/
theorem build_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (roots : Roots) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (before : State n mlSource KemSK P) (handle : Nat) (application : Option (Slice U8))
    (prior : WellFormed setup.source hmac memo before) (sync : memo.roots = roots) :
    Prod.map id (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore roots history) <$>
      (buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before =
      (sourceBuild setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame
        erased helper writer handle application).run
        (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore roots history before) := by
  subst sync
  rw [sourceBuild_run, buildLocal_run, frontend_source setup _ view failure allocation erased reservePeer _ helper writer hmac
    memo before handle application prior]
  dsimp only [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native]
  rw [← RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.native_build_source]
  rw [StateT.run_map, Functor.map_map, Functor.map_map]
  rfl

/-- Every reached Build result consumes exactly the selected handle; no other one-use reference changes, on every branch. -/
theorem build_consumed (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (supported : result ∈ support ((buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    (∃ control, result.2.front =
      { (RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front).2 with control := control }) ∧
      result.2.entries = before.entries ∧
      result.2.inFlight = (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take handle before).2.inFlight := by
  have framed := build_frame
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash (n := n) RegistrationNativePlatformMldsaProgram.coins)
    (RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.pin RegistrationNativePlatformMldsaProgram.coins)
    (StateT.lift reservePeer)
    (fun keyId => RegistrationNativePlatformServerCompletion.capability RegistrationNativePlatformMldsaProgram.coins (.peerPresent keyId))
    (entryService RegistrationNativePlatformMldsaProgram.coins setup
      (RegistrationNativePlatformSourceSeal.sealing RegistrationNativePlatformMldsaProgram.coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) view failure allocation)
      (RegistrationNativePlatformSourceSeal.hash RegistrationNativePlatformMldsaProgram.coins setup
        (RegistrationNativeWire.ledgerCodec (RegistrationNativePlatformOrdinaryExperiment.canonicalWire wire)) erased)
      (RegistrationNativeMldsa.owned mlSource credential) helper writer hmac before.entries)
    handle application before.front
  rw [buildLocal_run] at supported
  unfold frontend at supported
  rw [← framed, StateT.run_map, StateT.run_map, Functor.map_map, support_map] at supported
  obtain ⟨inner, _, rfl⟩ := supported
  exact ⟨⟨_, rfl⟩, rfl, rfl⟩

/-- Build preserves the entry invariant at the same root memo: it requests no root and only consumes its handle. -/
theorem build_wellFormed (source : FixedHkdfSha512NoSaltSource) (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8))
    (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State) (before : State n mlSource KemSK P)
    (result : RustM (Option (U64 × alloc.vec.Vec U8)) × State n mlSource KemSK P)
    (prior : WellFormed source hmac memo before)
    (supported : result ∈ support ((buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)) :
    WellFormed source hmac memo result.2 := by
  obtain ⟨⟨control, front⟩, entries, inFlight⟩ := build_consumed setup wire credential view failure allocation erased reservePeer helper writer hmac handle application before result supported
  have taken := RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take_wellFormed source hmac memo
    before handle prior
  refine ⟨prior.1, entries ▸ prior.2.1, ?_, ?_⟩
  · intro ready live
    rw [front] at live
    exact taken.2.2.1 ready live
  · intro key active
    rw [inFlight] at active
    exact taken.2.2.2 key active

omit primitive in
private theorem real_lift {β : Type} (source : FixedHkdfSha512NoSaltSource) (work : ProbComp β)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    (simulateQ (realImpl source) (OracleComp.liftComp work EntrySpec)).run state = (fun result => (result, state)) <$> work := by
  rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply (realImpl source) (fun coin => realImpl source (.inl coin)) (fun _ => rfl)]
  induction work using OracleComp.inductionOn with
  | pure value => simp
  | query_bind coin next ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, map_bind]
    rw [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksMemo.realImpl,
      PqxdhRegistrationJointKemSecondEntry.indexed_coin, bind_map_left]
    exact bind_congr fun reply => ih reply

/-- Under the real entry service, the oracle-level Build leaves the entry table and counter unchanged. -/
theorem build_real (source : FixedHkdfSha512NoSaltSource) (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output) :
    (simulateQ (realImpl source) ((build setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)).run state =
      (fun result => (result, state)) <$> (buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before :=
  real_lift source _ state

/-- Build issues no entry value request: it only reads the entry already stored at Accept. -/
theorem build_value_free (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P) :
    ((build setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before).IsQueryBoundP
      (PqxdhRegistrationJointKemSecondEntry.IsValue (D := PqxdhCorrelatedExtractFamily.Message) (R := Output)) 0 :=
  IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) (isQueryBoundP_false _ 0)

/-- The oracle-level Build under the real entry service restores to the actual Current Build. -/
theorem build_real_source (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (route : RawCtxServerRouting.SenderDecoder) (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (roots : Roots) (memo : RegistrationNativePlatformPublicAdapterArchivalRootReferenceMemoStore.State)
    (history : List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
      (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
    (before : State n mlSource KemSK P) (handle : Nat) (application : Option (Slice U8))
    (state : PqxdhRegistrationJointKemSecondEntry.IState PqxdhCorrelatedExtractFamily.Message Output)
    (prior : WellFormed setup.source hmac memo before) (sync : memo.roots = roots) :
    (simulateQ (realImpl setup.source)
      (Prod.map id (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore roots history) <$>
        (build setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before)).run state =
      (fun result => (result, state)) <$>
        (sourceBuild setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame
          erased helper writer handle application).run
          (RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore roots history before) := by
  rw [simulateQ_map, StateT.run_map, build_real, Functor.map_map,
    ← build_source setup wire route created credential view failure allocation reserveRegistration reservePeer reserveFrame
      erased helper writer hmac roots memo history before handle application prior sync, Functor.map_map]

/-- An absent or already consumed handle performs no callback; only the Current wrapper's uniform-accounting projection applies. -/
theorem build_taken (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (application : Option (Slice U8)) (before : State n mlSource KemSK P)
    (taken : before.front.sessions[handle]? = some none ∨ before.front.sessions[handle]? = none) :
    (buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle application).run before =
      pure (.ok none, { before with world := maskWorld before.world }) := by
  rw [buildLocal_run]
  unfold frontend
  rcases taken with taken | taken
  all_goals simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, taken, StateT.run_pure, map_pure,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take]

/-- Raw conversion cancellation consumes the live handle before any pin, allocator, AD hash, reservation or entry read. -/
theorem build_cancel (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire)
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (erased : commitment.CommitmentTranscript) (reservePeer : StateT P ProbComp Bool)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (hmac : HmacSha512) (handle : Nat) (before : State n mlSource KemSK P) (ready : Server)
    (live : before.front.sessions[handle]? = some (some ready)) :
    (buildLocal setup wire credential view failure allocation erased reservePeer helper writer hmac handle none).run before =
      pure (.ok none, { before with
        front := { before.front with sessions := before.front.sessions.set handle none }
        world := maskWorld before.world
        inFlight := ready.reference :: before.inFlight }) := by
  rw [buildLocal_run]
  unfold frontend
  simp only [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build_run,
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take, live, StateT.run_pure, map_pure,
    RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take]

/-- The lifted source Build is the Build leaf of the complete actual Word-level Current ambient. -/
theorem sourceBuild_ambient (setup : Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Std.Array U8 151#usize))
    (credential : RegistrationNativeMldsa.Credential mlSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E (StateT P ProbComp))
    (reserveRegistration reservePeer : StateT P ProbComp Bool)
    (reserveFrame : Nat → StateT P ProbComp (core.result.Result Unit E)) (erased : commitment.CommitmentTranscript)
    (helper : QueryImpl (AdapterRecordHelperRequestMonad.Spec E) (StateT P ProbComp))
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))
    (handle : Nat) (application : Option (Slice U8)) :
    sourceBuild (n := n) (KemSK := KemSK) setup wire route created credential view failure allocation reserveRegistration
      reservePeer reserveFrame erased helper writer handle application =
      RegistrationNativePlatformPublicAdapterArchivalWordCurrentGeneric.liftAmbient
        (Pool := RegistrationNativeSecretWordKemProvider.State KemSK ×
          List (RegistrationNativePlatformPublicAdapterArchivalWordRootTrace.WordRead
            (RegistrationNativeKemServerState.State n mlSource × P) KemSK))
        (RegistrationNativePlatformPublicAdapterArchivalWordConcreteCurrent.ambient setup checks wire route representation
          created credential view failure allocation reserveRegistration reservePeer reserveFrame erased helper writer)
        (.inr (.build handle application)) := rfl

end Concrete

#guard_full_output_values build excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd]
#guard_full_output_values build includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.adHash, RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build,
  RegistrationNativePlatformBoundPublication.record, RegistrationNativePlatformPrivateKdfState.ratchetState,
  RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.lookup]
#guard_full_output_values entryService excludes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.native, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.restore,
  RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.native, RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.nativeAd, RegistrationNativePlatformSourceRecord.fromInitialWithHash]
#guard_full_output_values entryService includes [RegistrationNativePlatformBoundPublication.record,
  RegistrationNativePlatformServerPublication.program, RegistrationNativePlatformServerCompletion.installWith]
#guard_full_output_values build_source includes [RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontendSource.native_build_source,
  RegistrationNativePlatformPrivateKdfState.source, RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.live_available]
#guard_full_output_values build_wellFormed includes [RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.take_wellFormed]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryFinish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryFinish_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryFinish_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.entryService_live

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_congr

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_frame

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.maskWorld

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.frontend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.frontend

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.buildLocal_run

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.frontend_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.frontend_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_consumed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_wellFormed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_value_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_value_free

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_real_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_taken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_taken

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.build_cancel

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild_ambient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksBuild.sourceBuild_ambient
