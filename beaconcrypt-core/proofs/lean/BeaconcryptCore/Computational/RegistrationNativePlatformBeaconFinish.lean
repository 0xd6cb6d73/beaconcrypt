-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativeBeaconFrontend
import BeaconcryptCore.Refinement.AdapterPublicWrapperCopy

/-! The platform finish preserves the actual source byte-copy-before-install order and the assigned Beacon sender identifier. The earlier native profile used the original Server identifier for this shell; that separate profile and its existing proofs remain unchanged. The private first-record/authentication/agreement programs and all failed prefixes are retained. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish
open RegistrationNativeBeaconFrontend
open PqxdhServerAuthExperiment (Setup)
open RegistrationNativeWire (Wire)
open PqxdhRecordLiftInterface (BeaconShell)
variable {ι KemSK Auxiliary : Type} {base : OracleSpec ι} {n : Nat}

noncomputable def install {source : RegistrationNativeMldsa.Source} (index : Nat) (owner : Owner source)
    (completed : registration.CompletedBeacon) : M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) :=
  match CoreModels.alloc.slice.Slice.to_vec core.U8.Insts.CoreCloneClone completed.application with
  | .fail error => pure (.fail error)
  | .div => pure .div
  | .ok copied => do
      let shell : BeaconShell := ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
      let installed : Bool ← effect (.inr (.installBeacon owner.worldOwner shell (.known completed.kernel)))
      if installed then
        updatePhase index (.established ⟨completed.control, completed.binding, completed.application⟩)
        pure (.ok (some (TranscriptAuthParts.absSlice copied)))
      else abort owner *> pure (.ok none)

theorem install_exact {source : RegistrationNativeMldsa.Source} (index : Nat) (owner : Owner source)
    (completed : registration.CompletedBeacon) : install (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index owner completed = (do
      let shell : BeaconShell := ⟨completed.binding.assigned_key_id, completed.control, completed.binding.associated_data⟩
      let installed : Bool ← effect (.inr (.installBeacon owner.worldOwner shell (.known completed.kernel)))
      if installed then
        updatePhase index (.established ⟨completed.control, completed.binding, completed.application⟩)
        pure (.ok (some (TranscriptAuthParts.absSlice completed.application)))
      else abort owner *> pure (.ok none)) := by
  unfold install CoreModels.alloc.slice.Slice.to_vec
  rw [BeaconcryptCore.Refinement.AdapterPublicWrapperCopy.bytes]

noncomputable def afterAuthenticationWith {source : RegistrationNativeMldsa.Source}
    (setup : Setup base KemSK)
    (installation : (index : Nat) → (owner : Owner source) →
      registration.CompletedBeacon → M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)))
    (wire : Wire) (index : Nat) (owner : Owner source) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (accepted : registration.AuthenticatedResponse) : M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) := do
  let agreed ← simulateQ (agreement setup owner oneTime) (RegistrationAgreementExecutor.beacon accepted)
  match agreed with
  | .fail error => abort owner *> pure (.fail error)
  | .div => abort owner *> pure .div
  | .ok (.BeaconComplete completed) => do
    let opened ← simulateQ (record setup wire) (RegistrationBeaconRecordExecutor.begin completed)
    match opened with
    | .fail error => abort owner *> pure (.fail error)
    | .div => abort owner *> pure .div
    | .ok (.Err _) => abort owner *> pure (.ok none)
    | .ok (.Ok established) => installation index owner established
  | .ok _ => abort owner *> pure (.ok none)

/-- The platform Finish. A response rejected before the pinned Server signature verifies restores `.initSent pending oneTime` (the Beacon keeps waiting with the same keys) and does not advance the World owner; failures after verification abort. -/
noncomputable def finishWith (setup : Setup base KemSK) (mldsaSource : RegistrationNativeMldsa.Source)
    (installation : (index : Nat) → (owner : Owner mldsaSource) →
    registration.CompletedBeacon → M n KemSK mldsaSource Auxiliary (RustM (Option Pqxdh.Bytes)))
    (wire : Wire) (index : Nat) (packet : Option registration.ResponsePacket) :
    M n KemSK mldsaSource Auxiliary (RustM (Option Pqxdh.Bytes)) := do
  let owners ← get
  match owners[index]? with
  | none => pure (.ok none)
  | some owner => match owner.phase with
    | .initSent pending oneTime => do
      match pending.aborted_state with
      | .fail error => pure (.fail error)
      | .div => pure .div
      | .ok aborted => do
        updatePhase index (.aborted aborted)
        let authenticated ← simulateQ (authentication setup mldsaSource)
          (RegistrationResponseExecutor.begin pending (match packet with | none => .None | some value => .Some value))
        match authenticated with
        | .fail error => abort owner *> pure (.fail error)
        | .div => abort owner *> pure .div
        | .ok (.Err (.Rejected _)) => updatePhase index (.initSent pending oneTime) *> pure (.ok none)
        | .ok (.Err (.Aborted _)) => abort owner *> pure (.ok none)
        | .ok (.Ok accepted) => afterAuthenticationWith setup installation wire index owner oneTime accepted
    | _ => pure (.ok none)


/-- The single public effect a rejected Finish can make: one query to the environment's `hash` capability (the shared transcript-hash oracle, which the adversary can query on the same input) on the given public bytes. -/
def publicHash (bytes : Pqxdh.Bytes) :
    StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary) (OracleComp (Trusted n KemSK)) CtxRomAuth.CtxDigest :=
  StateT.lift ((Trusted n KemSK).query (.inl (.inr (.hash bytes))))

private theorem updatePhase_run {source : RegistrationNativeMldsa.Source} (owners : State source) (index : Nat)
    (phase : Phase) :
    (updatePhase (n := n) (KemSK := KemSK) (Auxiliary := Auxiliary) index phase).run owners =
      pure ((), match owners[index]? with
        | none => owners
        | some current => owners.set index { current with phase }) := rfl

private theorem restore_list {source : RegistrationNativeMldsa.Source} (owners : State source) (index : Nat)
    (owner : Owner source) (stored : owners[index]? = some owner) (other restoredPhase : Phase)
    (restore : owner.phase = restoredPhase) :
    (owners.set index { owner with phase := other }).set index { owner with phase := restoredPhase } = owners := by
  have same : ({ owner with phase := restoredPhase } : Owner source) = owner := by
    cases owner
    cases restore
    rfl
  rw [List.set_set, same]
  apply List.ext_getElem?
  intro position
  rw [List.getElem?_set]
  by_cases hp : index = position
  · subst hp
    rw [ite_eq_left_of_eq_true _ _ (eq_self index), stored,
      ite_eq_left_of_eq_true _ _ (eq_true (List.getElem?_eq_some_iff.mp stored).1)]
  · simp [hp]

/-- Public effects of a rejected native Finish (upstream c5ed42a8). Let the Beacon stored at `index` be pending, that is in `.initSent pending oneTime`. An undecodable response (`none`) makes no query at all: Finish returns no plaintext and leaves the Beacon list exactly as it was. For a decoded response `packet`, Finish makes exactly one effect before its verdict: one `publicHash` query on the response transcript, which is computed only from the public Init hash in `pending` and the response bytes. The verdict is then the ML-DSA verification of the response signature under the pinned Server key, a pure function of public data and the returned digest. If the verdict is false, Finish returns no plaintext and the Beacon list is exactly the list before the call, so the Beacon is back in the same pending state with the same keys; no KEM, Diffie-Hellman, root, coin, record or World-advance effect occurs, and the whole call can be simulated by one adversary hash query. Only a true verdict reaches the private continuation `tail digest`, whose effects are those of the accepted path. The statement holds for every installation callback. -/
theorem finishWith_rejected_public (setup : Setup base KemSK) (mldsaSource : RegistrationNativeMldsa.Source)
    (installation : (index : Nat) → (owner : Owner mldsaSource) →
      registration.CompletedBeacon → M n KemSK mldsaSource Auxiliary (RustM (Option Pqxdh.Bytes)))
    (wire : Wire) (index : Nat) (owners : State mldsaSource) (owner : Owner mldsaSource)
    (pending : registration.BeaconPending) (oneTime : PqxdhJointGapDh.ScalarBytes)
    (stored : owners[index]? = some owner) (phase : owner.phase = .initSent pending oneTime) :
    (finishWith setup mldsaSource installation wire index none).run owners = pure (.ok none, owners) ∧
      ∀ packet : registration.ResponsePacket, ∃ tail : CtxRomAuth.CtxDigest →
          StateT (RegistrationWorldAgreementCompiler.EnvState Auxiliary) (OracleComp (Trusted n KemSK))
            (RustM (Option Pqxdh.Bytes) × State mldsaSource),
        (finishWith setup mldsaSource installation wire index (some packet)).run owners = (do
          let digest ← publicHash (n := n) (KemSK := KemSK) (RegistrationResponseExecutor.payload pending packet).transcript
          if RegistrationResponseExecutor.verification mldsaSource.verify pending packet digest then tail digest
          else pure (.ok none, owners)) := by
  have abortedRun : pending.aborted_state = .ok (BeaconcryptCore.Refinement.RegistrationResponse.abortedState pending) := rfl
  have bound : index < owners.length := (List.getElem?_eq_some_iff.mp stored).1
  have restored := restore_list owners index owner stored
    (.aborted (BeaconcryptCore.Refinement.RegistrationResponse.abortedState pending)) (.initSent pending oneTime) phase
  refine ⟨?_, fun packet => ?_⟩
  · simp only [finishWith, StateT.run_bind, StateT.run_get, pure_bind, stored, phase, abortedRun, updatePhase_run,
      RegistrationResponseExecutor.begin_malformed, simulateQ_pure, StateT.run_pure, seqRight_eq_bind,
      List.getElem?_set_self bound, restored]
  · obtain ⟨hashState, started, samePending, samePacket, parts, requested, bytes⟩ :=
      BeaconcryptCore.Refinement.RegistrationResponse.begin_response_some_exact pending packet
    apply Exists.intro
    simp only [finishWith, StateT.run_bind, StateT.run_get, pure_bind, stored, phase, abortedRun, updatePhase_run,
      RegistrationResponseExecutor.begin, started, RegistrationResponseExecutor.continueRejected,
      RegistrationAuthenticationExecutor.continueWith, requested, simulateQ_bind, simulateQ_spec_query,
      authentication]
    unfold RegistrationNativeBeaconFrontend.hash RegistrationNativeBeaconFrontend.effect publicHash
    simp only [StateT.run_lift, bind_assoc, pure_bind]
    rw [bytes]
    refine bind_congr fun digest => ?_
    by_cases verified : RegistrationResponseExecutor.verification mldsaSource.verify pending packet digest = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true verified)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false verified)]
      have declined : RegistrationResponseExecutor.verification mldsaSource.verify pending packet digest = false :=
        Bool.eq_false_iff.mpr verified
      obtain ⟨verificationState, resumed, pendingSame, packetSame, request, requestRun,
        key, signature, _context, contextBytes, inputBytes⟩ :=
        BeaconcryptCore.Refinement.RegistrationResponse.response_hash_some_exact hashState
          (RegistrationAuthenticationShared.digestArray digest)
      have verdict : RegistrationAuthenticationShared.verifyMldsa mldsaSource.verify request = false := by
        rw [← declined]
        simp only [RegistrationAuthenticationShared.verifyMldsa, key, signature, contextBytes, inputBytes,
          RegistrationAuthenticationShared.digest_array_bytes, samePending, samePacket,
          RegistrationResponseExecutor.verification]
      obtain ⟨_adState, gate, _adPending, _adPacket, _adInput⟩ :=
        BeaconcryptCore.Refinement.RegistrationResponse.response_mldsa_gate_exact verificationState false
      simp only [Bool.false_eq_true, ite_false] at gate
      simp only [resumed, requestRun, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
        authentication, verdict, gate, StateT.run_bind, StateT.run_pure, pure_bind, seqRight_eq_bind, updatePhase_run,
        List.getElem?_set_self bound, restored]

noncomputable def afterAuthentication {source : RegistrationNativeMldsa.Source}
    (setup : Setup base KemSK) (wire : Wire) (index : Nat) (owner : Owner source)
    (oneTime : PqxdhJointGapDh.ScalarBytes) (accepted : registration.AuthenticatedResponse) :
    M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) :=
  afterAuthenticationWith setup install wire index owner oneTime accepted

noncomputable def finish (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (wire : Wire) (index : Nat) (packet : Option registration.ResponsePacket) :
    M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) := finishWith setup source install wire index packet

noncomputable def legacyInstall {source : RegistrationNativeMldsa.Source} (index : Nat) (owner : Owner source)
    (completed : registration.CompletedBeacon) : M n KemSK source Auxiliary (RustM (Option Pqxdh.Bytes)) := do
  let shell : BeaconShell := ⟨owner.pin.binding.identity_key_id, completed.control, completed.binding.associated_data⟩
  let installed : Bool ← effect (.inr (.installBeacon owner.worldOwner shell (.known completed.kernel)))
  if installed then
    updatePhase index (.established ⟨completed.control, completed.binding, completed.application⟩)
    pure (.ok (some (TranscriptAuthParts.absSlice completed.application)))
  else abort owner *> pure (.ok none)

theorem legacy (setup : Setup base KemSK) (source : RegistrationNativeMldsa.Source)
    (wire : Wire) (index : Nat) (packet : Option registration.ResponsePacket) :
    finishWith (n := n) (Auxiliary := Auxiliary) setup source legacyInstall wire index packet =
      RegistrationNativeBeaconFrontend.finish setup source wire index packet := rfl

end BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.install_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.install_exact

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.legacy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.legacy

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.finishWith_rejected_public' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformBeaconFinish.finishWith_rejected_public
