-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBillsBuild
import BeaconcryptCore.Computational.RegistrationNativePlatformNativeFrontendBills
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicExternalFrontend
/-! Actual archival Build combines independently proved native publication and concrete platform sampler costs before collapsing both coin channels to the same environment. The full frontend keeps its original admission and refusal paths. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
open PqxdhRecordLiftInterface (EffectKind effectKind)
open PqxdhRecordLiftCtxProgramBounds (Weighted weighted_add weighted_indicator)
open RegistrationNativePrimitiveCosts (coinCost)
open RegistrationNativePublicationCosts (hashCost)
open RegistrationNativeBuildCosts (adminCost)
open RegistrationNativePlatformNativeBuildBills (effectCost)
open RegistrationNativePlatformPublicExternalBuild (IsExternal)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env collapse effect)
variable {n : Nat} {S X : Type}
private noncomputable def collapsedCost (kind : EffectKind) (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) : Nat :=
  effectCost kind query + if IsExternal query then coinCost 1 kind else 0
private theorem collapsed_step (kind : EffectKind) (query : (RegistrationNativePlatformEffectCompiler.Spec n).Domain) :
    (effect query).IsQueryBoundP (fun query => effectKind query = kind) (collapsedCost kind query) := by
  cases query
  all_goals cases kind <;> simp [effect, collapsedCost, effectCost, IsExternal, coinCost, effectKind, isQueryBoundP_query_iff]
  all_goals intro selected; simp [selected]
private theorem collapsed_program (kind : EffectKind)
    (work : OracleComp (RegistrationNativePlatformEffectCompiler.Spec n) X) (cap : Nat)
    (bounded : Weighted (collapsedCost kind) work cap) :
    (simulateQ effect work).IsQueryBoundP (fun query => effectKind query = kind) cap := by
  induction work using OracleComp.inductionOn generalizing cap with
  | pure value => trivial
  | query_bind query next ih =>
    rw [Weighted, isQueryBound_query_bind_iff] at bounded
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact (isQueryBoundP_bind (collapsed_step kind query)
      (fun value _ => ih value _ (bounded.2 value))).mono (by omega)
private theorem collapse_categories (kind : EffectKind)
    (work : StateT S (OracleComp (RegistrationNativePlatformEffectCompiler.Spec n)) X)
    (nativeCap externalCap : Nat)
    (nativeBound : ∀ before, Weighted (effectCost kind) (work.run before) nativeCap)
    (externalBound : ∀ before, (work.run before).IsQueryBoundP IsExternal externalCap)
    (before : S) :
    ((collapse work).run before).IsQueryBoundP (fun query => effectKind query = kind)
      (nativeCap + coinCost externalCap kind) := by
  have combined := weighted_add _ _ (work.run before) _ _ (nativeBound before)
    (weighted_indicator IsExternal (coinCost 1 kind) (work.run before) externalCap (externalBound before))
  have transported := collapsed_program kind (work.run before) _ combined
  cases kind <;> simpa only [collapse, StateT.run, coinCost, Nat.one_mul, Nat.zero_mul] using transported
private theorem ad_effect (request : registration.HashRequest) (kind : EffectKind) :
    (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv (n := n) request).IsQueryBoundP
      (fun query => effectKind query = kind) (hashCost kind) := by
  cases kind <;> simp [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.adHashEnv, effectKind, hashCost]

private theorem pure_apply_effect {T A : Type} {m : Type → Type} [Monad m] (value : A) (state : T) :
    (pure value : StateT T m A) state = pure (value, state) := rfl
private theorem bind_apply_effect {T A B : Type} {m : Type → Type} [Monad m]
    (work : StateT T m A) (next : A → StateT T m B) (state : T) :
    (work >>= next) state = work state >>= fun result => next result.1 result.2 := rfl
private theorem map_apply_effect {T A B : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (change : A → B) (work : StateT T m A) (state : T) :
    (change <$> work) state = Prod.map change id <$> work state := StateT.run_map change work state
variable {P E : Type} [primitive : AdapterSealPrimitive.Operations]
variable (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view : RegistrationNativePlatformSourceSeal.KeyView) (failure : primitive.Error)
    (reserveBytes : Nat → StateT P ProbComp (core.result.Result Unit E))
    (reservePackets : Usize → StateT P ProbComp (core.result.Result Unit E))
    (sign : registration.MldsaSigningRequest → ProbComp RegistrationSigningShared.SignReply)
    (qSign qBytes qPacket : Nat)
    (signing : ∀ request, (sign request).IsTotalQueryBound qSign)
    (bytesBound : ∀ amount before, ((reserveBytes amount).run before).IsTotalQueryBound qBytes)
    (packetsBound : ∀ amount before, ((reservePackets amount).run before).IsTotalQueryBound qPacket)
local notation "allocation" => RegistrationNativePlatformConcreteSource.rawAllocation reserveBytes
local notation "helper" => RegistrationNativePlatformConcreteSource.helper reserveBytes
local notation "writer" => RegistrationNativePlatformConcreteSource.writer reservePackets
include signing bytesBound packetsBound in
/-- Both actual archival completion choices derive their environment coins from the original signing and concrete capacity samplers; source hash and installation counts stay separate. -/
theorem branch_effect (erased : commitment.CommitmentTranscript) (kind : EffectKind)
    (control : pqxdh.ServerState) (initial : RegistrationBoundKeySchedule.PublicInitial)
    (choice : RegistrationNativePairedChoice.Choice n)
    (before : RegistrationNativePlatformBoundCompiler.PublicState P) :
    ((collapse (RegistrationNativePlatformServerRestrictedService.branch source view failure allocation erased helper sign writer
      control initial choice)).run before).IsQueryBoundP (fun query => effectKind query = kind)
      (RegistrationNativePlatformNativeFrontendBills.branchCost qSign kind + coinCost (4 * qBytes + 3 * qPacket) kind) := by
  exact collapse_categories kind _ _ _
    (RegistrationNativePlatformNativeFrontendBills.branch_bound source view failure allocation helper writer sign qSign signing erased kind control initial choice)
    (RegistrationNativePlatformPublicExternalFrontend.branch_bound source view failure reserveBytes reservePackets qBytes qPacket bytesBound packetsBound sign erased control initial choice)
    before
variable {I KemSK : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}
variable (qPeer : Nat) (reservePeer : StateT P ProbComp Bool)
    (peerBound : ∀ previous, (reservePeer.run previous).IsTotalQueryBound qPeer)
variable (kind : EffectKind)
local notation "branchFee" => RegistrationNativePlatformNativeFrontendBills.branchCost qSign kind + coinCost (4 * qBytes + 3 * qPacket) kind
local notation "reserveFee" => coinCost qPeer kind + branchFee
local notation "afterPresentFee" => hashCost kind + reserveFee
local notation "totalFee" => adminCost kind + afterPresentFee
include bytesBound packetsBound peerBound in
private theorem build_effect_stages
    (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P →
      RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (originalSigning : ∀ key request, (mlSource.sign key request).IsTotalQueryBound qSign)
    (erased : commitment.CommitmentTranscript) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure
      allocation erased reservePeer helper writer hmac handle application).run before).IsQueryBoundP
      (fun query => effectKind query = kind) totalFee := by
  unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build
    RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.frontend
    RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.build
  simp only [StateT.run, isQueryBoundP_map_iff]
  generalize taken : RegistrationNativePlatformPublicAdapterArchivalRootReferenceStore.take handle before.front = moved
  rcases moved with ⟨_ | ready, current⟩
  · change (pure _ : Env n _).IsQueryBoundP (fun query => effectKind query = kind) totalFee
    trivial
  · cases application with
    | none =>
      change (pure _ : Env n _).IsQueryBoundP (fun query => effectKind query = kind) totalFee
      trivial
    | some payload =>
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.complete
        RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.complete
        RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.pin
      dsimp [StateT.lift]
      simp only [pure_bind]
      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterPin
      dsimp only
      cases looked : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.begin current.control current.pin ready payload with
      | fail error | div =>
          change (pure _ : Env n _).IsQueryBoundP (fun query => effectKind query = kind) totalFee
          trivial
      | ok outcome => cases outcome with
        | Err previous =>
            change (pure _ : Env n _).IsQueryBoundP (fun query => effectKind query = kind) totalFee
            trivial
        | Ok lookup =>
            dsimp only
            split
            · simp only [StateT.run_bind, StateT.run_lift,
                RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.present,
                bind_map_left, bind_pure_comp]
              apply isQueryBoundP_bind (n := adminCost kind) (m := afterPresentFee)
              · cases kind <;> simp [StateT.lift, bind_pure_comp, effectKind, adminCost]
              · rintro ⟨occupied, previous⟩ _
                dsimp only
                unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceBuildStage.afterOccupancy
                cases admitted : RegistrationNativePlatformPublicAdapterArchivalRootReferenceLookup.resume lookup occupied with
                | fail error | div => exact isQueryBoundP_pure _ _ afterPresentFee
                | ok outcome => cases outcome with
                  | Err control => exact isQueryBoundP_pure _ _ afterPresentFee
                  | Ok pending =>
                      unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.derive
                      dsimp only
                      cases requested : (RegistrationBoundKeySchedule.restoreAd pending RegistrationBoundKeySchedule.zero).request with
                      | fail error | div =>
                          simp only [StateT.run_pure, pure_bind]
                          exact isQueryBoundP_pure _ _ afterPresentFee
                      | ok request =>
                          simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]
                          apply isQueryBoundP_bind (n := hashCost kind) (m := reserveFee)
                          · simpa only [StateT.lift, bind_pure_comp, isQueryBoundP_map_iff] using ad_effect (n := n) request kind
                          · rintro ⟨digest, state⟩ _
                            dsimp only
                            cases hashed : RegistrationNativePlatformPublicAdapterArchivalRootReferenceInitial.resume pending digest with
                            | fail error | div => exact isQueryBoundP_pure _ _ reserveFee
                            | ok outcome => cases outcome with
                              | Err control => exact isQueryBoundP_pure _ _ reserveFee
                              | Ok initial =>
                                  simp only [StateT.run_bind, StateT.run_lift, bind_map_left, bind_pure_comp]
                                  apply isQueryBoundP_bind (n := coinCost qPeer kind) (m := branchFee)
                                  · simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.reserve,
                                      StateT.run, isQueryBoundP_map_iff]
                                    have bounded := RegistrationWorldCoinCompiler.env_bound (n := n) _ qPeer (peerBound state.2) kind
                                    cases kind <;> simpa only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coins,
                                      StateT.run, coinCost, ite_true, ite_false, reduceCtorEq] using bounded
                                  · rintro ⟨admitted, placed⟩ _
                                    cases admitted with
                                    | false => exact isQueryBoundP_pure _ _ branchFee
                                    | true =>
                                        simp only [ite_true]
                                        unfold RegistrationNativePlatformPublicAdapterArchivalRootReferenceFrontend.finished
                                        simp only [StateT.run_bind, StateT.run_lift, bind_pure_comp]
                                        unfold RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.service
                                        split
                                        · simp only [StateT.run, bind_apply_effect, map_apply_effect, pure_apply_effect,
                                            bind_pure_comp, Functor.map_map, isQueryBoundP_map_iff]
                                          exact branch_effect setup.source view failure reserveBytes reservePackets
                                            (RegistrationNativeMldsa.owned mlSource credential) qSign qBytes qPacket
                                            (RegistrationNativePrimitiveCosts.signing_bound mlSource qSign originalSigning credential)
                                            bytesBound packetsBound erased kind _ _ _ _
                                        · exact isQueryBoundP_pure _ _ branchFee
            · change (pure _ : Env n _).IsQueryBoundP (fun query => effectKind query = kind) totalFee
              trivial
include bytesBound packetsBound peerBound in
/-- The complete actual archival Build derives its coins from the original individual peer, signing, byte and packet samplers. It has the checked five-hash allowance and at most two administrative World requests, including all admission and failure paths. -/
theorem build_effect
    (hide : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P →
      RegistrationNativeSecretWord.Key → Option (PqxdhRecordLiftInterface.Slot n))
    (setup : PqxdhServerAuthExperiment.Setup base KemSK) (credential : RegistrationNativeMldsa.Credential mlSource)
    (originalSigning : ∀ key request, (mlSource.sign key request).IsTotalQueryBound qSign)
    (erased : commitment.CommitmentTranscript) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (handle : Nat) (application : Option (Slice U8))
    (before : RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState.State n mlSource KemSK P) :
    ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.build hide setup credential view failure
      allocation erased reservePeer helper writer hmac handle application).run before).IsQueryBoundP
      (fun query => effectKind query = kind)
      (coinCost (qPeer + 3 * qSign + 4 * qBytes + 3 * qPacket) kind + 5 * hashCost kind + 2 * adminCost kind) := by
  have bounded := build_effect_stages (view := view) (failure := failure) (reserveBytes := reserveBytes)
    (reservePackets := reservePackets) (qSign := qSign) (qBytes := qBytes) (qPacket := qPacket)
    (bytesBound := bytesBound) (packetsBound := packetsBound) (qPeer := qPeer) (reservePeer := reservePeer)
    (peerBound := peerBound) (kind := kind) hide setup credential originalSigning erased hmac handle application before
  cases kind <;> simpa [RegistrationNativePlatformNativeFrontendBills.branchCost,
    RegistrationNativePlatformNativeFrontendBills.publicationCost, coinCost, hashCost, adminCost,
    Nat.mul_comm, Nat.add_assoc] using bounded
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.branch_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.branch_effect

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.build_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureBills.build_effect
