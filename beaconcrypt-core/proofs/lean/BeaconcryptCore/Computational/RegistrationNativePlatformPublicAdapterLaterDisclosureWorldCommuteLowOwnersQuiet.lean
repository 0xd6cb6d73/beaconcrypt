-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLowOwnersBirth

/-! Quiet registration callbacks preserve alignment between the source Beacon table and external record World. The entry-state lens retains the exact frontend owner list. Creation uses the one actual allocation; bundle preserves every immutable owner index; public HMAC is pure. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
open BeaconcryptCore.Refinement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksQuiet (Core entryCore entryPut)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (Env OwnersAligned)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLocal (World jointRun)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P E ι : Type} {base : OracleSpec ι}

private theorem map_apply {S X Y : Type} (f : X → Y) (work : StateT S ProbComp X) (before : S) :
    (f <$> work) before = Prod.map f id <$> work before := StateT.run_map f work before

/-- An entry lens transports the actual core owner-index invariant to entry-state owner alignment. -/
theorem entryZoom_aligned {α : Type} (work : StateT (Core n mlSource KemSK P) (Env n) α)
    (e : State n mlSource KemSK P) (w : World n)
    (step : ∀ r ∈ support ((simulateQ PqxdhRecordLiftWorld.effects (work.run (entryCore e))).run w),
      coreIndices r.1.2 = List.range r.2.owners.length) :
    ∀ r ∈ support ((jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom work)).run (e, w)),
      OwnersAligned r.2.1 r.2.2 := by
  intro r reached
  simp only [jointRun, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.entryZoom,
    StateT.run, simulateQ_map] at reached
  rw [map_apply, Functor.map_map, support_map] at reached
  obtain ⟨inner, called, rfl⟩ := reached
  rw [aligned_iff]
  exact step inner called

section Create
variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (checks : PqxdhServerAuthExperiment.Checks)
    (representation : RegistrationServerRoleBackend.ConvertedIdentity setup)
    (created : PqxdhLiveServerConstruction.Created (Aeneas.Std.Array Aeneas.Std.U8 151#usize))
    (selected : Nat) (pairs : List (PqxdhKemIndCca.MlKem768PublicKey × KemSK)) (publicKey : PqxdhKemIndCca.MlKem768PublicKey)
    (challenge : PqxdhKemIndCca.MlKem768Ciphertext)
    (writer : QueryImpl (AdapterRegistrationWriterRequestMonad.Spec E) (StateT P ProbComp))

/-- Actual core Create preserves the owner-index range, including malformed-pin refusals. -/
theorem create_core_aligned (edPin mlPin : Slice U8) (keyId : U64)
    (c : Core n mlSource KemSK P) (w : World n)
    (aligned : coreIndices c = List.range w.owners.length) :
    ∀ r ∈ support ((simulateQ PqxdhRecordLiftWorld.effects
      ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet setup checks representation created selected
        pairs publicKey challenge writer (.inl (.inr (.create edPin mlPin keyId))) trivial).run c)).run w),
      coreIndices r.1.2 = List.range r.2.owners.length := by
  intro r reached
  simp only [RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.coreQuiet] at reached
  split at reached
  · rename_i _ _ edParsed mlParsed _ _
    simp only [StateT.run_map, simulateQ_map, support_map] at reached
    obtain ⟨inner, called, rfl⟩ := reached
    obtain ⟨y, calledY, owners, world⟩ := block_support
      (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.trustedCore setup checks representation created
        selected pairs publicKey challenge)
      (RegistrationNativeBeaconFrontend.create (n := n) setup mlSource edParsed mlParsed keyId) id c w inner called
    change inner.1.2.beacons.map (·.worldOwner) = List.range inner.2.owners.length
    rw [owners, world]
    exact create_aligned setup checks representation created selected pairs publicKey challenge edParsed mlParsed keyId
      c.beacons (RegistrationWorldAgreementCompiler.erase c.world) (c, w) aligned y calledY
  · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at reached
    cases reached
    exact aligned

/-- The entry-state Create callback preserves owner alignment on every reached outcome. -/
theorem create_quiet_aligned (edPin mlPin : Slice U8) (keyId : U64)
    (e : State n mlSource KemSK P) (w : World n) (aligned : OwnersAligned e w) :
    ∀ r ∈ support ((jointRun (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet
      setup checks representation created selected pairs publicKey challenge writer
        (.inl (.inr (.create edPin mlPin keyId))) trivial)).run (e, w)), OwnersAligned r.2.1 r.2.2 := by
  apply entryZoom_aligned _ e w
  exact create_core_aligned setup checks representation created selected pairs publicKey challenge writer edPin mlPin keyId
    (entryCore e) w ((aligned_iff e w).mp aligned)

/-- The entry-state Bundle callback keeps immutable owner indices and makes no allocation request. -/
theorem bundle_quiet_keeps (index : Nat) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet (n := n)
      (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer
        (.inl (.inr (.bundle index))) trivial) :=
  entryZoom_keeps _ (bundle_keeps setup checks representation created selected pairs publicKey challenge writer index)

/-- The entry-state public HMAC callback keeps immutable owner indices and makes no allocation request. -/
theorem hmac_quiet_keeps (key : PqxdhSecretInputKdf.HmacBlock) (message : Pqxdh.Bytes) :
    Keeps ownerIndices (RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.quiet (n := n)
      (mlSource := mlSource) setup checks representation created selected pairs publicKey challenge writer
        (.inl (.inr (.hmac key message))) trivial) :=
  entryZoom_keeps _ (keeps_pure coreIndices (setup.hmac.eval key message))

end Create

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.entryZoom_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.entryZoom_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.create_core_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.create_core_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.create_quiet_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.create_quiet_aligned

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bundle_quiet_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.bundle_quiet_keeps

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.hmac_quiet_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureWorldCommuteLow.hmac_quiet_keeps
