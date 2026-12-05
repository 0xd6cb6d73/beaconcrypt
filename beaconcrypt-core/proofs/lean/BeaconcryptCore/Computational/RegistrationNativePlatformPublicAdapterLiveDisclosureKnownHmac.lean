-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipeSource
import BeaconcryptCore.Computational.PqxdhFullSecretInputKdf
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
/-! Known-input HKDF recovery executes an explicit finite HMAC program: two local evaluations for root32 and three for a full76 step. Both programs carry the known key in each request. These are local known-key implementation bills, distinct from selected hidden-key HMAC challenge queries; they do not assert zero CPU cost, source secrecy or a hidden input's availability. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
set_option autoImplicit false
set_option warningAsError true
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac
open PqxdhSecretInputKdf PqxdhFullSecretInputKdf PqxdhJointKdfGame

abbrev Spec : OracleSpec (HmacBlock × Pqxdh.Bytes) := fun _ => HmacBlock

def implementation (hmac : HmacSha512) : QueryImpl Spec Id := fun request => pure (hmac.eval request.1 request.2)

/-- Both request keys and inputs belong to the already known computation. -/
def root (input : Pqxdh.Bytes) : OracleComp Spec RootOutput := do
  let prk ← Spec.query (zeroSalt, input)
  let block ← Spec.query (prk, rootExpandInput)
  pure (PqxdhSecretInputKdf.first32 block)

/-- The actual second Expand message depends on the first complete block. -/
def full (domain : FixedHkdfDomain) (input : Pqxdh.Bytes) : OracleComp Spec FullOutput := do
  let prk ← Spec.query (zeroSalt, input)
  let first ← Spec.query (prk, firstExpandInput domain)
  let second ← Spec.query (prk, secondExpandInput domain first)
  pure (joinBlocks first second)

/-- One known root calculation makes exactly the bounded two explicit local HMAC evaluations. -/
theorem root_bound (input : Pqxdh.Bytes) : (root input).IsTotalQueryBound 2 := by
  unfold root
  exact ⟨by change 0 < 2; omega, fun _ => ⟨by change 0 < 1; omega, fun _ => trivial⟩⟩

/-- One complete known step makes at most three explicit local HMAC evaluations, including its dependent second block. -/
theorem full_bound (domain : FixedHkdfDomain) (input : Pqxdh.Bytes) : (full domain input).IsTotalQueryBound 3 := by
  unfold full
  exact ⟨by change 0 < 3; omega, fun _ => ⟨by change 0 < 2; omega, fun _ => ⟨by change 0 < 1; omega, fun _ => trivial⟩⟩⟩

/-- The explicit known-root implementation evaluates the original Extract/Expand algorithm. -/
theorem root_real (hmac : HmacSha512) (input : Pqxdh.Bytes) :
    simulateQ (implementation hmac) (root input) = expandRoot hmac (extract hmac input) := by
  simp only [root, implementation, simulateQ_bind, simulateQ_query, simulateQ_pure]
  rfl

/-- The complete known stream retains the same original dependent two-block expansion. -/
theorem full_real (hmac : HmacSha512) (domain : FixedHkdfDomain) (input : Pqxdh.Bytes) :
    simulateQ (implementation hmac) (full domain input) = expandFull hmac domain (extract hmac input) := by
  simp only [full, implementation, simulateQ_bind, simulateQ_query, simulateQ_pure]
  rfl

/-- The existing functional root contract connects this bounded known computation to the source root. -/
theorem source_root (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceRootCorrect source hmac) (input : Pqxdh.Bytes) :
    simulateQ (implementation hmac) (root input) =
      (⟨Pqxdh.rootSecret source.crypto input, Pqxdh.rootSecret_length source.crypto input⟩ : RootOutput) :=
  (root_real hmac input).trans (sourceRootOutput_eq source hmac correct input).symm

/-- The existing functional full-output contract connects all three source projections to one bounded computation. -/
theorem source_full (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (domain : FixedHkdfDomain) (input : Pqxdh.Bytes) :
    simulateQ (implementation hmac) (full domain input) =
      PqxdhJointKdf.productionStream source.crypto (domain.address input) :=
  (full_real hmac domain input).trans (correct domain input).symm

/-- A known initializer stream uses the explicit initial domain and at most three local HMAC evaluations. -/
theorem initial_full_bound (input : Pqxdh.Bytes) : (full .initial input).IsTotalQueryBound 3 :=
  full_bound .initial input

/-- The initial-domain local stream is the actual source stream under the existing functional full-output contract. -/
theorem source_initial_full (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (input : Pqxdh.Bytes) :
    simulateQ (implementation hmac) (full .initial input) =
      PqxdhJointKdf.productionStream source.crypto (FixedHkdfDomain.initial.address input) :=
  source_full source hmac correct .initial input

/-- The billed initial-domain program reproduces the exact native 64-byte initializer response. -/
theorem source_initial_prefix (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (root : RootOutput) :
    (simulateQ (implementation hmac) (full .initial root.toList)).toList.take 64 =
      PqxdhRefinement.absBytes (PqxdhRootTableInitialization.initialResponse source.crypto
        ⟨PqxdhRootTableInitialization.rootArray root, beaconcrypt_core.ratchet.INITIAL_RATCHET_INFO⟩).bytes := by
  have same := congrArg (fun value : FullOutput => value.toList.take 64)
    (source_initial_full source hmac correct root.toList)
  exact same.trans (PqxdhRootTableInitialization.initialResponse_prefix source root).symm

/-- Each known initializer half is projected from the same initial-domain expansion. -/
def initialHalf (second : Bool) (input : Pqxdh.Bytes) : OracleComp Spec Pqxdh.Bytes :=
  (fun value => if second then (value.toList.take 64).drop 32 else (value.toList.take 64).take 32) <$> full .initial input

/-- A known initializer half costs at most three explicit local HMAC calls. -/
theorem initial_half_bound (second : Bool) (input : Pqxdh.Bytes) :
    (initialHalf second input).IsTotalQueryBound 3 := by
  simpa only [initialHalf, IsTotalQueryBound, isQueryBound_map_iff] using initial_full_bound input

/-- Both projections of the billed stream equal the exact corresponding native initializer bytes. -/
theorem source_initial_half (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (second : Bool) (root : RootOutput) :
    simulateQ (implementation hmac) (initialHalf second root.toList) =
      (if second then (PqxdhRefinement.absBytes (PqxdhRootTableInitialization.initialResponse source.crypto
        ⟨PqxdhRootTableInitialization.rootArray root, beaconcrypt_core.ratchet.INITIAL_RATCHET_INFO⟩).bytes).drop 32
       else (PqxdhRefinement.absBytes (PqxdhRootTableInitialization.initialResponse source.crypto
        ⟨PqxdhRootTableInitialization.rootArray root, beaconcrypt_core.ratchet.INITIAL_RATCHET_INFO⟩).bytes).take 32) := by
  simp only [initialHalf, simulateQ_map]
  change (if second then (simulateQ (implementation hmac) (full .initial root.toList)).toList.take 64 |>.drop 32
    else (simulateQ (implementation hmac) (full .initial root.toList)).toList.take 64 |>.take 32) = _
  rw [source_initial_prefix source hmac correct root]

/-- The billed known-input projection is exactly the source chain handle's native byte value. -/
theorem source_initial_half_chain (source : FixedHkdfSha512NoSaltSource) (hmac : HmacSha512)
    (correct : SourceFullCorrect source hmac) (second : Bool) (root : RootOutput) :
    simulateQ (implementation hmac) (initialHalf second root.toList) =
      PqxdhRefinement.absBytes (RawCtxSourceChainHandles.chainOf source id
        (if second then .initialSecond (.root ⟨PqxdhRootTableInitialization.rootArray root⟩)
         else .initialFirst (.root ⟨PqxdhRootTableInitialization.rootArray root⟩))).bytes := by
  rw [source_initial_half source hmac correct second root]
  rw [PqxdhRootTableInitialization.initialResponse_bytes, PqxdhInitialRatchetComplementarity.absBytes_ratchetInitialInfo]
  cases second <;> simp [RawCtxSourceChainHandles.chainOf, PqxdhRefinement.absBytes, List.map_map, Function.comp_def]

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.root_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.root_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.full_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.full_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.root_real' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.root_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.full_real' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.full_real
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_root' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_root
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_full' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_full
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.initial_full_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.initial_full_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_full' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_full
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_prefix
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.initial_half_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.initial_half_bound
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_half
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_half_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownHmac.source_initial_half_chain
