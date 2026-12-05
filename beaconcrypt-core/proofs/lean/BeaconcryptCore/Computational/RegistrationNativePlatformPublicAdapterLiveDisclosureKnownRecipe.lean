-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureCandidateFacts
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction
import VCVio.OracleComp.QueryTracking.QueryBound.Basic
/-! Executable recovery instructions carry only source occurrence coordinates and indices into the observer's already known candidate pool. Resolving an instruction never reads a private snapshot, target key, source DAG or freshness predicate. Each resolved operation emits one explicit primitive request with literal known operands. The primitive source interpretation and its HMAC/DH/KEM implementation bill remain separate from this finite instruction-count bound. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe
open RegistrationNativePlatformPublicAdapterLiveDisclosureKnowledge (Value)
variable {source : RegistrationNativeMldsa.Source} {KemSK : Type}

/-- An occurrence identifier keeps actual source-boundary and local root-demand coordinates separate. It is never an interpretation of a root or an owner identifier. -/
structure RootHandle where
  sourceOrdinal : Nat
  occurrence : Nat
  deriving DecidableEq

inductive Projection where
  | first | next | material
  deriving DecidableEq

/-- Every operand is an index into existing public/read-derived candidates. -/
inductive Operation where
  | edPublic (seed : Nat)
  | convertedPublic (seed : Nat)
  | scalarPublic (scalar : Nat)
  | convertSeed (seed : Nat)
  | convertPublic (input : Nat)
  | staticDh (seed peer : Nat)
  | curveDh (scalar peer : Nat)
  | root (input : Nat)
  | components (first second third fourth fifth sixth : Nat)
  | initial (second : Bool) (parent : Nat)
  | ratchet (projection : Projection) (parent : Nat)
  | decapsulate (secret ciphertext : Nat)

structure Instruction where
  site : RootHandle
  operation : Operation

/-- Primitive requests contain only operands obtained from the known pool, never hidden source values. All three ratchet projections must later share the same original complete76-byte expansion. -/
inductive Request (source : RegistrationNativeMldsa.Source) (KemSK : Type) where
  | edPublic (seed : RatchetChain)
  | convertedPublic (seed : RatchetChain)
  | scalarPublic (scalar : RatchetChain)
  | convertSeed (seed : RatchetChain)
  | convertPublic (input : RatchetChain)
  | staticDh (seed peer : RatchetChain)
  | curveDh (scalar peer : RatchetChain)
  | root (input : pqxdh.RootKeyInput)
  | initial (second : Bool) (parent : RatchetChain)
  | ratchet (projection : Projection) (parent : RatchetChain)
  | decapsulate (secret : KemSK) (ciphertext : PqxdhKemIndCca.MlKem768Ciphertext)

abbrev Spec (source : RegistrationNativeMldsa.Source) (KemSK : Type) : OracleSpec (Request source KemSK) :=
  fun _ => Option (Value source KemSK)

def word (pool : List (Value source KemSK)) (index : Nat) : Option RatchetChain :=
  match pool[index]? with | some (.bytes bytes) => some bytes | _ => none

def rootInput (pool : List (Value source KemSK)) (index : Nat) : Option pqxdh.RootKeyInput :=
  match pool[index]? with | some (.input input) => some input | _ => none

def kemSecret (pool : List (Value source KemSK)) (index : Nat) : Option KemSK :=
  match pool[index]? with | some (.kem secret) => some secret | _ => none

def kemCiphertext (pool : List (Value source KemSK)) (index : Nat) : Option PqxdhKemIndCca.MlKem768Ciphertext :=
  match pool[index]? with | some (.ciphertext ciphertext) => some ciphertext | _ => none

/-- Six independently known raw32 operands assemble their literal complete192-byte input, retaining all byte aliases. -/
def join (first second third fourth fifth sixth : RatchetChain) : pqxdh.RootKeyInput :=
  ⟨⟨first.bytes.val ++ second.bytes.val ++ third.bytes.val ++ fourth.bytes.val ++ fifth.bytes.val ++ sixth.bytes.val, by
    simp only [List.length_append, Array.length_eq]
    decide⟩⟩

/-- Aligned source components reassemble the actual original input without an inverse or injectivity hypothesis. -/
theorem join_actual (input : pqxdh.RootKeyInput) :
    join (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input 0)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input 1)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input 2)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input 3)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input 4)
      (RegistrationNativePlatformPublicAdapterLiveDisclosureFreshness.rootInputBlock input 5) = input := by
  apply congrArg pqxdh.RootKeyInput.mk
  apply Subtype.ext
  simp only [List.append_assoc]
  have actual := RegistrationNativePlatformPublicAdapterLiveDisclosureReconstruction.components_bytes input
  norm_num only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.succ] at actual
  exact actual

def resolve (pool : List (Value source KemSK)) : Operation → Option (Request source KemSK)
  | .edPublic seed => (word pool seed).map .edPublic
  | .convertedPublic seed => (word pool seed).map .convertedPublic
  | .scalarPublic scalar => (word pool scalar).map .scalarPublic
  | .convertSeed seed => (word pool seed).map .convertSeed
  | .convertPublic input => (word pool input).map .convertPublic
  | .staticDh seed peer => do return .staticDh (← word pool seed) (← word pool peer)
  | .curveDh scalar peer => do return .curveDh (← word pool scalar) (← word pool peer)
  | .root input => (rootInput pool input).map .root
  | .components first second third fourth fifth sixth => do
    let a ← word pool first
    let b ← word pool second
    let c ← word pool third
    let d ← word pool fourth
    let e ← word pool fifth
    let f ← word pool sixth
    return .root (join a b c d e f)
  | .initial second parent => (word pool parent).map (.initial second)
  | .ratchet projection parent => (word pool parent).map (.ratchet projection)
  | .decapsulate secret ciphertext => do return .decapsulate (← kemSecret pool secret) (← kemCiphertext pool ciphertext)

def step (instruction : Instruction) (pool : List (Value source KemSK)) : OracleComp (Spec source KemSK) (List (Value source KemSK)) :=
  match resolve pool instruction.operation with
  | none => pure pool
  | some request => (fun answer => pool ++ answer.toList) <$> (Spec source KemSK).query request

/-- Source occurrence metadata affects provenance only, never known candidate operands or the oracle request. -/
theorem site_independent (first second : RootHandle) (operation : Operation) (pool : List (Value source KemSK)) :
    step ⟨first, operation⟩ pool = step ⟨second, operation⟩ pool := rfl

/-- A resolved instruction makes one explicit primitive request; failed operand lookup makes none. -/
theorem step_bound (instruction : Instruction) (pool : List (Value source KemSK)) :
    (step instruction pool).IsTotalQueryBound 1 := by
  cases found : resolve pool instruction.operation with
  | none => simp only [step, found]; trivial
  | some request =>
    simp only [step, found]
    rw [map_eq_bind_pure_comp]
    exact ⟨by change 0 < 1; omega, fun _ => trivial⟩

/-- Every primitive answer, including rejection, grows the known pool by at most one value. -/
theorem step_length (instruction : Instruction) (pool after : List (Value source KemSK))
    (supported : after ∈ support (step instruction pool)) : after.length ≤ pool.length + 1 := by
  cases found : resolve pool instruction.operation with
  | none =>
    simp only [step, found, support_pure, Set.mem_singleton_iff] at supported
    rw [supported]
    omega
  | some request =>
    simp only [step, found, support_map] at supported
    obtain ⟨answer, _replied, same⟩ := supported
    rw [← same, List.length_append]
    cases answer <;> simp

def program : List Instruction → List (Value source KemSK) → OracleComp (Spec source KemSK) (List (Value source KemSK))
  | [], pool => pure pool
  | instruction :: tail, pool => do
    let next ← step instruction pool
    program tail next

/-- The complete adaptive primitive continuation retains one request per instruction, including all rejected operand and primitive replies. -/
theorem program_bound (instructions : List Instruction) (pool : List (Value source KemSK)) :
    (program instructions pool).IsTotalQueryBound instructions.length := by
  induction instructions generalizing pool with
  | nil => trivial
  | cons instruction tail ih =>
    simpa only [program, List.length_cons, Nat.add_comm] using
      isTotalQueryBound_bind (step_bound instruction pool) (fun next => ih next)

/-- The complete finite evaluator cannot manufacture an unbounded candidate list under arbitrary primitive replies. -/
theorem program_length (instructions : List Instruction) (pool after : List (Value source KemSK))
    (supported : after ∈ support (program instructions pool)) : after.length ≤ pool.length + instructions.length := by
  induction instructions generalizing pool with
  | nil =>
    simp only [program, support_pure, Set.mem_singleton_iff] at supported
    rw [supported]
    exact Nat.le_refl _
  | cons instruction tail ih =>
    simp only [program, mem_support_bind_iff] at supported
    obtain ⟨next, reached, continued⟩ := supported
    have size := step_length instruction pool next reached
    have rest := ih next continued
    simp only [List.length_cons]
    omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.site_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.site_independent

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.step_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.step_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.step_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.step_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.program_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.program_bound

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.program_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.program_length

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.join_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureKnownRecipe.join_actual
