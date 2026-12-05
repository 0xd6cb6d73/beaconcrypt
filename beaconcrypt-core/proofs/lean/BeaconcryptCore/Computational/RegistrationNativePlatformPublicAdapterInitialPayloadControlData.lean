-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlAuthentication
/-! Exact byte conversions and arbitrary-length two-block HKDF expansion for the concrete source control. The expansion implements the same original toy HMAC used by its approved-shape source; no root-input injectivity or security property is imposed. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData
open BeaconcryptCore.Refinement
open ProtocolComposition (concreteByte)
open PqxdhRefinement (absBytes)
open PqxdhSecretInputKdf
open PqxdhHypothesisWitness (toyHmac hkdfOf)

/-- Source arrays preserve the complete byte vector at their literal machine width. -/
def array (width : Usize) (bytes : List.Vector UInt8 width.val) : Std.Array U8 width :=
  ⟨bytes.toList.map concreteByte, by simp only [List.length_map, List.Vector.toList_length]⟩

def vector (width : Usize) (bytes : Std.Array U8 width) : List.Vector UInt8 width.val :=
  ⟨absBytes bytes, by simp only [absBytes, List.length_map, bytes.property]⟩

def parse (width : Usize) (input : Slice U8) : core.result.Result (Std.Array U8 width) Unit :=
  if found : input.val.length = width.val then .Ok ⟨input.val, found⟩ else .Err ()

/-- A typed original array is accepted with its exact source representation. -/
theorem parse_array (width : Usize) (input : Std.Array U8 width) : parse width input.to_slice = .Ok input := by
  change (if found : input.val.length = width.val then core.result.Result.Ok (⟨input.val, found⟩ : Std.Array U8 width)
    else core.result.Result.Err ()) = core.result.Result.Ok input
  rw [dite_eq_left input.property]
  rfl

/-- The typed conversion preserves every vector byte. -/
theorem array_bytes (width : Usize) (bytes : List.Vector UInt8 width.val) : absBytes (array width bytes) = bytes.toList := by
  simp [array, absBytes, List.map_map, Function.comp_def]

/-- Converting actual source bytes back to their typed representation is exact. -/
theorem array_vector (width : Usize) (bytes : Std.Array U8 width) : array width (vector width bytes) = bytes := by
  apply Subtype.ext
  change (absBytes bytes).map concreteByte = bytes.val
  exact congrArg (fun input : Slice U8 => input.val) (AdapterPublicConcreteCodecs.input_roundtrip bytes.to_slice)

def expand (prk : HmacBlock) (info : Pqxdh.Bytes) (length : Nat) : Pqxdh.Bytes :=
  let first := toyHmac.eval prk (info ++ [1])
  let second := toyHmac.eval prk (first.toList ++ info ++ [2])
  (first.toList ++ second.toList ++ List.replicate length 0).take length

/-- Expanding the extracted original input gives the exact functional source output at every requested length. -/
theorem expanded (input info : Pqxdh.Bytes) (length : Nat) :
    expand (extract toyHmac input) info length = hkdfOf toyHmac input info length := rfl

/-- The source vector fits its actual requested machine width, including requests longer than the first two blocks. -/
theorem expand_length (prk : HmacBlock) (info : Pqxdh.Bytes) (length : Nat) :
    (expand prk info length).length = length := by
  simp only [expand, List.length_take, List.length_append, List.Vector.toList_length, List.length_replicate]
  omega

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.parse_array' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.parse_array

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array_bytes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array_bytes

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array_vector' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.array_vector

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.expanded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.expanded

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.expand_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadControlData.expand_length
