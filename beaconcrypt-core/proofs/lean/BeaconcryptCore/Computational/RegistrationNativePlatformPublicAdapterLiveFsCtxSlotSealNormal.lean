-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal
import BeaconcryptCore.Computational.FullOutputValidationValueGuards

/-! The literal native sealing dispatcher is normalized with its actual stateful allocator and an arbitrary effectful native AEAD reply. No native counter, cache, marker, platform effect or Rust outcome is projected away. Actual configuration conversion contracts are used only at the later key/nonce boundary. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal
open BeaconcryptCore.Refinement
variable [primitive : AdapterSealPrimitive.Operations]
variable {m : Type → Type} [Monad m] [LawfulMonad m] {E : Type}

/-- This is the actual native request interface with arbitrary reached allocator and AEAD effects retained as callback data. -/
def handler (view : RegistrationNativePlatformSourceSeal.KeyView)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m)
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply) :
    QueryImpl (AdapterSealNative.Spec E) m
  | .reserve before capacity => RegistrationNativePlatformSourceSeal.reserve allocation before capacity
  | .aead plaintext associated nonce key =>
      aead (RegistrationNativePlatformSourceSeal.input view plaintext associated nonce key)

/-- The actual fixed-two source join reaches exactly the same allocator and ordered copies under its literal request interpretation. -/
theorem joined (view :RegistrationNativePlatformSourceSeal.KeyView)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply)
    (first second :Slice U8) (capacity :Usize)
    (length :first.val.length+second.val.length=capacity.val) :
    simulateQ (handler view allocation aead)
      (simulateQ AdapterSealNative.native
        (AdapterSealRequestMonad.Lifted.join (E:=E) (m:=AdapterSealRequestMonad.Program E)
          (Std.Array.make 2#usize [first,second])).run)=
      (AdapterSealJoinBytes.join allocation first second).run :=by
  rw [AdapterSealJoinBytes.join_run allocation first second capacity length]
  have addFirst:=FrameCodecWriteBytes.checked_add_some 0#usize first.len first.len (by simp only [UScalar.ofNatCore_val_eq,Nat.zero_add])
  have addSecond:=FrameCodecWriteBytes.checked_add_some first.len second.len capacity (by simpa only [Slice.len_val,Slice.length] using length)
  have indices:=AdapterSealFixedParts.indices2 first second
  simp only [AdapterSealRequestMonad.Lifted.join,AdapterSealJoinRequestExtraction.join,
    AdapterSealJoinRequestMonad.Lifted.index,AdapterSealJoinRequestMonad.Lifted.len,
    AdapterSealJoinRequestMonad.Lifted.checkedAdd,AdapterSealJoinRequestMonad.Lifted.branch,
    AdapterSealJoinRequestMonad.Lifted.new,indices.1,indices.2,
    AdapterSealRequestMonad.Program.run_bind,AdapterSealRequestMonad.Program.run_lift,
    pure_bind,core.slice.Slice.len,rust_primitives.slice.slice_length,addFirst,addSecond,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
    alloc.vec.Vec.new,rust_primitives.sequence.seq_empty,bind_tc_ok]
  simp only [AdapterSealRequestMonad.Operations.reserve,AdapterSealRequestMonad.Program.query,
    simulateQ_bind,simulateQ_spec_query,AdapterSealNative.native,
    handler,RegistrationNativePlatformSourceSeal.reserve,
    bind_map_left]
  apply bind_congr
  intro result
  cases result with
  | fail error=>simp only [bind_tc_fail,simulateQ_pure]
  | div=>simp only [bind_tc_div,simulateQ_pure]
  | ok reply=>
    cases reply with
    | Err error=>
      simp only [bind_tc_ok,AdapterSealJoinRequestMonad.Lifted.resultOk,
        core.result.Result.ok,AdapterSealRequestMonad.Program.run_lift,pure_bind,
        AdapterSealJoinRequestMonad.Lifted.fromResidual,simulateQ_pure]
      rfl
    | Ok success=>
      have firstCopy:alloc.vec.Vec.extend_from_slice core.U8.Insts.CoreCloneClone (Slice.new U8) first=.ok first :=
        AdapterByteVector.extend_bytes (Slice.new U8) first (by simpa only [Slice.new,List.length_nil,Nat.zero_add] using first.property)
      have secondCopy:=AdapterByteVector.extend_bytes first second (by scalar_tac)
      simp only [bind_tc_ok,AdapterSealJoinRequestMonad.Lifted.resultOk,
        core.result.Result.ok,AdapterSealRequestMonad.Program.run_lift,pure_bind,
        AdapterSealJoinRequestMonad.Lifted.extend,AdapterSealRequestMonad.Program.run_bind,
        AdapterSealRequestMonad.Program.run_pure,firstCopy,secondCopy,simulateQ_pure]

/-- The source join normal form is total: overflowing lengths refuse before allocation as in the extracted source. -/
theorem joined_total (view :RegistrationNativePlatformSourceSeal.KeyView)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply) (first second :Slice U8) :
    simulateQ (handler view allocation aead)
      (simulateQ AdapterSealNative.native
        (AdapterSealRequestMonad.Lifted.join (E:=E) (m:=AdapterSealRequestMonad.Program E)
          (Std.Array.make 2#usize [first,second])).run)=
      (AdapterSealJoinBytes.join allocation first second).run :=by
  obtain ⟨addition,run,size⟩:=Transport.checked_add_exact first.len second.len
  cases addition with
  | none=>
    have addFirst:=FrameCodecWriteBytes.checked_add_some 0#usize first.len first.len (by simp only [UScalar.ofNatCore_val_eq,Nat.zero_add])
    have indices:=AdapterSealFixedParts.indices2 first second
    simp only [AdapterSealRequestMonad.Lifted.join,AdapterSealJoinBytes.join,AdapterSealJoinRequestExtraction.join,
      AdapterSealJoinRequestMonad.Lifted.index,AdapterSealJoinRequestMonad.Lifted.len,
      AdapterSealJoinRequestMonad.Lifted.checkedAdd,AdapterSealJoinRequestMonad.Lifted.branch,
      indices.1,indices.2,AdapterSealRequestMonad.Program.run_bind,AdapterSealRequestMonad.Program.run_lift,
      AdapterPublicWrapperRustT.RustT.run_bind,AdapterPublicWrapperRustT.RustT.run_liftRust,
      pure_bind,core.slice.Slice.len,rust_primitives.slice.slice_length,addFirst,run,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch,
      AdapterSealJoinRequestMonad.Lifted.fromResidual,simulateQ_pure]
  | some capacity=>
    have length:first.val.length+second.val.length=capacity.val:=by
      simp only [Transport.absLength,Slice.len_val,Slice.length] at size
      split at size
      · exact (Option.some.inj size).symm
      · contradiction
    exact joined view allocation aead first second capacity length


/-- The concrete converted bytes are passed to the same effectful AEAD callback; its complete monadic poststate is retained. -/
def encrypt
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (plaintext : Slice U8) (associated : Std.Array U8 151#usize) :
    m (RustM AdapterSealNative.Output) :=
  AdapterSealNative.finish <$> aead
    ⟨PqxdhRefinement.absBytes key, PqxdhRefinement.absBytes nonce,
      PqxdhRefinement.absBytes associated, TranscriptAuthParts.absSlice plaintext⟩

/-- The actual Single dispatcher reaches one effectful AEAD with the original converted bytes. -/
theorem single (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m)
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (associated : Std.Array U8 151#usize) (plaintext : Slice U8) :
    simulateQ (handler view allocation aead)
      (AdapterSealNative.execute E ⟨key,nonce,associated,.Single plaintext⟩) =
      encrypt aead key nonce plaintext associated := by
  obtain ⟨nativeKey,keyRun,keyView⟩ := converted.key key
  obtain ⟨nativeNonce,nonceRun,nonceView⟩ := converted.nonce nonce
  simp only [AdapterSealNative.execute,
    AdapterSealRequestMonad.Lifted.key, AdapterSealRequestMonad.Lifted.nonce,
    AdapterRecordRequestMonad.liftRust, core.convert.Into.Blanket.into,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Key.Insts.CoreConvertFromArrayU832,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Nonce.Insts.CoreConvertFromArrayU812,
    keyRun,nonceRun,AdapterSealNative.continueWith,AdapterSealNative.aead,
    simulateQ_map,simulateQ_spec_query,handler]
  simp only [RegistrationNativePlatformSourceSeal.input,keyView,nonceView,encrypt]
  rfl

/-- The actual Prefixed dispatcher preserves every allocation outcome and invokes the same effectful AEAD only after successful joining. -/
theorem prefixed (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m)
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (associated : Std.Array U8 151#usize) (header : Std.Array U8 8#usize) (application : Slice U8) :
    simulateQ (handler view allocation aead)
      (AdapterSealNative.execute E ⟨key,nonce,associated,.Prefixed header application⟩) =
      RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal allocation
        (encrypt aead key nonce) associated (.Prefixed header application) := by
  obtain ⟨nativeKey,keyRun,keyView⟩ := converted.key key
  obtain ⟨nativeNonce,nonceRun,nonceView⟩ := converted.nonce nonce
  simp only [AdapterSealNative.execute,
    AdapterSealRequestMonad.Lifted.key,AdapterSealRequestMonad.Lifted.nonce,
    AdapterRecordRequestMonad.liftRust,core.convert.Into.Blanket.into,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Key.Insts.CoreConvertFromArrayU832,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Nonce.Insts.CoreConvertFromArrayU812,
    keyRun,nonceRun,AdapterSealNative.continueWith,AdapterSealNative.joined,simulateQ_bind,
    RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal]
  rw [joined_total view allocation aead]
  apply bind_congr
  intro result
  cases result with
  | fail error => rfl
  | div => rfl
  | ok optional =>
      cases optional with
      | none => rfl
      | some plaintext =>
          simp only [AdapterSealNative.aead,simulateQ_map,simulateQ_spec_query,handler,
            RegistrationNativePlatformPublicAdapterInitialPayloadSeal.continuePlaintext,
            RegistrationNativePlatformSourceSeal.input,keyView,nonceView,encrypt]
          rfl

/-- The complete source dispatcher normalizes in the full lawful monad, with no supplied callback-source or poststate equation. -/
theorem execute (view : RegistrationNativePlatformSourceSeal.KeyView)
    (converted : RegistrationNativePlatformOrdinarySourceNative.Conversion view)
    (allocation : RegistrationNativePlatformSourceSeal.Allocation E m)
    (aead : RawCtxSourceSeal.AeadInput → m AdapterSealNative.NativeReply)
    (request : record_effects.AeadSealRequest) :
    simulateQ (handler view allocation aead) (AdapterSealNative.execute E request) =
      RegistrationNativePlatformPublicAdapterInitialPayloadSeal.normal allocation
        (encrypt aead request.key request.nonce) request.associated_data request.plaintext := by
  rcases request with ⟨key,nonce,associated,plaintext⟩
  cases plaintext with
  | Single bytes => exact single view converted allocation aead key nonce associated bytes
  | Prefixed header application => exact prefixed view converted allocation aead key nonce associated header application


end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.handler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.handler

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.joined' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.joined

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.joined_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.joined_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.encrypt

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.single

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.prefixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.prefixed

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.execute

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.execute includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.single, BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.prefixed]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.handler includes [
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal.reserve,
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSeal.input]

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveFsCtxSlot.NativeSeal.execute excludes [
  BeaconcryptCore.Computational.RegistrationNativePlatformSourceSealLower.handler]
