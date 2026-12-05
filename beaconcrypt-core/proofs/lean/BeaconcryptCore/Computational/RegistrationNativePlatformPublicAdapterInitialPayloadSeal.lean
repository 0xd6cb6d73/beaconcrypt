-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformSourceSealLower
import BeaconcryptCore.Computational.RegistrationNativePlatformOrdinarySourceNative
import BeaconcryptCore.Refinement.AdapterSealJoinBytes
/-! A source seal normal form exposes the actual fallible prefix allocation and an AEAD leaf without key or nonce operands. The real interpreter owns the key. This is a local compiler interface; CTX replacement and complete adaptive source transport remain separate proofs. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal
open BeaconcryptCore.Refinement
variable {m :Type→Type} [Monad m] {E :Type}

inductive Request where
  | reserve (before :alloc.vec.Vec U8) (capacity :Usize)
  | aead (plaintext :Slice U8) (associated :Std.Array U8 151#usize)

abbrev Spec (E :Type) :OracleSpec Request
  | .reserve _ _=>RustM (core.result.Result Unit E)
  | .aead _ _=>RustM AdapterSealNative.Output

def continuePlaintext (result :RustM (Option (alloc.vec.Vec U8)))
    (next :Slice U8→m (RustM AdapterSealNative.Output)) :m (RustM AdapterSealNative.Output) :=
  match result with
  | .fail error=>pure (.fail error)
  | .div=>pure .div
  | .ok none=>pure (.ok .None)
  | .ok (some plaintext)=>next plaintext

/-- All source prefix joining remains literal extracted code, including failure, divergence and capacity refusal. -/
def normal (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (encrypt :Slice U8→Std.Array U8 151#usize→m (RustM AdapterSealNative.Output))
    (associated :Std.Array U8 151#usize)
    (plaintext :record_effects.SealPlaintextRequest) :m (RustM AdapterSealNative.Output) :=
  match plaintext with
  | .Single bytes=>encrypt bytes associated
  | .Prefixed header application=>do
    let result←(AdapterSealJoinBytes.join allocation (Std.Array.to_slice header) application).run
    continuePlaintext result (fun bytes=>encrypt bytes associated)

/-- The executable normal-form client contains neither key nor nonce bytes and no primitive-key object. -/
def program (E :Type) (associated :Std.Array U8 151#usize)
    (plaintext :record_effects.SealPlaintextRequest) :OracleComp (Spec E) (RustM AdapterSealNative.Output) :=
  normal (fun before capacity=>(Spec E).query (.reserve before capacity))
    (fun bytes ad=>(Spec E).query (.aead bytes ad)) associated plaintext

section Real
variable [primitive :AdapterSealPrimitive.Operations]

def encrypt (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure :primitive.Error)
    (key :Std.Array U8 32#usize) (nonce :Std.Array U8 12#usize)
    (plaintext :Slice U8) (associated :Std.Array U8 151#usize) :m (RustM AdapterSealNative.Output) :=
  pure (AdapterSealNative.finish (.ok (RegistrationNativePlatformSourceSeal.detached failure
    (some (source.crypto.aeadSeal (PqxdhRefinement.absBytes key) (PqxdhRefinement.absBytes nonce)
      (PqxdhRefinement.absBytes associated) (TranscriptAuthParts.absSlice plaintext))))))

def handler (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (failure :primitive.Error)
    (key :Std.Array U8 32#usize) (nonce :Std.Array U8 12#usize)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E))) :QueryImpl (Spec E) m
  | .reserve before capacity=>allocation before capacity
  | .aead plaintext associated=>encrypt source failure key nonce plaintext associated

variable [LawfulMonad m]

/-- The actual fixed-two source join reaches exactly the same allocator and ordered copies under its literal request interpretation. -/
theorem joined_source (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView) (failure :primitive.Error)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (first second :Slice U8) (capacity :Usize)
    (length :first.val.length+second.val.length=capacity.val) :
    simulateQ (RegistrationNativePlatformSourceSealLower.handler source view failure allocation)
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
    RegistrationNativePlatformSourceSealLower.handler,RegistrationNativePlatformSourceSeal.reserve,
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
theorem joined_source_total (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView) (failure :primitive.Error)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E))) (first second :Slice U8) :
    simulateQ (RegistrationNativePlatformSourceSealLower.handler source view failure allocation)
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
    exact joined_source source view failure allocation first second capacity length

/-- The literal source Single branch reaches this key-free client's one AEAD leaf under the existing conversion contract. -/
theorem single_source (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView)
    (converted :RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure :primitive.Error)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (key :Std.Array U8 32#usize) (nonce :Std.Array U8 12#usize)
    (associated :Std.Array U8 151#usize) (plaintext :Slice U8) :
    RegistrationNativePlatformSourceSealLower.sealing source view failure allocation ⟨key,nonce,associated,.Single plaintext⟩=
      encrypt source failure key nonce plaintext associated :=by
  obtain ⟨nativeKey,keyRun,keyView⟩:=converted.key key
  obtain ⟨nativeNonce,nonceRun,nonceView⟩:=converted.nonce nonce
  simp only [RegistrationNativePlatformSourceSealLower.sealing,AdapterSealNative.execute,
    AdapterSealRequestMonad.Lifted.key,AdapterSealRequestMonad.Lifted.nonce,
    AdapterRecordRequestMonad.liftRust,core.convert.Into.Blanket.into,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Key.Insts.CoreConvertFromArrayU832,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Nonce.Insts.CoreConvertFromArrayU812,
    keyRun,nonceRun,AdapterSealNative.continueWith,AdapterSealNative.aead,
    simulateQ_map,simulateQ_spec_query,RegistrationNativePlatformSourceSealLower.handler,map_pure]
  simp only [RegistrationNativePlatformSourceSeal.input,keyView,nonceView,encrypt]
  rfl

/-- The literal source Prefixed branch preserves its stateful allocation and reaches the same key-free AEAD leaf. -/
theorem prefixed_source (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView)
    (converted :RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure :primitive.Error)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (key :Std.Array U8 32#usize) (nonce :Std.Array U8 12#usize)
    (associated :Std.Array U8 151#usize) (header :Std.Array U8 8#usize) (application :Slice U8) :
    RegistrationNativePlatformSourceSealLower.sealing source view failure allocation ⟨key,nonce,associated,.Prefixed header application⟩=
      normal allocation (encrypt source failure key nonce) associated (.Prefixed header application) :=by
  obtain ⟨nativeKey,keyRun,keyView⟩:=converted.key key
  obtain ⟨nativeNonce,nonceRun,nonceView⟩:=converted.nonce nonce
  simp only [RegistrationNativePlatformSourceSealLower.sealing,AdapterSealNative.execute,
    AdapterSealRequestMonad.Lifted.key,AdapterSealRequestMonad.Lifted.nonce,
    AdapterRecordRequestMonad.liftRust,core.convert.Into.Blanket.into,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Key.Insts.CoreConvertFromArrayU832,
    beaconcrypt_crypto.crypto_aead.chacha20poly1305_ietf.Nonce.Insts.CoreConvertFromArrayU812,
    keyRun,nonceRun,AdapterSealNative.continueWith,AdapterSealNative.joined,simulateQ_bind,normal]
  rw [joined_source_total source view failure allocation]
  apply bind_congr
  intro result
  cases result with
  | fail error=>rfl
  | div=>rfl
  | ok optional=>
    cases optional with
    | none=>rfl
    | some plaintext=>
      simp only [AdapterSealNative.aead,simulateQ_map,simulateQ_spec_query,
        RegistrationNativePlatformSourceSealLower.handler,map_pure,continuePlaintext,
        RegistrationNativePlatformSourceSeal.input,keyView,nonceView,encrypt]
      rfl

/-- Interpreting the executable client's allocator preserves the exact join, including overflow before any query. -/
theorem joined_program (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (failure :primitive.Error) (key :Std.Array U8 32#usize) (nonce :Std.Array U8 12#usize)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E))) (first second :Slice U8) :
    simulateQ (handler source failure key nonce allocation)
      (AdapterSealJoinBytes.join (fun before capacity=>((Spec E).query (.reserve before capacity) :OracleComp (Spec E) _)) first second).run=
      (AdapterSealJoinBytes.join allocation first second).run :=by
  obtain ⟨addition,run,size⟩:=Transport.checked_add_exact first.len second.len
  cases addition with
  | none=>
    have addFirst:=FrameCodecWriteBytes.checked_add_some 0#usize first.len first.len (by simp only [UScalar.ofNatCore_val_eq,Nat.zero_add])
    have indices:=AdapterSealFixedParts.indices2 first second
    simp only [AdapterSealJoinBytes.join,AdapterSealJoinRequestExtraction.join,
      AdapterSealJoinRequestMonad.Lifted.index,AdapterSealJoinRequestMonad.Lifted.len,
      AdapterSealJoinRequestMonad.Lifted.checkedAdd,AdapterSealJoinRequestMonad.Lifted.branch,
      indices.1,indices.2,AdapterPublicWrapperRustT.RustT.run_bind,AdapterPublicWrapperRustT.RustT.run_liftRust,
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
    rw [AdapterSealJoinBytes.join_run _ first second capacity length,
      AdapterSealJoinBytes.join_run _ first second capacity length]
    simp only [simulateQ_bind,simulateQ_spec_query,handler,simulateQ_pure]

/-- The key-free executable request program denotes exactly the normalized real source seal. -/
theorem program_real (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (failure :primitive.Error) (key :Std.Array U8 32#usize) (nonce :Std.Array U8 12#usize)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (associated :Std.Array U8 151#usize)
    (plaintext :record_effects.SealPlaintextRequest) :
    simulateQ (handler source failure key nonce allocation) (program E associated plaintext)=
      normal allocation (encrypt source failure key nonce) associated plaintext :=by
  cases plaintext with
  | Single bytes=>simp only [program,normal,simulateQ_spec_query,handler]
  | Prefixed header application=>
    simp only [program,normal,simulateQ_bind,joined_program]
    apply bind_congr
    intro result
    cases result with
    | fail error=>rfl
    | div=>rfl
    | ok optional=>cases optional <;> simp only [continuePlaintext,simulateQ_pure,simulateQ_spec_query,handler]

/-- The complete current source sealing callback is the constructed client under its real material-owning interpreter, with no supplied source equality. -/
theorem source_program (source :PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource)
    (view :RegistrationNativePlatformSourceSeal.KeyView)
    (converted :RegistrationNativePlatformOrdinarySourceNative.Conversion view) (failure :primitive.Error)
    (allocation :alloc.vec.Vec U8→Usize→m (RustM (core.result.Result Unit E)))
    (request :record_effects.AeadSealRequest) :
    RegistrationNativePlatformSourceSealLower.sealing source view failure allocation request=
      simulateQ (handler source failure request.key request.nonce allocation)
        (program E request.associated_data request.plaintext) :=by
  rw [program_real]
  rcases request with ⟨key,nonce,associated,plaintext⟩
  cases plaintext with
  | Single bytes=>exact single_source source view converted failure allocation key nonce associated bytes
  | Prefixed header application=>exact prefixed_source source view converted failure allocation key nonce associated header application

end Real
end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.single_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.single_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.joined_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.joined_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.prefixed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.prefixed_source

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.joined_source_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.joined_source_total

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.joined_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.joined_program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.program_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.program_real

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.source_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadSeal.source_program
