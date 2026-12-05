-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalStageFold
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterFinishSourceLogProgram
/-! The actual complete Finish source program appends only neutral Stage observations inside its callback. Folding those stages preserves its literal Rust reply, every base-monad effect and the earlier archival boundary capture jointly. This is a local source instrumentation theorem, not an equality with a legacy disclosure runtime. -/
open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral
open BeaconcryptCore.Refinement
open AdapterPublicWrapperRustT (RustT)
open AdapterPublicWrapperRequestMonad
open RegistrationNativeBeaconFrontend (Trusted)
open RegistrationNativePlatformPublicAdapterSourceTrace (Stage)
variable {n : Nat} {I KemSK Log T A B : Type} {base : OracleSpec I} {mlSource : RegistrationNativeMldsa.Source}
variable {m : Type → Type} [Monad m] [LawfulMonad m]

private theorem lift_fold (fold : List Log → T) (work : m A) (past : List Log) :
    (Prod.map id fold) <$> (StateT.lift work : StateT (List Log) m A).run past =
      (fun value => (value, fold past)) <$> work := by
  simp only [StateT.run, StateT.lift, bind_pure_comp, Functor.map_map]
  rfl

private theorem pure_fold (fold : List Log → T) (value : A) (past : List Log) :
    (Prod.map id fold) <$> (pure value : StateT (List Log) m A).run past =
      (fun value => (value, fold past)) <$> (pure value : m A) := by
  simp only [StateT.run_pure, map_pure]
  rfl

private theorem bind_fold (fold : List Log → T) (work : StateT (List Log) m A) (plain : m A)
    (next : A → StateT (List Log) m B) (plainNext : A → m B)
    (first : ∀ past, (Prod.map id fold) <$> work.run past = (fun value => (value, fold past)) <$> plain)
    (later : ∀ value past, (Prod.map id fold) <$> (next value).run past =
      (fun answer => (answer, fold past)) <$> plainNext value) (past : List Log) :
    (Prod.map id fold) <$> (work >>= next).run past =
      (fun answer => (answer, fold past)) <$> (plain >>= plainNext) := by
  simp only [StateT.run_bind, map_bind, later]
  have law := congrArg (fun action => action >>= fun packet =>
    (fun answer => (answer, packet.2)) <$> plainNext packet.1) (first past)
  simpa only [bind_map_left, map_bind, Functor.map_map, Prod.map_def, id_eq] using law

private theorem map_fold (fold : List Log → T) (observe : A → B)
    (work : StateT (List Log) m A) (plain : m A)
    (same : ∀ past, (Prod.map id fold) <$> work.run past = (fun value => (value, fold past)) <$> plain)
    (past : List Log) :
    (Prod.map id fold) <$> (observe <$> work).run past =
      (fun answer => (answer, fold past)) <$> (observe <$> plain) := by
  have law := congrArg (fun action => (fun packet => (observe packet.1, packet.2)) <$> action) (same past)
  simpa only [StateT.run_map, Functor.map_map, Prod.map_def, id_eq] using law

variable (setup : PqxdhServerAuthExperiment.Setup base KemSK) (wire : RegistrationNativeWire.Wire)
variable (trusted : QueryImpl (Trusted n KemSK) m) (note : Stage → Log) (fold : List Log → T)
variable (neutral : ∀ past stage, fold (past ++ [note stage]) = fold past)

include neutral in
theorem firstRecord (initial : registration.BeaconInitialKdf) (past : List Log) :
    (Prod.map id fold) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.firstRecord setup wire trusted note initial).run past =
      (fun answer => (answer, fold past)) <$>
        simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
          (RegistrationBeaconRecordExecutor.fromInitial initial) := by
  simp only [RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.firstRecord, StateT.run,
    Functor.map_map, Prod.map_apply, id_eq, neutral]

include neutral in
theorem code (agreed : agreement.BeaconAgreement) (past : List Log) :
    (Prod.map id fold) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.code setup wire trusted note agreed).run past =
      (fun answer => (answer, fold past)) <$>
        simulateQ (RegistrationNativePlatformSdkFinishDictionaries.record setup wire trusted)
          (RegistrationBeaconRecordExecutor.begin agreed) := by
  unfold RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.code
    RegistrationBeaconRecordExecutor.begin RegistrationBeaconRecordExecutor.continueWith
  cases registration.begin_beacon_completion agreed with
  | ok initial => exact firstRecord setup wire trusted note fold neutral initial past
  | fail error | div => exact pure_fold fold _ past

variable [material : PublicWrapperPlatform.Material] [platform : PublicWrapperPlatform.Platform]
variable [ed : AdapterInitEdPrimitive.Operations] [PublicWrapperPlatform.CryptoOperations]
variable [crypto : CryptoOperations (RustT m)]

include neutral in
omit platform [PublicWrapperPlatform.CryptoOperations] crypto in
theorem suffix (self : beaconcrypt_public_wrapper.beacon.Beacon) (effect : agreement.AgreementEffect)
    (past : List Log) :
    (Prod.map id fold) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.suffix setup wire trusted note self effect).run past =
      (fun answer => (answer, fold past)) <$>
        RegistrationNativePlatformSdkFinishSourceProgram.suffix setup wire trusted self effect := by
  cases effect with
  | Rejected optional => cases optional <;> exact pure_fold fold _ past
  | BeaconComplete agreed => exact map_fold fold _ _ _ (code setup wire trusted note fold neutral agreed) past
  | _ => exact pure_fold fold _ past

variable (view : AdapterPublicWrapperState.MaterialView mlSource KemSK)
variable (model : AdapterPublicAgreementCommonModel.Model (m := m) setup view)

include neutral in
omit platform [PublicWrapperPlatform.CryptoOperations] in
theorem accepted (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (authenticated : registration.AuthenticatedResponse) (past : List Log) :
    (Prod.map id fold) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.accepted setup wire trusted note view model
        self prekey oneTime kem authenticated).run past =
      (fun answer => (answer, fold past)) <$>
        RegistrationNativePlatformSdkFinishSourceProgram.accepted setup wire trusted view model
          self prekey oneTime kem authenticated := by
  apply bind_fold fold _ _ _ _ (lift_fold fold _) _ past
  intro reply current
  cases reply with
  | fail error | div => exact pure_fold fold _ current
  | ok effect => exact suffix setup wire trusted note fold neutral self effect current

include neutral in
omit platform [PublicWrapperPlatform.CryptoOperations] in
theorem afterAuthentication (self : beaconcrypt_public_wrapper.beacon.Beacon)
    (prekey oneTime : beaconcrypt_crypto.crypto_kx.KeyPair) (kem : beaconcrypt_crypto.crypto_kem.mlkem768.KeyPair)
    (reply : RustM RegistrationResponseExecutor.ResponseResult) (past : List Log) :
    (Prod.map id fold) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.afterAuthentication setup wire trusted note view model
        self prekey oneTime kem reply).run past =
      (fun answer => (answer, fold past)) <$>
        RegistrationNativePlatformSdkFinishSourceProgram.after setup wire trusted view model
          self prekey oneTime kem reply := by
  cases reply with
  | fail error | div => exact pure_fold fold _ past
  | ok result => cases result with
    | Err control => cases control <;> exact pure_fold fold _ past
    | Ok authenticated => exact accepted setup wire trusted note fold neutral view model self prekey oneTime kem authenticated past

include neutral in
omit platform [PublicWrapperPlatform.CryptoOperations] in
theorem program (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8) (past : List Log) :
    (Prod.map id fold) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program setup wire trusted note view model self input).run past =
      (fun answer => (answer, fold past)) <$>
        RegistrationNativePlatformSdkFinishSourceProgram.program setup wire trusted view model self input := by
  unfold RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program
    RegistrationNativePlatformSdkFinishSourceProgram.program
  cases phase : self.state with
  | InitSent pending prekey oneTime kem =>
    cases aborted : pending.aborted_state with
    | fail error | div => simp only [aborted]; exact pure_fold fold _ past
    | ok control =>
      simp only [aborted]
      exact bind_fold fold _ _ _ _ (lift_fold fold _)
        (afterAuthentication setup wire trusted note fold neutral view model _ _ _ _) past
  | _ => exact pure_fold fold _ past

section ClassicalCapture
variable {R P : Type}
open RegistrationNativePlatformPublicAdapterSourceEvents (Event)
open RegistrationNativePlatformPublicAdapterArchivalCapture (capture)

omit [PublicWrapperPlatform.CryptoOperations] in
/-- Every actual Finish branch preserves earlier archival boundary capture jointly with the original complete source result and all underlying state effects. -/
theorem capture_program (self : beaconcrypt_public_wrapper.beacon.Beacon) (input : Slice U8)
    (past : RegistrationNativePlatformPublicAdapterSourceEvents.Log n KemSK R P) :
    (Prod.map id (capture view)) <$>
      (RegistrationNativePlatformPublicAdapterFinishSourceLogProgram.program setup wire trusted Event.stage view model self input).run past =
      (fun answer => (answer, capture view past)) <$>
        RegistrationNativePlatformSdkFinishSourceProgram.program setup wire trusted view model self input := by
  apply program setup wire trusted Event.stage (capture view) _ view model self input past
  intro previous stage
  simpa only [List.map_cons, List.map_nil] using
    RegistrationNativePlatformPublicAdapterArchivalStageFold.capture_stages view previous [stage]
end ClassicalCapture

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.firstRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.firstRecord

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.code

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.suffix

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.accepted

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.afterAuthentication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.afterAuthentication

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.program

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.capture_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterArchivalFinishNeutral.capture_program
