-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger
/-! The actual key-free startup preserves the genuine unfiltered nonce flag and selected nonce journal on every supported path, including failure. -/
open OracleComp OracleSpec CoreModels Aeneas
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag
open PqxdhServerAuthExperiment (Setup)
open AdaptiveCtxDynamicKnownKeys (initialSource SourceState)
open RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient (Result client tracked)
open RegistrationNativePlatformPublicAdapterInitialPayloadComponentPublicFrame (erase)
variable {n : Nat} {I KemSK : Type} {base : OracleSpec I}
variable (setup : Setup base KemSK) (wire : RegistrationNativeWire.Wire) (route : RawCtxServerRouting.SenderDecoder)
    (source : RegistrationNativeMldsa.Source) (ensureInit : StateT Unit ProbComp Bool) (identityIndex : Nat)
    (serverKeyId : Aeneas.Std.U64) (identity : PqxdhJointIdentity.PublicIdentity)

private theorem map_support {X Y : Type} (work : ProbComp X) (left right : X → Y)
    (same : ∀ value ∈ support work, left value = right value) : left <$> work = right <$> work := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  exact OracleComp.bind_congr_of_forall_mem_support work fun value member => congrArg pure (same value member)

/-- Actual startup cannot raise the nonce-reuse flag or consume a selected nonce, regardless of constructor success. -/
theorem startup_clear (key : CtxRomAuth.CtxKey)
    (result : Result n source × RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.State)
    (supported : result ∈ support ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity)).run (initialSource,false))) :
    result.2.2 = false ∧ result.2.1.selected.1.usedNonces = [] := by
  exact RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsChallenger.unfiltered_free
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key _
    ((RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.private_free setup wire route source ensureInit identityIndex serverKeyId identity).of_imp
      RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceSessionsFinish.seal_private) _ result supported


/-- The actual startup jointly reproduces the tracked return, reached cache and full retained component, together with the genuine false nonce flag. -/
theorem startup_source (key : CtxRomAuth.CtxKey) :
    (fun result => (result.1,(erase result.2.1,result.2.2))) <$>
      (simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
        RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
        (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity)).run (initialSource,false) =
    (fun result => ((result.1,RegistrationNativePlatformPublicAdapterInitialPayloadKnownWorld.erase result.2),
      (erase (RegistrationNativePlatformPublicAdapterInitialPayloadLorJoinState.initialComponent result.2),false))) <$>
      tracked (n := n) setup wire route source ensureInit identityIndex serverKeyId identity := by
  have projected := RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered_program
    RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key
    (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity) (initialSource,false)
  have observed := congrArg (Functor.map (fun (result : Result n source × SourceState) => (result.1,(erase result.2,false)))) projected
  have actual := congrArg (Functor.map (fun (result : Result n source × SourceState) => (result.1,(result.2,false))))
    (RegistrationNativePlatformPublicAdapterInitialPayloadLorStartupClient.startup_source (n := n)
      setup wire route source ensureInit identityIndex serverKeyId identity RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode key)
  have cleared := map_support
    ((simulateQ (RegistrationNativePlatformPublicAdapterInitialPayloadNonceSource.unfiltered
      RegistrationNativePlatformPublicAdapterCtxTargetFraming.decode setup.source.crypto key)
      (client (n := n) setup wire route source ensureInit identityIndex serverKeyId identity)).run (initialSource,false))
    (fun result => (result.1,(erase result.2.1,result.2.2)))
    (fun result => (result.1,(erase result.2.1,false)))
    (fun result supported => by rw [(startup_clear setup wire route source ensureInit identityIndex serverKeyId identity key result supported).1])
  simp only [Functor.map_map,Prod.map_def,id_eq] at observed actual
  exact cleared.trans (observed.trans actual)

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_clear

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterInitialPayloadLorNonceCandidateStartupFlag.startup_source
