-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial
/-! A literal finite schedule for source-level forward-secrecy controls gives both directional chains three distinct message keys and a later chain. All initial64 and ordinary76 values come from the same actual HMAC. These functional paths are preparation for initialized source controls; byte-distinct labels alone do not prove semantic freshness or a nonempty adapter run. -/
open OracleComp OracleSpec
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths
open PqxdhSecretInputKdf
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac
open RegistrationNativePlatformPublicAdapterLiveDisclosureControlSchedule

def word (tag : UInt8) : RootOutput := List.Vector.replicate 32 tag

private theorem word_eq (a b : UInt8) : word a = word b ↔ a = b := by
  constructor
  · intro same
    have head := congrArg (fun value : RootOutput => value.toList.head?) same
    change some a = some b at head
    exact Option.some.inj head
  · exact congrArg word

def root : RootOutput := word 10

def server0 : RootOutput := word 20
def server1 : RootOutput := word 22
def server2 : RootOutput := word 24
def server3 : RootOutput := word 26

def beacon0 : RootOutput := word 30
def beacon1 : RootOutput := word 32
def beacon2 : RootOutput := word 34
def beacon3 : RootOutput := word 36

def serverKey1 : RootOutput := word 40
def serverKey2 : RootOutput := word 42
def serverKey3 : RootOutput := word 44

def beaconKey1 : RootOutput := word 60
def beaconKey2 : RootOutput := word 62
def beaconKey3 : RootOutput := word 64

def entries : Entries := [
  (root, ⟨server0, beacon0⟩),
  (server0, ⟨serverKey1, server1⟩),
  (server1, ⟨serverKey2, server2⟩),
  (server2, ⟨serverKey3, server3⟩),
  (beacon0, ⟨beaconKey1, beacon1⟩),
  (beacon1, ⟨beaconKey2, beacon2⟩),
  (beacon2, ⟨beaconKey3, beacon3⟩)]

noncomputable def hmac (input : Pqxdh.Bytes) : HmacSha512 :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlHmac.hmac (lookup entries) input root

noncomputable def crypto (input : Pqxdh.Bytes) : Pqxdh.Crypto :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlCrypto.crypto (hmac input)

/-- The initializer and both complete directional paths are fixed by one finite first-match address cache. -/
theorem cells :
    lookup entries root = some ⟨server0, beacon0⟩ ∧
    lookup entries server0 = some ⟨serverKey1, server1⟩ ∧
    lookup entries server1 = some ⟨serverKey2, server2⟩ ∧
    lookup entries server2 = some ⟨serverKey3, server3⟩ ∧
    lookup entries beacon0 = some ⟨beaconKey1, beacon1⟩ ∧
    lookup entries beacon1 = some ⟨beaconKey2, beacon2⟩ ∧
    lookup entries beacon2 = some ⟨beaconKey3, beacon3⟩ := by
  simp [lookup, entries, root, server0, server1, server2, beacon0, beacon1, beacon2, word_eq]

/-- The source initializer uses the same root cell to obtain the two directional seeds. -/
theorem initial (input : Pqxdh.Bytes) (shape : input.length = 192) :
    Pqxdh.rootChains (crypto input) root.toList = (server0.toList, beacon0.toList) :=
  RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.initial (lookup entries)
    input shape root root _ cells.1

/-- The actual source Server chain advances through the registration record and both subsequent ordinary records. -/
theorem server_path (input : Pqxdh.Bytes) (shape : input.length = 192) :
    Pqxdh.nextChain (crypto input) server0.toList = server1.toList ∧
    Pqxdh.nextChain (crypto input) server1.toList = server2.toList ∧
    Pqxdh.nextChain (crypto input) server2.toList = server3.toList ∧
    Pqxdh.msgMaterial (crypto input) server1.toList = (serverKey2.toList, List.replicate 12 0) :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup entries) input shape root _ _ cells.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup entries) input shape root _ _ cells.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup entries) input shape root _ _ cells.2.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.material (lookup entries) input shape root _ _ cells.2.2.1⟩

/-- The opposite actual source chain also advances past its non-first ordinary record to a later retained chain. -/
theorem beacon_path (input : Pqxdh.Bytes) (shape : input.length = 192) :
    Pqxdh.nextChain (crypto input) beacon0.toList = beacon1.toList ∧
    Pqxdh.nextChain (crypto input) beacon1.toList = beacon2.toList ∧
    Pqxdh.nextChain (crypto input) beacon2.toList = beacon3.toList ∧
    Pqxdh.msgMaterial (crypto input) beacon1.toList = (beaconKey2.toList, List.replicate 12 0) :=
  ⟨RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup entries) input shape root _ _ cells.2.2.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup entries) input shape root _ _ cells.2.2.2.2.2.1,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.next (lookup entries) input shape root _ _ cells.2.2.2.2.2.2,
   RegistrationNativePlatformPublicAdapterLiveDisclosureControlMaterial.material (lookup entries) input shape root _ _ cells.2.2.2.2.2.1⟩

/-- The chosen later chains do not byte-alias either non-first message key or its immediate ancestor, across directions. -/
theorem distinct :
    server3 ≠ serverKey2 ∧ server3 ≠ beaconKey2 ∧ server3 ≠ server1 ∧ server3 ≠ beacon1 ∧
    beacon3 ≠ serverKey2 ∧ beacon3 ≠ beaconKey2 ∧ beacon3 ≠ server1 ∧ beacon3 ≠ beacon1 ∧
    serverKey2 ≠ beaconKey2 := by decide

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths
/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.cells

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.initial

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.server_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.server_path

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.beacon_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.beacon_path

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLiveDisclosureControlPaths.distinct
