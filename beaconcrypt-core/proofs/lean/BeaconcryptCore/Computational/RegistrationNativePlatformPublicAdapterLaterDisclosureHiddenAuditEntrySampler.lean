-- SPDX-License-Identifier: 0BSD
import BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAuditEntryCoupling
import BeaconcryptCore.Computational.RegistrationNativeG3FirstTouchEager

open CoreModels Aeneas OracleComp OracleSpec
open Aeneas.Std hiding namespace core alloc
open RustM beaconcrypt_core ratchet ratchet.concrete
set_option autoImplicit false
set_option warningAsError true

/-! The original Message memo determines a first-touch allocator through explicit vector-to-list encoding. The finite prefix retains D2 positions, while overflow leaves the inner allocator unchanged and the actual outer memo retains the complete answer. -/
namespace BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit
open PqxdhRecordLiftInterface (Slot)
open RegistrationNativeSecretWord (Key)
open RegistrationNativePlatformPublicAdapterArchivalRootReferenceUniformMemo (message)
open RegistrationNativePlatformPublicAdapterLaterDisclosureEntryCallbacksState (State lookup remember)
open RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter (slotOf atomMessages)
variable {n : Nat} {mlSource : RegistrationNativeMldsa.Source} {KemSK P : Type}

/-- Encoding a fixed-length Message as its underlying bytes retains exact Message identity; it is not the larger secret-bearing family input. -/
theorem message_bytes_injective : Function.Injective (fun point : PqxdhCorrelatedExtractFamily.Message => point.toList) := by
  intro first second same
  exact Subtype.ext same

/-- The actual D2 chronological list, with its Message identity preserved under the explicit byte encoding. -/
def entryPoints (before : State n mlSource KemSK P) : List Pqxdh.Bytes :=
  ((atomMessages before.inFlight.reverse).eraseDups).map (fun point => point.toList)

/-- A real atom miss is absent from the encoded chronological list; this follows from the actual outer memo, without a caller query cap. -/
theorem atom_miss_new_point
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none) :
    (message reference).toList ∉ entryPoints before := by
  intro found
  obtain ⟨point, member, same⟩ := List.mem_map.mp found
  have equal := message_bytes_injective same
  apply atom_miss_new_message source hmac before reference atom covered missing
  rw [← equal]
  exact List.mem_eraseDups.mp member

/-- The first-touch map contains exactly those chronological positions below the finite table size. Its counter saturates at n and the overflow map has no extra cells. -/
def pointAlloc (points : List Pqxdh.Bytes) : RegistrationNativeG3FirstTouch.Alloc n :=
  (fun point => if position : points.idxOf point < min points.length n then
      some ⟨points.idxOf point, lt_of_lt_of_le position (Nat.min_le_right _ _)⟩ else none,
    min points.length n)

/-- An absent point has no allocated cell, including after capacity is exhausted. -/
theorem point_alloc_absent (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes) (absent : point ∉ points) :
    (pointAlloc (n := n) points).1 point = none := by
  simp only [pointAlloc, List.idxOf_eq_length absent]
  exact dite_eq_right (Nat.not_lt.mpr (Nat.min_le_left _ _))

/-- A fresh point below capacity extends exactly the chronological allocator map at the next position. -/
theorem point_alloc_snoc_room (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes)
    (absent : point ∉ points) (room : points.length < n) :
    pointAlloc (n := n) (points ++ [point]) =
      (Function.update (pointAlloc (n := n) points).1 point (some ⟨points.length, room⟩), points.length + 1) := by
  have afterRoom : points.length + 1 ≤ n := room
  apply Prod.ext
  · funext other
    by_cases same : other = point
    · subst other
      simp [pointAlloc, List.idxOf_append_of_notMem absent,
        Nat.min_eq_left afterRoom, Nat.min_eq_left (Nat.le_of_lt room)]
    · by_cases member : other ∈ points
      · have position : points.idxOf other < points.length := List.idxOf_lt_length_iff.mpr member
        simp [pointAlloc, List.idxOf_append_of_mem member, Nat.min_eq_left afterRoom,
          Nat.min_eq_left (Nat.le_of_lt room), position, Nat.le_of_lt position, Function.update_of_ne same]
      · simp [pointAlloc, List.idxOf_append_of_notMem member, List.idxOf_eq_length member,
          Nat.min_eq_left afterRoom, Nat.min_eq_left (Nat.le_of_lt room), same]
  · simp only [pointAlloc, List.length_append, List.length_singleton, Nat.min_eq_left afterRoom]

/-- Beyond capacity a new chronological point leaves the entire inner allocator unchanged, rather than turning the fallback into a persistent inner cache. -/
theorem point_alloc_snoc_full (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes) (full : n ≤ points.length) :
    pointAlloc (n := n) (points ++ [point]) = pointAlloc (n := n) points := by
  have afterFull : n ≤ points.length + 1 := Nat.le_trans full (Nat.le_succ _)
  apply Prod.ext
  · funext other
    by_cases member : other ∈ points
    · simp only [pointAlloc, List.idxOf_append_of_mem member, List.length_append, List.length_singleton,
        Nat.min_eq_right full, Nat.min_eq_right afterFull]
    · have notOld : ¬points.idxOf other < min points.length n := by
        rw [List.idxOf_eq_length member]
        exact Nat.not_lt.mpr (Nat.min_le_left _ _)
      have notNew : ¬(points ++ [point]).idxOf other < min (points ++ [point]).length n := by
        rw [List.idxOf_append_of_notMem member]
        have below := Nat.min_le_right (points ++ [point]).length n
        omega
      simp only [pointAlloc, dite_eq_right notNew, dite_eq_right notOld]
  · simp only [pointAlloc, List.length_append, List.length_singleton,
      Nat.min_eq_right full, Nat.min_eq_right afterFull]

/-- The actual first-touch operation advances precisely the chronological prefix; when the prefix is full its reply has no slot and the allocator remains unchanged. -/
theorem point_alloc_take_fresh (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes) (absent : point ∉ points) :
    RegistrationNativeG3FirstTouch.take point (pointAlloc (n := n) points) =
      ((if room : points.length < n then some ⟨points.length, room⟩ else none),
        pointAlloc (n := n) (points ++ [point])) := by
  have missing := point_alloc_absent (n := n) points point absent
  by_cases room : points.length < n
  · have counter : (pointAlloc (n := n) points).2 = points.length := Nat.min_eq_left (Nat.le_of_lt room)
    have actualRoom : (pointAlloc (n := n) points).2 < n := counter ▸ room
    rw [RegistrationNativeG3FirstTouch.take_miss point _ missing actualRoom,
      point_alloc_snoc_room points point absent room, dite_eq_left room]
    simp only [counter]
  · have full : n ≤ points.length := Nat.le_of_not_gt room
    have counter : (pointAlloc (n := n) points).2 = n := Nat.min_eq_right full
    have actualFull : n ≤ (pointAlloc (n := n) points).2 := by rw [counter]
    rw [RegistrationNativeG3FirstTouch.take_full point _ missing actualFull,
      point_alloc_snoc_full points point full, dite_eq_right room]

/-- A real atom miss appends precisely one encoded Message to the original D2 chronological list. -/
theorem entry_points_remember_miss
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none)
    (output : PqxdhServerAuthKeySchedule.Output) :
    entryPoints (remember reference output before) = entryPoints before ++ [(message reference).toList] := by
  have absent := atom_miss_new_message source hmac before reference atom covered missing
  change ((atomMessages (reference :: before.inFlight).reverse).eraseDups).map (fun point => point.toList) = _
  rw [List.reverse_cons, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomMessages_append]
  have single : atomMessages [reference] = [message reference] := by
    simp only [atomMessages, List.filterMap_cons, atom, List.filterMap_nil]
  rw [single]
  simp [entryPoints, List.eraseDups_append, List.removeAll, absent, List.eraseDups_cons]

/-- On an actual atom cache miss, the first-touch service chooses exactly the original D2 slot and its full post-allocator is the one determined by the actual remembered entry, including overflow. -/
theorem entry_miss_allocator
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none)
    (output : PqxdhServerAuthKeySchedule.Output) :
    RegistrationNativeG3FirstTouch.take (message reference).toList (pointAlloc (n := n) (entryPoints before)) =
      (slotOf true before reference, pointAlloc (n := n) (entryPoints (remember reference output before))) := by
  rw [entry_points_remember_miss source hmac before reference atom covered missing output,
    atom_miss_next_slot source hmac before reference atom covered missing]
  simpa only [entryPoints, List.length_map] using
    point_alloc_take_fresh (n := n) (entryPoints before) (message reference).toList
      (atom_miss_new_point source hmac before reference atom covered missing)

/-- A real cache hit adds no new encoded point, including a different Key carrying an earlier Message. Literal entries also leave the atom chronology unchanged. -/
theorem entry_points_remember_hit
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (supported : EntryMemoSupported before)
    (reference : Key) (output : PqxdhServerAuthKeySchedule.Output)
    (cached : lookup source hmac before.entries reference = some output) :
    entryPoints (remember reference output before) = entryPoints before := by
  change ((atomMessages (reference :: before.inFlight).reverse).eraseDups).map (fun point => point.toList) = _
  rw [List.reverse_cons, RegistrationNativePlatformPublicAdapterLaterDisclosureWorldKnown.atomMessages_append]
  cases word : reference.word with
  | literal value =>
    have single : atomMessages [reference] = [] := by
      simp only [atomMessages, List.filterMap_cons, word, List.filterMap_nil]
    rw [single, List.append_nil]
    rfl
  | atom =>
    have found : before.entries (message reference) = some output := by simpa only [lookup, word] using cached
    obtain ⟨prior, received, atom, same⟩ := supported (message reference) output found
    have member : message reference ∈ atomMessages before.inFlight.reverse :=
      List.mem_filterMap.mpr ⟨prior, List.mem_reverse.mpr received, by simp only [atom, same]⟩
    have single : atomMessages [reference] = [message reference] := by
      simp only [atomMessages, List.filterMap_cons, word, List.filterMap_nil]
    rw [single]
    simp [entryPoints, List.eraseDups_append, List.removeAll, member]

/-- A fresh point uses an empty inner slot or the original full-output fallback. Dropping only inner slot-cache bookkeeping leaves the exact full output and complete chronological allocator. -/
theorem point_alloc_lazy_fresh (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes) (absent : point ∉ points)
    (cache : RegistrationNativeG3FirstTouch.Cache n)
    (free : ∀ slot : Slot n, points.length ≤ slot.val → cache slot = none) :
    Prod.map id Prod.fst <$>
        (RegistrationNativeG3FirstTouch.lazySlots (.inr point)).run (pointAlloc (n := n) points, cache) =
      (fun output => (output, pointAlloc (n := n) (points ++ [point]))) <$>
        ($ᵗ PqxdhServerAuthKeySchedule.Output) := by
  have missing := point_alloc_absent (n := n) points point absent
  by_cases room : points.length < n
  · have counter : (pointAlloc (n := n) points).2 = points.length := Nat.min_eq_left (Nat.le_of_lt room)
    have actualRoom : (pointAlloc (n := n) points).2 < n := by rw [counter]; exact room
    let slot : Slot n := ⟨(pointAlloc (n := n) points).2, actualRoom⟩
    have empty : cache slot = none := free slot (by dsimp only [slot]; rw [counter])
    rw [RegistrationNativeG3FirstTouch.lazySlots_eq,
      PqxdhRegistrationJointKemSecondEntry.slot_none _ point (pointAlloc (n := n) points, cache) missing actualRoom,
      QueryImpl.withCaching_run_none _ empty, point_alloc_snoc_room points point absent room]
    simp only [Functor.map_map, counter]
    rfl
  · have full : n ≤ points.length := Nat.le_of_not_gt room
    have counter : (pointAlloc (n := n) points).2 = n := Nat.min_eq_right full
    have notRoom : ¬(pointAlloc (n := n) points).2 < n := by rw [counter]; exact Nat.lt_irrefl n
    simp only [RegistrationNativeG3FirstTouch.lazySlots_eq,
      PqxdhRegistrationJointKemSecondEntry.slotImpl, QueryImpl.add_apply_inr, StateT.run_mk,
      missing, dite_eq_right notRoom, Functor.map_map]
    rw [point_alloc_snoc_full points point full]
    rfl

/-- Each supported fresh-point result preserves empty slots beyond the enlarged chronological prefix. The full-capacity case is explicit and requires no bound on future queries. -/
theorem point_alloc_lazy_free (points : List Pqxdh.Bytes) (point : Pqxdh.Bytes) (absent : point ∉ points)
    (cache : RegistrationNativeG3FirstTouch.Cache n)
    (free : ∀ slot : Slot n, points.length ≤ slot.val → cache slot = none)
    (result : PqxdhServerAuthKeySchedule.Output ×
      (RegistrationNativeG3FirstTouch.Alloc n × RegistrationNativeG3FirstTouch.Cache n))
    (reached : result ∈ support ((RegistrationNativeG3FirstTouch.lazySlots (.inr point)).run
      (pointAlloc (n := n) points, cache))) :
    ∀ slot : Slot n, (points ++ [point]).length ≤ slot.val → result.2.2 slot = none := by
  by_cases room : points.length < n
  · have counter : (pointAlloc (n := n) points).2 = points.length := Nat.min_eq_left (Nat.le_of_lt room)
    have actualRoom : (pointAlloc (n := n) points).2 < n := by rw [counter]; exact room
    let chosen : Slot n := ⟨(pointAlloc (n := n) points).2, actualRoom⟩
    have empty : cache chosen = none := free chosen (by dsimp only [chosen]; rw [counter])
    rw [RegistrationNativeG3FirstTouch.lazySlots_eq,
      PqxdhRegistrationJointKemSecondEntry.slot_none _ point (pointAlloc (n := n) points, cache)
        (point_alloc_absent points point absent) actualRoom,
      QueryImpl.withCaching_run_none _ empty] at reached
    simp only [Functor.map_map, support_map] at reached
    obtain ⟨output, _, equal⟩ := reached
    cases equal
    intro slot later
    have bound : points.length + 1 ≤ slot.val := by simpa only [List.length_append, List.length_singleton] using later
    have different : slot ≠ chosen := by
      intro same
      have value := congrArg Fin.val same
      dsimp only [chosen] at value
      rw [counter] at value
      omega
    rw [QueryCache.cacheQuery_of_ne cache output different]
    exact free slot (by omega)
  · intro slot later
    have bound : points.length + 1 ≤ slot.val := by simpa only [List.length_append, List.length_singleton] using later
    have full : n ≤ points.length := Nat.le_of_not_gt room
    have below := slot.isLt
    omega

/-- The actual admitted atom miss, with its complete remembered output and semantic World, is precisely the fresh-point lazy slot leaf after forgetting only the private allocator/cache bookkeeping. Freshness is derived from the actual outer memo. -/
theorem receive_metric_lazy_miss {ι Reader Response : Type} {base : OracleSpec ι}
    (setup : PqxdhServerAuthExperiment.Setup base KemSK)
    (codec : PqxdhServerAuthExperiment.Codec Reader Response) (route : RawCtxServerRouting.SenderDecoder)
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (query : RegistrationNativePlatformPublicAdapterArchivalRootReferenceProgram.Spec.Domain)
    (before : State n mlSource KemSK P) (world : PqxdhRecordLiftWorld.State n)
    (admitted : RegistrationNativePlatformPublicAdapterArchivalWordExtractFamily.Admitted
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.request query.1))
    (atom : (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2).word = .atom)
    (covered : EntryCoverage before)
    (missing : lookup source hmac before.entries
      (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2) = none)
    (cache : RegistrationNativeG3FirstTouch.Cache n)
    (free : ∀ slot : Slot n, (entryPoints before).length ≤ slot.val → cache slot = none) :
    (simulateQ (RegistrationNativeG3MetricWorld.handler setup codec route)
      (simulateQ PqxdhRecordLiftInterface.effectLift
        ((RegistrationNativePlatformPublicAdapterLaterDisclosureWorldInterpreter.receive source hmac query).run before))).run
          (RegistrationNativeG3MetricWorld.mask world) =
      (fun result => ((true, remember (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)
        result.1 before), RegistrationNativeG3MetricWorld.mask world)) <$>
        (RegistrationNativeG3FirstTouch.lazySlots
          (.inr (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList)).run
          (pointAlloc (n := n) (entryPoints before), cache) := by
  rw [receive_metric_source, ite_eq_left admitted, missing]
  have law := point_alloc_lazy_fresh (entryPoints before)
    (message (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)).toList
    (atom_miss_new_point source hmac before _ atom covered missing) cache free
  have mapped := congrArg (fun work : ProbComp (PqxdhServerAuthKeySchedule.Output × RegistrationNativeG3FirstTouch.Alloc n) =>
    (fun result => ((true, remember (RegistrationNativePlatformPublicAdapterArchivalRootReference.key query.1 query.2)
      result.1 before), RegistrationNativeG3MetricWorld.mask world)) <$> work) law
  simp only [Functor.map_map] at mapped
  exact mapped.symm

/-- The actual outer memo update and the supported inner sampler result jointly retain the free-slot invariant for the next adaptive query. No capacity restriction is introduced. -/
theorem entry_miss_cache_free
    (source : PqxdhJointKdfGame.FixedHkdfSha512NoSaltSource) (hmac : PqxdhSecretInputKdf.HmacSha512)
    (before : State n mlSource KemSK P) (reference : Key) (atom : reference.word = .atom)
    (covered : EntryCoverage before) (missing : lookup source hmac before.entries reference = none)
    (cache : RegistrationNativeG3FirstTouch.Cache n)
    (free : ∀ slot : Slot n, (entryPoints before).length ≤ slot.val → cache slot = none)
    (result : PqxdhServerAuthKeySchedule.Output ×
      (RegistrationNativeG3FirstTouch.Alloc n × RegistrationNativeG3FirstTouch.Cache n))
    (reached : result ∈ support ((RegistrationNativeG3FirstTouch.lazySlots (.inr (message reference).toList)).run
      (pointAlloc (n := n) (entryPoints before), cache))) :
    ∀ slot : Slot n, (entryPoints (remember reference result.1 before)).length ≤ slot.val → result.2.2 slot = none := by
  intro slot after
  rw [entry_points_remember_miss source hmac before reference atom covered missing result.1] at after
  exact point_alloc_lazy_free (entryPoints before) (message reference).toList
    (atom_miss_new_point source hmac before reference atom covered missing) cache free result reached slot after

end BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.message_bytes_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.message_bytes_injective

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.message_bytes_injective excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPoints

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entryPoints excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_point

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_point includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_message]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.pointAlloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.pointAlloc

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.pointAlloc excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_absent

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_absent excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_snoc_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_snoc_room

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_snoc_room excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_snoc_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_snoc_full

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_snoc_full excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_take_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_take_fresh

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_take_fresh includes [BeaconcryptCore.Computational.RegistrationNativeG3FirstTouch.take_miss]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_points_remember_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_points_remember_miss

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_points_remember_miss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.atom_miss_new_message]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_allocator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_allocator

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_allocator includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_take_fresh]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_points_remember_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_points_remember_hit

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_points_remember_hit excludes [BeaconcryptCore.Computational.PqxdhRecordLiftProtocol.interpreter]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_fresh

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_fresh includes [BeaconcryptCore.Computational.PqxdhRegistrationJointKemSecondEntry.slot_none]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_free includes [BeaconcryptCore.Computational.PqxdhRegistrationJointKemSecondEntry.slot_none]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_lazy_miss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_lazy_miss

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_lazy_miss includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.receive_metric_source]

/-- info: 'BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_cache_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_cache_free

#guard_full_output_values BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.entry_miss_cache_free includes [BeaconcryptCore.Computational.RegistrationNativePlatformPublicAdapterLaterDisclosureHiddenAudit.point_alloc_lazy_free]
