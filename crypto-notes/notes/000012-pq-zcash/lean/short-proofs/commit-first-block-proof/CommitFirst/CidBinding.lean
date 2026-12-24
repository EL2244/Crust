import CommitFirst.AdmissionCheck
import LayoutCheckers.AdmissionBinding
/-! cid names shape, file and dump, for any oracle O on (state, 64 bytes, counter). -/
set_option autoImplicit false
namespace CommitFirst
open TowerField CompiledCircuits
open LayoutChecks (hdS)
variable (O : List K → List K → List K)
/-- two different calls of the two chains with one output -/
def Col (st : List K) (L L' : List (List K)) : Prop := ∃ p b q b', p ++ [b] <+: L ∧ q ++ [b'] <+: L' ∧
  (p.foldl O st, b) ≠ (q.foldl O st, b') ∧ O (p.foldl O st) b = O (q.foldl O st) b'
theorem md (st) (L : List (List K)) : ∀ L' : List (List K), L.foldl O st = L'.foldl O st → L <:+ L' ∨ L' <:+ L ∨ Col O st L L' := by
  induction L using List.reverseRecOn with
  | nil => exact fun _ _ => .inl List.nil_suffix
  | append_singleton p b ih =>
    intro L' h
    rcases List.eq_nil_or_concat' L' with rfl | ⟨q, b', rfl⟩
    · exact .inr (.inl List.nil_suffix)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    by_cases e : (p.foldl O st, b) = (q.foldl O st, b')
    · obtain ⟨e, rfl⟩ := Prod.ext_iff.1 e
      rcases ih q e with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨p', a, q', a', h1, h2, h3⟩
      exacts [.inl ⟨t, by simp⟩, .inr (.inl ⟨t, by simp⟩),
        .inr (.inr ⟨p', a, q', a', h1.trans (List.prefix_append ..), h2.trans (List.prefix_append ..), h3⟩)]
    · exact .inr (.inr ⟨p, b, q, b', List.prefix_rfl, List.prefix_rfl, e, h⟩)
def kd (B : List K) : Nat := (B.getD 8 0).toNat / 2 ^ 44 % 16
theorem kd_mem {w n k l B} (hn : n < 2 ^ 32) (hk : k < 16) (hl : l < 16) (m : B ∈ blkO w n k l) : kd B = k := by
  obtain ⟨j, y, rfl⟩ := List.mem_map.1 m
  have := List.mem_range.1 y
  rw [kd, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero, BitVec.toNat_ofNat]
  have : j / 2 < 2 ^ 32 := by omega
  have : j % 2 < 2 := by omega
  generalize j / 2 = a, j % 2 = c at *
  rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
theorem blkO_inj {w w' n n' k l l'} (h : blkO w n k l = blkO w' n' k l') (z : ∀ i, n ≤ i → w i = 0) (z' : ∀ i, n' ≤ i → w' i = 0) (i) :
    BitVec.ofNat 64 (w i) = .ofNat 64 (w' i) := by
  have e : 2 * ((n + 15) / 16) = 2 * ((n' + 15) / 16) := by simpa only [blkO, List.length_map, List.length_range] using congrArg List.length h
  by_cases a : i / 8 < 2 * ((n' + 15) / 16)
  · rw [blkO, blkO, e, List.map_inj_left] at h
    have := List.map_inj_left.1 (List.append_inj_left (h _ (List.mem_range.2 a)) (by simp)) (i % 8) (List.mem_range.2 (by omega))
    rwa [Nat.div_add_mod] at this
  · rw [z i (by omega), z' i (by omega)]
theorem suf_eq {A A' t t' : List (List K)} (e : A.length = A'.length) (a : ∀ B ∈ A, kd B = 7) (a' : ∀ B ∈ t', kd B ≠ 7) (p : 0 < A.length) (y : A ++ t <:+ A' ++ t') : A ++ t = A' ++ t' := by
  obtain ⟨u, y⟩ := y
  cases u with
  | nil => exact y
  | cons x u =>
    have l : u.length + A.length < (x :: u ++ (A ++ t)).length := by simp only [List.length_append, List.length_cons]; omega
    have := List.getElem_of_eq y l
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)] at this
    exact absurd (this ▸ a _ (List.getElem_mem _)) (a' _ (List.getElem_mem _))
/-- **cid binds**: equal cid gives equal header, file and dump words and dump length, or a collision between two calls made in computing the two cids -/
theorem cidF_binds {h h' l l'} {c b c' b' : ByteArray} (e : cidF O h l c b = cidF O h' l' c' b') (hl : l < 16 ∧ l' < 16) (hh : h.length ≤ 48 ∧ h'.length ≤ 48)
    (hs : c.size < 2 ^ 32 ∧ b.size < 2 ^ 32 ∧ c'.size < 2 ^ 32 ∧ b'.size < 2 ^ 32) (h9 : h.getD 9 0 = c.size / 8 ∧ h'.getD 9 0 = c'.size / 8) :
    (c.size / 8 = c'.size / 8 ∧ b.size / 8 = b'.size / 8 ∧ ∀ i, BitVec.ofNat 64 (h.getD i 0) = .ofNat 64 (h'.getD i 0) ∧ BitVec.ofNat 64 (wd c i) = .ofNat 64 (wd c' i) ∧
      BitVec.ofNat 64 (wd b i) = .ofNat 64 (wd b' i)) ∨ Col O [0, 0, 0, 0] (msgF h l c b) (msgF h' l' c' b') := by
  have hd : ∀ l < 16, ∀ (c b : ByteArray), c.size < 2 ^ 32 → b.size < 2 ^ 32 → ∀ A ∈ blkO (wd c) (c.size / 8) 8 l ++ (blkO (wd b) (b.size / 8) 10 l ++ blkO ([b.size / 8].getD · 0) 1 0 l), kd A ≠ 7 := fun l _ c b q r A m => by
    simp only [List.mem_append] at m
    rcases m with m | m | m <;> rw [kd_mem (by omega) (by omega) (by omega) m] <;> omega
  refine (or_assoc.2 (md O _ _ _ e)).imp_left fun y => ?_
  have y : msgF h l c b = msgF h' l' c' b' := y.elim (suf_eq (by simp [blkO]) (fun _ => kd_mem (by omega) (by omega) (by omega)) (hd _ hl.2 _ _ hs.2.2.1 hs.2.2.2) (by simp [blkO]))
    fun y => (suf_eq (by simp [blkO]) (fun _ => kd_mem (by omega) (by omega) (by omega)) (hd _ hl.1 _ _ hs.1 hs.2.1) (by simp [blkO]) y).symm
  obtain ⟨y1, y⟩ := List.append_inj y (by simp [blkO])
  have z1 := blkO_inj y1 (fun i k => List.getD_eq_default _ _ (by omega)) fun i k => List.getD_eq_default _ _ (by omega)
  have z9 := congrArg BitVec.toNat (z1 9)
  simp only [h9, BitVec.toNat_ofNat] at z9
  obtain ⟨y2, y3⟩ := List.append_inj y (by simp only [blkO, List.length_map, List.length_range]; omega)
  obtain ⟨y3, y4⟩ := List.append_inj' y3 (by simp [blkO])
  have z4 := congrArg BitVec.toNat (blkO_inj y4 (fun i k => List.getD_eq_default _ _ k) (fun i k => List.getD_eq_default _ _ k) 0)
  simp only [List.getD_cons_zero, BitVec.toNat_ofNat] at z4
  have w : ∀ (c : ByteArray) i, c.size / 8 ≤ i → wd c i = 0 := fun c i k => if_neg (by omega)
  exact ⟨by omega, by omega, fun i => ⟨z1 i, blkO_inj y2 (w _) (w _) i, blkO_inj y3 (w _) (w _) i⟩⟩
theorem hdF_ok (s c) : (hdF s c).length ≤ 48 ∧ (hdF s c).getD 9 0 = c.size / 8 := ⟨Nat.le_of_ble_eq_true rfl, rfl⟩
end CommitFirst
#print axioms CommitFirst.cidF_binds
