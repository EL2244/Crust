import LayoutCheckers.CircuitIdAdmission
import LayoutCheckers.CellsToOnTab
import LayoutCheckers.GateBitSoundness
/-! What admission gives, and that cid names header, file and dump. -/
namespace LayoutChecks
open TowerField CompiledCircuits Leaf
variable {cid : List K} {s : List Nat} {c b c' b' : ByteArray} {D H} {n : Nat} {X : Xp} {v x : Nat → K}
/-- admission implies the layout tests of the structure `Ld`, with the slots per row (Cn) and the file's id read from the shape that the format digest hashes -/
theorem admitA_ok {sel} (a : admitA cid s c b sel D H = true) : cidOf (hdA s c) 0 c b = cid ∧ leOk (cnOf s) D H c b sel s[7]! = true ∧
    gateOk b (parse b) sel = true ∧ gwf b (parse b) sel = true ∧ (loads c X n = true → Rel b (parse b) sel (cnOf s) v x →
    OnTab (table X n) X.NB s[7]! (d4 x 0) (wit D H (ext b (parse b) sel (cnOf s) v))) := by
  simp only [admitA, Bool.and_eq_true, decide_eq_true_eq] at a
  exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2, fun l => fl_onTab l a.1.1.2 a.1.2⟩
theorem admitB_ok {f vs Q} (a : admitB cid s c b D H f vs Q = true) : cidOf (hdB s c) (s.getD 18 0) c b = cid ∧
    leB b (cnOf s) D H c s[7]! f vs Q = true ∧ gateOk b (parseB b).d (parseB b).sel = true ∧
    (loads c X n = true → RelB b (parseB b) (cnOf s) v x →
    OnTab (table X n) X.NB s[7]! (d4 x 0) (wit D H (extB b (parseB b) (cnOf s) v))) := by
  simp only [admitB, Bool.and_eq_true, decide_eq_true_eq] at a
  exact ⟨a.1.1.1, a.1.1.2, a.1.2, fun l => flB_onTab l a.1.1.2 a.1.2⟩

/-- two different calls of the two chains with one digest -/
def Col (st : List K) (L L' : List (List K)) : Prop := ∃ p b q b', p ++ [b] <+: L ∧ q ++ [b'] <+: L' ∧
  (p.foldl cidStep st, b) ≠ (q.foldl cidStep st, b') ∧ cidStep (p.foldl cidStep st) b = cidStep (q.foldl cidStep st) b'
theorem md (st) (L : List (List K)) : ∀ L' : List (List K), L.foldl cidStep st = L'.foldl cidStep st → L <:+ L' ∨ L' <:+ L ∨ Col st L L' := by
  induction L using List.reverseRecOn with
  | nil => exact fun _ _ => .inl List.nil_suffix
  | append_singleton p b ih =>
    intro L' h
    rcases List.eq_nil_or_concat' L' with rfl | ⟨q, b', rfl⟩
    · exact .inr (.inl List.nil_suffix)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    by_cases e : (p.foldl cidStep st, b) = (q.foldl cidStep st, b')
    · obtain ⟨e, rfl⟩ := Prod.ext_iff.1 e
      rcases ih q e with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨p', a, q', a', h1, h2, h3⟩
      exacts [.inl ⟨t, by simp⟩, .inr (.inl ⟨t, by simp⟩),
        .inr (.inr ⟨p', a, q', a', h1.trans (List.prefix_append ..), h2.trans (List.prefix_append ..), h3⟩)]
    · exact .inr (.inr ⟨p, b, q, b', List.prefix_rfl, List.prefix_rfl, e, h⟩)
def kj (B : List K) : Nat := (B.getD 16 0).toNat % 2 ^ 40
theorem kj_mem {w n k l B} (hn : n < 2 ^ 32) (hk : k < 256) (hl : l < 16) (m : B ∈ blks w n k l) :
    ∃ j < (n + 15) / 16, kj B = j + k * 2 ^ 32 := by
  obtain ⟨j, y, rfl⟩ := List.mem_map.1 m
  have := List.mem_range.1 y
  refine ⟨j, this, ?_⟩
  rw [kj, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero, BitVec.toNat_ofNat]
  omega
theorem blks_inj {w w' n n' k l l'} (h : blks w n k l = blks w' n' k l') (z : ∀ i, n ≤ i → w i = 0) (z' : ∀ i, n' ≤ i → w' i = 0) (i) :
    BitVec.ofNat 64 (w i) = .ofNat 64 (w' i) := by
  have e : (n + 15) / 16 = (n' + 15) / 16 := by simpa [blks] using congrArg List.length h
  by_cases a : i / 16 < (n' + 15) / 16
  · rw [blks, blks, e, List.map_inj_left] at h
    have := List.map_inj_left.1 (List.append_inj_left (h _ (List.mem_range.2 a)) (by simp)) (i % 16) (List.mem_range.2 (by omega))
    rwa [Nat.div_add_mod] at this
  · rw [z i (by omega), z' i (by omega)]
/-- **cid binds**: equal cid gives equal header, file and dump words, or a collision between two calls made in computing the two cids -/
theorem cid_binds {h h' l l'} (e : cidOf h l c b = cidOf h' l' c' b') (hl : l < 16 ∧ l' < 16) (hh : h.length ≤ 32 ∧ h'.length ≤ 32)
    (hs : c.size < 2 ^ 32 ∧ b.size < 2 ^ 32 ∧ c'.size < 2 ^ 32 ∧ b'.size < 2 ^ 32) (h9 : h.getD 9 0 = c.size / 8 ∧ h'.getD 9 0 = c'.size / 8) :
    (∀ i, BitVec.ofNat 64 (h.getD i 0) = .ofNat 64 (h'.getD i 0) ∧ BitVec.ofNat 64 (wd c i) = .ofNat 64 (wd c' i) ∧
      BitVec.ofNat 64 (wd b i) = .ofNat 64 (wd b' i)) ∨ Col [0, 0, 0, 0] (msg h l c b) (msg h' l' c' b') := by
  have hd : ∀ h l (c b : ByteArray), l < 16 → c.size < 2 ^ 32 → b.size < 2 ^ 32 →
      ∃ B t, msg h l c b = B :: t ∧ kj B = 7 * 2 ^ 32 ∧ ∀ A ∈ t, kj A ≠ 7 * 2 ^ 32 := fun h l c b p q r => by
    have t : ∀ w j, kj (List.map w (List.range 16) ++ [.ofNat 64 (j + 7 * 2 ^ 32 + l * 2 ^ 52 + 0x9f * 2 ^ 56)]) = (j + 7 * 2 ^ 32) % 2 ^ 40 := fun w j => by
      rw [kj, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getD_cons_zero, BitVec.toNat_ofNat]
      omega
    refine ⟨_, _ :: (blks (wd c) (c.size / 8) 8 l ++ blks (wd b) (b.size / 8) 10 l), rfl, t _ 0, fun A m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact (t _ 1).trans_ne (by decide)
    · rcases List.mem_append.1 m with m | m <;> obtain ⟨j, -, y⟩ := kj_mem (by omega) (by omega) p m <;> omega
  obtain ⟨B, t, a1, a2, a3⟩ := hd h l c b hl.1 hs.1 hs.2.1
  obtain ⟨B', t', b1, b2, b3⟩ := hd h' l' c' b' hl.2 hs.2.2.1 hs.2.2.2
  refine (or_assoc.2 (md _ _ _ e)).imp_left fun y => ?_
  have y : msg h l c b = msg h' l' c' b' := by
    rw [a1, b1] at y ⊢
    rcases y with y | y <;> rcases List.suffix_cons_iff.1 y with y | y
    exacts [y, absurd a2 (b3 _ (y.subset (by simp))), y.symm, absurd b2 (a3 _ (y.subset (by simp)))]
  obtain ⟨y1, y⟩ := List.append_inj y (by simp [blks])
  have z1 := blks_inj y1 (fun i k => List.getD_eq_default _ _ (by omega)) fun i k => List.getD_eq_default _ _ (by omega)
  have z9 := congrArg BitVec.toNat (z1 9)
  simp only [h9, BitVec.toNat_ofNat] at z9
  obtain ⟨y2, y3⟩ := List.append_inj y (by simp only [blks, List.length_map, List.length_range]; omega)
  have w : ∀ (c : ByteArray) i, c.size / 8 ≤ i → wd c i = 0 := fun c i k => ite_eq_right (by omega)
  exact fun i => ⟨z1 i, blks_inj y2 (w _) (w _) i, blks_inj y3 (w _) (w _) i⟩
end LayoutChecks
#print axioms LayoutChecks.admitA_ok
#print axioms LayoutChecks.admitB_ok
#print axioms LayoutChecks.cid_binds
