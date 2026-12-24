import LayoutCheckers.CompletenessChecker
import LayoutCheckers.GateTableBlake3Soundness
/-! Completeness of the gate tables: wires exist for any IO words that meet the adder and selector rows. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField CompiledCircuits BlakeCompression Bits
def Ad (e : Nat → Bool) : Prop := ∀ a c, e (a ^^^ c) = (e a ^^ e c)
def Hd (e : Nat → Bool) (f : Nat × Nat × Nat) : Prop := (e f.1 && e f.2.1) = e f.2.2
variable {e e' : Nat → Bool}
theorem Ad.z (h : Ad e) : e 0 = false := by simpa using h 0 0
theorem sub_iff {m D : Nat} : m &&& D = m ↔ ∀ i, m.testBit i = true → D.testBit i = true :=
  ⟨fun h i a => by rw [← h, Nat.testBit_and, Bool.and_eq_true] at a; exact a.2, fun h => Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and]; have := h i; revert this; cases m.testBit i <;> simp⟩
theorem tri_ok : ∀ L D {e}, Ad e → tri L D = true → ∃ e', Ad e' ∧ (∀ m, m &&& D = m → e' m = e m) ∧ ∀ q ∈ L, Hd e' q.1
  | [], _, e, a, _ => ⟨e, a, fun _ _ => rfl, by simp⟩
  | (f, j) :: L, D, e, a, h => by
    simp only [tri, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h⟩ := h
    obtain ⟨e', a', k, r⟩ := tri_ok L _ (e := fun m => e m ^^ (m.testBit j && ((e f.1 && e f.2.1) ^^ e f.2.2))) (fun x y => by
      dsimp only; rw [a, Nat.testBit_xor]; generalize ((e f.1 && e f.2.1) ^^ e f.2.2) = z
      cases e x <;> cases e y <;> cases x.testBit j <;> cases y.testBit j <;> cases z <;> rfl) h
    have k' : ∀ m, m &&& D = m → e' m = e m := fun m c => by
      rw [k m (sub_iff.2 fun i p => by rw [Nat.testBit_or, sub_iff.1 c i p]; rfl), ← c, Nat.testBit_and, h4]; simp
    refine ⟨e', a', k', List.forall_mem_cons.2 ⟨?_, r⟩⟩
    rw [Hd, k' _ h1, k' _ h2, k _ h3, h5]; cases e f.2.2 <;> simp
theorem ad_ext (a : Ad e) (a' : Ad e') : ∀ k, (∀ j < k, e (2 ^ j) = e' (2 ^ j)) → ∀ m < 2 ^ k, e m = e' m
  | 0, _, m, c => by rw [show m = 0 by omega, a.z, a'.z]
  | k + 1, h, m, c => by
    have ih := ad_ext a a' k fun j p => h j (by omega)
    have hi : ∀ i, k < i → m.testBit i = false := fun i p => Nat.testBit_lt_two_pow (c.trans_le (Nat.pow_le_pow_right (by omega) p))
    cases t : m.testBit k
    · exact ih m (Nat.lt_pow_two_of_testBit _ fun i p => p.eq_or_lt.elim (fun z => z ▸ t) (hi i))
    · have := ih (m ^^^ 2 ^ k) (Nat.lt_pow_two_of_testBit _ fun i p => by
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        rcases p.eq_or_lt with rfl | z
        · simp [t]
        · simp [hi i z]; omega)
      rw [a, a', h k (by omega)] at this; simpa using this
def Sd (e : Nat → Bool) (k : Kn) : Prop := ∀ j v, k.getD j none = some v → e (2 ^ j) = v
theorem Sd.set {k j v} (s : Sd e k) (h : e (2 ^ j) = v) : Sd e (k.setIfInBounds j (some v)) := fun i u c => by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at c
  split at c
  · subst i; split at c <;> simp at c; exact c ▸ h
  · exact s i u (by rwa [Array.getD_eq_getD_getElem?])
theorem evK_ok (a : Ad e) {k} (s : Sd e k) (m) : ∀ v, evK k m = some v → e m = v := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v h
    rw [evK] at h; split at h
    · subst m; rw [a.z]; exact Option.some.inj h
    · next z =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, p, y, q, rfl⟩ := h
      rw [← ih _ (xor_top z) _ q, a, s _ _ p]; simp
theorem stepK_ok (a : Ad e) {k q} (s : Sd e k) (h : Hd e q.1) : Sd e (stepK k q) := by
  unfold stepK; dsimp only; split
  · next v c =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
    obtain ⟨x, p, y, r, rfl⟩ := c
    have : e q.1.2.2 = x := by
      rw [← h]; split at p
      · next z => rw [evK_ok a s _ _ z, ← Option.some.inj (z.symm.trans p)]; simp
      · obtain ⟨u, t, p⟩ := Option.bind_eq_some_iff.1 p
        rw [evK_ok a s _ _ t]; cases u
        · exact Option.some.inj p
        · exact evK_ok a s _ _ p
    exact s.set (by rw [← evK_ok a s _ _ r, a, this]; simp)
  · exact s
theorem foldl_inv {α β} {P : α → Prop} {f : α → β → α} : ∀ (l : List β) a, P a → (∀ a, P a → ∀ x ∈ l, P (f a x)) → P (l.foldl f a)
  | [], _, h, _ => h
  | x :: l, a, h, k => foldl_inv l _ (k a h x (by simp)) fun a p y m => k a p y (by simp [m])
theorem prop_ok (a : Ad e) {L P} (h : ∀ q ∈ L, Hd e q.1) (p : ∀ x ∈ P, ∀ i < 64, e (io x.1 i) = x.2.getLsbD i) : Sd e (prop L P) := by
  unfold prop; generalize 22784 = n
  refine foldl_inv _ _ (foldl_inv _ _ (fun j v c => ?_) fun k s x m => s.set ?_) fun k s q m => stepK_ok a s (h q m)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at c; split at c <;> simp at c
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at m
    obtain ⟨y, c, i, l, rfl⟩ := m; exact p y c i l
theorem xr_one {f : Nat → Bool} {i} : ∀ n, (∀ k < n, k ≠ i → f k = false) → xr ((List.range n).map f) = (decide (i < n) && f i)
  | 0, _ => by simp [xr]
  | n + 1, h => by
    have x : ∀ l a, xr (l ++ [a]) = (xr l ^^ a) := fun l a => by induction l <;> simp_all [xr]
    rw [List.range_succ, List.map_append, List.map_singleton, x, xr_one n fun k p => h k (by omega)]
    by_cases c : n = i
    · simp [c]
    · rw [h n (by omega) c]; simp [Nat.le_iff_lt_or_eq, Ne.symm c]
/-- the last state of the compression, with the IV switched by bit 56 -/
def Vz (z : Nat → K) : List W := rounds 7 (BlockPlanes.st z (fun _ _ => false) 0) (halves z 336 16)
def ob (z : Nat → K) (j i : Nat) : Bool := (rd (Vz z) (j + i / 32)).getLsbD (i % 32)
theorem fin_of {F} (E : Ev e F) {z : Nat → K} (hio : ∀ j i, 166 ≤ j → j < 180 → i < 64 → e (io j i) = (z j).getLsbD i) {v}
    (h : roundsS F 7 0 s0 ((List.range' 336 16).map hf) = some v) (j i) : e ((rs v (j + i / 32)).getD (i % 32) 0) = ob z j i := by
  have H : ∀ q, 332 ≤ q → q < 360 → Rp e (hf q) (half z q) := fun q a c i l => by
    rw [hf, mkS_get l, hio _ _ (by omega) (by omega) (by omega), half, BitVec.getLsbD_extractLsb']; simp [l]
  have Hs : ∀ q n, 332 ≤ q → q + n ≤ 360 → RL e ((List.range' q n).map hf) (halves z q n) := fun q n a c =>
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i m => by have := List.mem_range'_1.1 m; exact H i (by omega) (by omega)))
  have l8 : ∀ {p x}, Rp e p x → Rp e (lo8 p) (x &&& 0xff#32) := fun a i l => by
    have f : ∀ i < 32, (0xff#32).getLsbD i = decide (i < 8) := by decide +kernel
    rw [lo8, mkS_get l, BitVec.getLsbD_and, f i l, ← a i l]; split <;> simp [*, E.z]
  exact (rounds_ok E 7 0 h (v := BlockPlanes.st z (fun _ _ => false) 0) (List.rel_append (List.rel_append (Hs _ _ (by omega) (by omega))
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c _ i l => by
      rw [mkS_get l, apply_ite e, hio _ _ (by omega) (by omega) (by omega), E.z, BlockPlanes.bt]
      cases (z 167).getLsbD 56 <;> simp))))
    (.cons (H _ (by omega) (by omega)) (.cons (H _ (by omega) (by omega)) (.cons (l8 (H _ (by omega) (by omega))) (.cons (l8 (H _ (by omega) (by omega))) .nil)))))
    (Hs _ _ (by omega) (by omega))).get E _ _ (by omega)
theorem alu_bits {z : Nat → K} (h : Block.AluRel z) {c : Nat → Bool} (c1 : ∀ i < 64, c i = (z 190).getLsbD i) (c2 : c 64 = (z 191).getLsbD 0) :
    c 0 = (z 191).getLsbD 1 ∧ ∀ i, i < 64 → (((z 188).getLsbD i ^^ c i) && ((z 189).getLsbD i ^^ c i)) = (c i ^^ c (i + 1)) := by
  refine (Word.carry_iff (z 188) (z 189) (Block.cin z) c 64).2 fun i l => ?_
  rcases l.eq_or_lt with rfl | l
  · rw [c2, h.2.1]; simp [BitVec.carry, Nat.mod_eq_of_lt (z 188).isLt, Nat.mod_eq_of_lt (z 189).isLt]
  · have := congrArg (·.getLsbD i) h.1
    simp only [BitVec.getLsbD_add_add_bool l, BitVec.getLsbD_xor, Bool.xor_assoc] at this
    rw [c1 i l]; simpa using this
variable {b d sel}
theorem hom_of {Wk} (V : Val b d sel Wk e) {t i} (a : t < 8) (c : i < 64) : e (om b d t i) = (out b d sel Wk t).getLsbD i := by
  have x : ∀ l : List Nat, (∀ k ∈ l, k < 32) → e ((l.map fun k => if wd b (d.o + 2768 + k) = 64 * t + i then tv 3 (3520 + k) else 0).foldr (· ^^^ ·) 0) =
      xr (l.map fun k => wd b (d.o + 2768 + k) = 64 * t + i && low b d sel Wk 4 (3520 + k)) := fun l e' => by
    induction l with
    | nil => exact V.z
    | cons a l ih =>
      rw [List.map_cons, List.foldr_cons, V.x, ih fun c m => e' c (by simp [m]), apply_ite e, V.z, V.t (by omega) (by have := e' a (by simp); omega)]
      exact congrArg (· ^^ _) (by split <;> simp [*])
  rw [om, V.x, x _ (by simp), V.t (by omega) (by unfold OP PP; split <;> omega), out, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some]
def zI (Z : Nat → K) (j : Nat) : K := Z (vwd (j - 122))
/-- what the chosen wires give -/
structure Wired (b d sel) (F : List Fa) (Z Wk : Nat → K) : Prop where
  io : ∀ u, 44 ≤ u → Wk u = Z u
  gates : Gates b d sel Wk
  lo : ∀ t < 4, ∀ i < 64, (out b d sel Wk t).getLsbD i = (ob (zI Z) (2 * t) i ^^ ob (zI Z) (2 * t + 8) i)
  hi : ∀ t < 4, ∀ i < 64, (out b d sel Wk (4 + t)).getLsbD i =
    ((zI Z 167).getLsbD 63 && ((sel && (zI Z (180 + t)).getLsbD i) ^^ (zI Z (176 + t)).getLsbD i ^^ ob (zI Z) (2 * t + 8) i))
  pat : ∀ P n, (∀ x ∈ P, (166 ≤ x.1 ∧ x.1 < 180) ∧ zI Z x.1 = x.2) → (∀ u < 44, ∀ c, dead b d (prop (F.take n) P) u c = true → Wk u = c) ∧
    (outZ b d (prop (F.take n) P) = true → ∀ t < 8, out b d sel Wk t = 0#64)
theorem gate_ex {L D inv ix} (h : gateOk b d sel = true) (g : gcOk b d sel (Ms b d) L D inv ix = true) (Z : Nat → K)
    (al : Block.AluRel (zI Z)) (se : sel → Block.SelRel (zI Z)) : ∃ Wk, Wired b d sel (facts b d (Ms b d) L) Z Wk := by
  simp only [gateOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨p1, p2⟩, h⟩ := h
  obtain ⟨v, h, La⟩ : ∃ v, roundsS (Fo b d (Ms b d)) 7 0 s0 ((List.range' 336 16).map hf) = some v ∧ last b d (Fo b d (Ms b d)) sel v = true := Option.any_eq_true _ _ |>.1 h
  simp only [gcOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at g
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := g
  let y := fun j => decide (44 ≤ j / 64 ∧ j / 64 < 71 ∧ (sel ∨ vwd (j / 64) < 64)) && (Z (vwd (j / 64))).getLsbD (j % 64)
  obtain ⟨e, a, k, r⟩ : ∃ e, Ad e ∧ (∀ j, D.testBit j = true → e (2 ^ j) = y j) ∧ ∀ q ∈ facts b d (Ms b d) L, Hd e q.1 := by
    obtain ⟨n, c⟩ : ∃ n, 6400 ≤ n := ⟨_, Nat.le_refl _⟩
    obtain ⟨e, a, k, r⟩ := tri_ok _ _ (e := (evN y · n)) (fun _ _ => evN_xor ..) g1
    refine ⟨e, a, fun j p => ?_, r⟩
    rw [k _ (sub_iff.2 fun i q => by rw [Nat.testBit_two_pow] at q; rwa [← of_decide_eq_true q]), evN_pow]
    by_cases z : j < n
    · simp [z]
    · simp only [y]; rw [decide_eq_false z, decide_eq_false (by omega)]; rfl
  obtain ⟨Wk, w1, w2⟩ : ∃ Wk : Nat → K, (∀ u, 44 ≤ u → Wk u = Z u) ∧ ∀ u < 44, ∀ i < 64, (Wk u).getLsbD i = (decide (64 * u + i < 2768) && e (2 ^ wd b (d.o + (64 * u + i)))) :=
    ⟨fun u => if u < 44 then (BitVec.ofBoolListLE ((List.range 64).map fun i => decide (64 * u + i < 2768) && e (2 ^ wd b (d.o + (64 * u + i))))).cast (by simp) else Z u,
      fun u c => if_neg (by omega), fun u c i l => by
        simp only [if_pos c, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD, List.getElem?_map, List.getElem?_range l, Option.map_some, Option.getD_some]⟩
  have vw : ∀ k < 71, 44 ≤ k → 44 ≤ vwd k := by decide +kernel
  have eb : ∀ j < 6400, e (2 ^ j) = bit b d sel Wk j := fun j c => by
    rw [bit, xr_one (i := inv j) _ fun i p q => by rw [decide_eq_false fun z => q (by rw [← z, g2 i p])]; rfl]
    by_cases z : inv j < 2768 ∧ wd b (d.o + inv j) = j
    · have := p1 _ z.1
      rw [w2 _ (by omega) _ (by omega), Nat.div_add_mod, z.2, decide_eq_false (p := 44 ≤ _ ∧ _) (by omega)]; simp [z.1]
    · rw [k j ((g3 j c).resolve_right z), ← Bool.and_assoc, ← Bool.decide_and, decide_eq_false z, Bool.false_and, Bool.false_xor]
      by_cases u : 44 ≤ j / 64 ∧ j / 64 < 71 ∧ (sel ∨ vwd (j / 64) < 64)
      · rw [w1 _ (vw _ u.2.1 u.1)]
      · simp only [y, decide_eq_false u, Bool.false_and]
  have hio : ∀ j i, 166 ≤ j → j < 193 → i < 64 → j < 180 ∨ 188 ≤ j ∨ sel → e (io j i) = (zI Z j).getLsbD i := fun j i a1 a2 a3 a4 => by
    have w : ∀ j < 193, 166 ≤ j → j < 180 ∨ 188 ≤ j → vwd (j - 122) < 64 := by decide +kernel
    rw [io, k _ ((g3 _ (by omega)).resolve_right fun z => by have := p1 _ z.1; omega)]
    simp only [y]
    rw [show (64 * (j - 122) + i) / 64 = j - 122 by omega, show (64 * (j - 122) + i) % 64 = i by omega,
      decide_eq_true ⟨by omega, by omega, a4.elim (fun k => .inr (w j a2 a1 (.inl k))) fun k => k.elim (fun k => .inr (w j a2 a1 (.inr k))) .inl⟩]; rfl
  have z0 : ∀ l < 4, ∀ p < 4096, zr b d l p = true → e (tv l p) = false := fun l c p q s => by
    rw [tv, k _ ((g4 l c p q).2.2.2.1 s)]; simp only [y]; rw [decide_eq_false (by omega)]; rfl
  clear_value y
  generalize hz : zI Z = z at *
  generalize hF : Fo b d (Ms b d) = F at *
  simp only [last, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at La
  have E : Ev e F := ⟨a, fun l p => by
    by_cases c : l < 4 ∧ p < 4096
    swap
    · rw [← hF, Fo, if_neg c]; simp [a.z]
    rcases (g4 l c.1 p c.2).2.2.2.2 with q | q | q
    · rw [q]; simp [a.z]
    · obtain ⟨i, x, e1, e2⟩ : ∃ i < 64, i % 4 = l ∧ ∀ c, p / 16 = 224 + c → PP (224 + c) (i / 4) = p :=
        have ⟨n, n1, n2⟩ := (by decide : ∀ r < 16, ∃ n < 16, 7 - n / 2 + 8 * (n % 2) = r) (p % 16) (by omega)
        ⟨4 * n + l, by omega, by omega, fun _ _ => by rw [PP, show (4 * n + l) / 4 = n by omega, n2]; omega⟩
      have io' := fun j i a c d => hio j i (by omega) c d (.inr (.inl a))
      have ab := alu_bits al (c := fun i => e (io 190 i)) (fun i l => io' _ _ (by omega) (by omega) l)
        (by rw [← io' 191 0 (by omega) (by omega) (by omega)]; exact congrArg (fun x => e (2 ^ x)) rfl)
      obtain ⟨⟨-, s1⟩, s2, s3, s4⟩ := La i x
      rw [e1] at s1 s2 s3 s4
      rcases of_decide_eq_true q with ⟨s, q⟩ | q | q | q
      · have w : ∀ u < 12, 166 ≤ RowChecker.inW u ∧ RowChecker.inW u < 180 := by decide
        obtain ⟨u, u1, u2⟩ : ∃ u < 12, p / 16 = 224 + u := ⟨p / 16 - 224, by omega, by omega⟩
        rw [← e2 u u2, s1.resolve_left (by simp [s]) u u1]; dsimp only
        rw [a, a.z, hio _ _ (by omega) (by omega) (by omega) (by omega), hio _ _ (by omega) (by omega) x (.inr (.inr s)), hio _ _ (w u u1).1 (by have := w u u1; omega) x (.inl (w u u1).2)]
        cases o : (z 167).getLsbD (57 + u / 2)
        · rfl
        · rw [se s u u1 o]; exact Bool.xor_self _
      · rw [← e2 16 q, s2]; dsimp only
        rw [a, a, a, io' 188 i (by omega) (by omega) x, io' 189 i (by omega) (by omega) x]; exact ab.2 i x
      · rw [← e2 17 q, s3]; dsimp only
        rw [io' _ _ (by omega) (by omega) x, io' _ _ (by omega) (by omega) x, io' _ _ (by omega) (by omega) x, al.2.2.2, BitVec.getLsbD_and]
      · have i0 : i ≠ 0 := fun n => by have := e2 18 q.1; unfold PP at this; omega
        rw [← e2 18 q.1, s4.resolve_left i0]; dsimp only
        rw [a.z]; split
        · rw [a, ab.1, io' _ _ (by omega) (by omega) (by omega)]; exact (Bool.xor_self _).symm
        · rw [io' _ _ (by omega) (by omega) x, al.2.2.1 i (by omega)]; rfl
    · obtain ⟨u, u1, u2⟩ := Option.map_eq_some_iff.1 q
      have := r _ (List.mem_map.2 ⟨u, List.mem_toArray.1 (Array.mem_of_getElem? u1), rfl⟩)
      rwa [hF, u2, show (4096 * l + p) / 4096 = l by omega, show (4096 * l + p) % 4096 = p by omega] at this⟩
  obtain ⟨e', V'⟩ := val_ex b d sel Wk
  have st : ∀ l ≤ 4, ∀ j < 6400 + 4096 * l, e (2 ^ j) = e' (2 ^ j) := fun l => by
    induction l with
    | zero => exact fun _ j c => (eb j c).trans (V'.b c).symm
    | succ l ih =>
      intro c j q
      by_cases u : j < 6400 + 4096 * l
      · exact ih (by omega) j u
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
      have c : l < 4 ∧ p < 4096 := by omega
      obtain ⟨b1, b2, b3, -⟩ := g4 l c.1 p c.2
      have x := ad_ext a V'.x _ (ih (by omega))
      have n : ∀ k < 5, _ := fun k q => ((masks_ok b d sel Wk V' c.1 (min (wd b d.DG[l]!) 100000)).2 (dg b d l k p)).trans (if_pos (by have := p2 l c.1 k q p c.2; omega))
      have t : e (if zr b d l p then 0 else tv l p) = e (tv l p) := by
        split
        · next s => rw [a.z, z0 l c.1 p c.2 s]
        · rfl
      have b3 := x _ b3
      rw [a, t, ← E.f, x _ b1, x _ b2, ← hF, Fo, if_pos c, Ms, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos c.1] at b3
      refine Eq.trans ?_ (V'.t c.1 c.2).symm
      simp only [fact, Option.map_some, Option.getD_some, V'.x, n 0 (by omega), n 1 (by omega), n 2 (by omega), n 3 (by omega), n 4 (by omega)] at b3
      rw [Bool.xor_assoc _ (e' _), Bool.xor_self, Bool.xor_false] at b3
      simp only [low]
      rw [← b3, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor, tv]
  have V : Val b d sel Wk e := ⟨a, a.z, fun p q => (st 4 (by omega) _ (by omega)).trans (V'.t p q), fun c => eb _ c⟩
  have O := fin_of E (fun j i p q s => hio j i p (by omega) s (.inl q)) h
  subst hz
  refine ⟨Wk, w1, ⟨fun p c s t => ?_, fun l c p q s t => ?_⟩, fun t c i x => ?_, fun t c i x => ?_, fun P n c => ?_⟩
  · rw [← V.t (by omega) (by omega), z0 _ (by omega) _ (by omega) (by rw [zr, if_pos rfl, decide_eq_true ⟨c, t⟩]; simpa using s)]
  · rw [← V.t (by omega) q, z0 _ (by omega) _ q (by rw [zr, if_neg (by omega), decide_eq_true t]; simpa using s)]
  · obtain ⟨p, q, -⟩ := (La i x).1.1 t c
    have q := congrArg e q
    rwa [a, a, ← E.f, p, a.z, hom_of V (by omega) x, O, O, Bool.false_and, Bool.false_xor] at q
  · have := E.f (i % 4) (PP (224 + (12 + t)) (i / 4))
    rw [((La i x).1.1 t c).2.2] at this; dsimp only at this
    rw [a, a, O, hio _ _ (by omega) (by omega) (by omega) (by omega), hio (176 + t) _ (by omega) (by omega) x (by omega), hom_of V (by omega) x] at this
    rw [← this]; cases sel
    · rw [if_neg (by simp), a.z]; rfl
    · rw [if_pos rfl, hio _ _ (by omega) (by omega) x (.inr (.inr rfl))]; rfl
  · have s := prop_ok a (P := P) (fun q m => r q (List.mem_of_mem_take (i := n) m)) fun x m i l => by
      have := c x m; rw [hio _ _ this.1.1 (by omega) l (.inl this.1.2), this.2]
    refine ⟨fun u p y q => BitVec.eq_of_getLsbD_eq fun i l => ?_, fun q t p => BitVec.eq_of_getLsbD_eq fun i l => ?_⟩
    · have := List.all_eq_true.1 q i (List.mem_range.2 l)
      rw [w2 u p i l]; split at this
      · next o => rw [s _ _ (of_decide_eq_true this), decide_eq_true o]; rfl
      · next o => rw [of_decide_eq_true this, decide_eq_false o]; rfl
    · rw [← hom_of V p l, evK_ok a s _ _ (of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 q t (List.mem_range.2 p)) i (List.mem_range.2 l)))]; simp
end LayoutChecks
#print axioms LayoutChecks.gate_ex
