import TowerProofs.BatchRelationRows
import CircuitAlgebra.InstructionSet
/-! The gate rows of a call hold only if the committed final state is that of BLAKE3's seven rounds. -/
set_option linter.unusedSimpArgs false
namespace TowerProofs.Rows
open TowerField BlakeCompression
attribute [local instance] addB mulB zeroB
/-- the keyed permutation inside BLAKE3's compression -/
def E (x : In) : Out := let s := RowChecker.unflat (BlakeCompression.rounds 7 (RowChecker.flat (x.cv.l ++ x.ct.l)) (RowChecker.flat (x.m0.l ++ x.m1.l))); ⟨.of (s.getD · 0) 0, .of (s.getD · 0) 4⟩
def G (a b c d x y : W) : W × W × W × W :=
  let a1 := a + b + x; let d1 := (d ^^^ a1).rotateRight 16; let c1 := c + d1; let b1 := (b ^^^ c1).rotateRight 12
  let a3 := a1 + b1 + y; let d2 := (d1 ^^^ a3).rotateRight 8; let c2 := c1 + d2
  (a3, (b1 ^^^ c2).rotateRight 7, c2, d2)
theorem g0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 0 4 8 12 x y = [(G v0 v4 v8 v12 x y).1, v1, v2, v3, (G v0 v4 v8 v12 x y).2.1, v5, v6, v7, (G v0 v4 v8 v12 x y).2.2.1, v9, v10, v11, (G v0 v4 v8 v12 x y).2.2.2, v13, v14, v15] := rfl
theorem g1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 1 5 9 13 x y = [v0, (G v1 v5 v9 v13 x y).1, v2, v3, v4, (G v1 v5 v9 v13 x y).2.1, v6, v7, v8, (G v1 v5 v9 v13 x y).2.2.1, v10, v11, v12, (G v1 v5 v9 v13 x y).2.2.2, v14, v15] := rfl
theorem g2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 2 6 10 14 x y = [v0, v1, (G v2 v6 v10 v14 x y).1, v3, v4, v5, (G v2 v6 v10 v14 x y).2.1, v7, v8, v9, (G v2 v6 v10 v14 x y).2.2.1, v11, v12, v13, (G v2 v6 v10 v14 x y).2.2.2, v15] := rfl
theorem g3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 3 7 11 15 x y = [v0, v1, v2, (G v3 v7 v11 v15 x y).1, v4, v5, v6, (G v3 v7 v11 v15 x y).2.1, v8, v9, v10, (G v3 v7 v11 v15 x y).2.2.1, v12, v13, v14, (G v3 v7 v11 v15 x y).2.2.2] := rfl
theorem g4 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 0 5 10 15 x y = [(G v0 v5 v10 v15 x y).1, v1, v2, v3, v4, (G v0 v5 v10 v15 x y).2.1, v6, v7, v8, v9, (G v0 v5 v10 v15 x y).2.2.1, v11, v12, v13, v14, (G v0 v5 v10 v15 x y).2.2.2] := rfl
theorem g5 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 1 6 11 12 x y = [v0, (G v1 v6 v11 v12 x y).1, v2, v3, v4, v5, (G v1 v6 v11 v12 x y).2.1, v7, v8, v9, v10, (G v1 v6 v11 v12 x y).2.2.1, (G v1 v6 v11 v12 x y).2.2.2, v13, v14, v15] := rfl
theorem g6 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 2 7 8 13 x y = [v0, v1, (G v2 v7 v8 v13 x y).1, v3, v4, v5, v6, (G v2 v7 v8 v13 x y).2.1, (G v2 v7 v8 v13 x y).2.2.1, v9, v10, v11, v12, (G v2 v7 v8 v13 x y).2.2.2, v14, v15] := rfl
theorem g7 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W) : BlakeCompression.g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 3 4 9 14 x y = [v0, v1, v2, (G v3 v4 v9 v14 x y).1, (G v3 v4 v9 v14 x y).2.1, v5, v6, v7, v8, (G v3 v4 v9 v14 x y).2.2.1, v10, v11, v12, v13, (G v3 v4 v9 v14 x y).2.2.2, v15] := rfl
structure WS where (a b c d : Fin 4 → W)
def WS.l (s : WS) : List W := [s.a 0, s.a 1, s.a 2, s.a 3, s.b 0, s.b 1, s.b 2, s.b 3, s.c 0, s.c 1, s.c 2, s.c 3, s.d 0, s.d 1, s.d 2, s.d 3]
def halfW (e : Fin 4) (s : WS) (x y : Fin 4 → W) : WS :=
  let g := fun c => G (s.a c) (s.b c) (s.c c) (s.d c) (x c) (y c)
  ⟨fun c => (g c).1, fun c => (g (c + e)).2.1, fun c => (g (c + 2)).2.2.1, fun c => (g (c + (0 - e))).2.2.2⟩
theorem round_eq (s : WS) (m : List W) : BlakeCompression.round s.l m =
    (halfW 3 (halfW 1 s (fun c => BlakeCompression.rd m (2 * c)) (fun c => BlakeCompression.rd m (2 * c + 1))) (fun c => BlakeCompression.rd m (8 + 2 * c)) (fun c => BlakeCompression.rd m (8 + 2 * c + 1))).l := by
  simp only [BlakeCompression.round, WS.l, g0, g1, g2, g3, g4, g5, g6, g7]; rfl
def stW (s : WS) (m : Nat → W) : Nat → WS
  | 0 => s
  | h + 1 => halfW (sb h) (stW s m h) (fun c => m (mi h c 0)) (fun c => m (mi h c 1))
theorem perm_lt : ∀ i < 16, perm.getD i 0 < 16 := by decide
theorem sched_lt : ∀ r, ∀ i < 16, sched r i < 16
  | 0, _, h => h
  | r + 1, i, h => sched_lt r _ (perm_lt i h)
theorem rd_perm (M : List W) : ∀ i < 16, BlakeCompression.rd (BlakeCompression.permute M) i = BlakeCompression.rd M (perm.getD i 0) := by
  intro i h
  iterate 16 (cases i; rfl; rename_i i)
  omega
theorem rounds_eq (s m) : ∀ n r M, (∀ i < 16, BlakeCompression.rd M i = m (sched r i)) → BlakeCompression.rounds n (stW s m (2 * r)).l M = (stW s m (2 * (r + n))).l
  | 0, _, _, _ => rfl
  | n + 1, r, M, h => by
    rw [BlakeCompression.rounds, round_eq, show r + (n + 1) = r + 1 + n by omega, ← rounds_eq s m n (r + 1) (BlakeCompression.permute M) fun i hi => by rw [rd_perm M i hi, h _ (perm_lt i hi), sched]]
    have a : sb (2 * r) = 1 := by simp [sb]
    have b : sb (2 * r + 1) = 3 := by simp [sb]
    have c : ∀ (c : Fin 4) y, mi (2 * r) c y = sched r (2 * c + y) := fun c y => by simp [mi]
    have d : ∀ (c : Fin 4) y, mi (2 * r + 1) c y = sched r (8 + 2 * c + y) := fun c y => by
      simp only [mi, show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega]
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, stW, stW, a, b]; simp only [c, d]
    congr 3
    · congr 1 <;> funext c <;> exact h _ (by omega)
    all_goals funext c; exact h _ (by omega)

def Rep (x : Nat → Pl Bool) (v : Fin 4 → W) : Prop := ∀ l < 4, ∀ k c, x l k c = (v c).getLsbD (4 * k.val + l)
theorem Rep.xor {x y u v} (a : Rep x u) (b : Rep y v) : Rep (fun l => pa (x l) (y l)) fun c => u c ^^^ v c :=
  fun l h k c => by rw [BitVec.getLsbD_xor, ← a l h, ← b l h]; rfl
theorem ror (x : W) (r i) (hr : r < 32) (hi : i < 32) : (x.rotateRight r).getLsbD i = x.getLsbD ((i + r) % 32) := by
  rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  by_cases h : i < 32 - r
  · simp only [h, ite_true]; congr 1; omega
  · simp only [h, ite_false, hi, decide_true, Bool.true_and]; congr 1; omega
theorem Rep.rot {x u} (a : Rep x u) (i : Fin 8) : Rep (fun l => rot (x l) i 0) fun c => (u c).rotateRight (4 * i.val) :=
  fun l h k c => by
    rw [ror _ _ _ (by omega) (by omega)]; show x l (k + i) (c + 0) = _
    rw [a l h, Fin.add_zero, Fin.val_add]; congr 1; omega
theorem Rep.col {x u} (a : Rep x u) (j : Fin 4) : Rep (fun l => Rows.rot (x l) 0 j) fun c => u (c + j) :=
  fun l h k c => by show x l (k + 0) (c + j) = _; rw [a l h, Fin.add_zero]
def mj (p r u : Pl Bool) : Pl Bool := fun k c => (p k c + u k c) * (r k c + u k c) + u k c
def Car (p r u : Nat → Pl Bool) : Prop := (∀ c, u 0 0 c = false) ∧ (∀ k c, k ≠ 7 → u 0 (k + 1) c = mj (p 3) (r 3) (u 3) k c) ∧ ∀ l < 3, u (l + 1) = mj (p l) (r l) (u l)
theorem mj_eq : ∀ p r u : Bool, (p + u) * (r + u) + u = Bool.atLeastTwo p r u := by decide
theorem Car.carry {p r u x y} (a : Rep p x) (b : Rep r y) (h : Car p r u) (c) : ∀ n l (k : Fin 8), l < 4 → 4 * k.val + l = n → u l k c = BitVec.carry n (x c) (y c) false
  | 0, l, k, _, e => by
    obtain rfl : l = 0 := by omega
    obtain rfl : k = 0 := by ext; simp; omega
    rw [h.1]; simp
  | n + 1, 0, k, _, e => by
    have q : (k - 1).val = k.val - 1 := by omega
    have := h.2.1 (k - 1) c (by omega)
    rw [show k - 1 + 1 = k by omega] at this
    rw [this, mj, mj_eq, BitVec.carry_succ, a 3 (by omega), b 3 (by omega), h.carry a b c n 3 (k - 1) (by omega) (by omega), show 4 * (k - 1).val + 3 = n by omega]
  | n + 1, l + 1, k, _, e => by
    rw [h.2.2 l (by omega), mj, mj_eq, BitVec.carry_succ, a l (by omega), b l (by omega), h.carry a b c n l k (by omega) (by omega), show 4 * k.val + l = n by omega]
theorem Rep.add {p r u x y} (a : Rep p x) (b : Rep r y) (h : Car p r u) : Rep (fun l => pa (pa (p l) (r l)) (u l)) fun c => x c + y c :=
  fun l hl k c => by
    rw [BitVec.getLsbD_add (by omega), ← h.carry a b c _ l k hl rfl, ← a l hl, ← b l hl, ← Bool.xor_assoc]; rfl
theorem Rep.rot7 {x u v} (a : Rep x v) (e) (h0 : u 0 = Rows.rot (x 3) 1 e) (h : ∀ l < 3, u (l + 1) = Rows.rot (x l) 2 e) : Rep u fun c => (v (c + e)).rotateRight 7 :=
  fun l hl k c => by
    rw [ror _ _ _ (by omega) (by omega)]
    cases l with
    | zero => rw [h0, Rows.rot, a 3 (by omega), Fin.val_add]; congr 1; simp; omega
    | succ l => rw [h l (by omega), Rows.rot, a l (by omega), Fin.val_add]; congr 1; simp; omega
def RepS (s : Nat → St Bool) (v : WS) : Prop := Rep (fun l => (s l).a) v.a ∧ Rep (fun l => (s l).b) v.b ∧ Rep (fun l => (s l).c) v.c ∧ Rep (fun l => (s l).d) v.d
theorem step {h s v} {u : Nat → Nat → Pl Bool} {m₀ m₁ x y} (a : RepS s v) (hx : Rep m₀ x) (hy : Rep m₁ y)
    (c : ∀ j < 6, Car (fun l => (half h (s l) (u l) (m₀ l) (m₁ l)).p j) (fun l => (half h (s l) (u l) (m₀ l) (m₁ l)).r j) fun l => u l j)
    (h0 : u 0 6 = rot (half h (s 3) (u 3) (m₀ 3) (m₁ 3)).x 1 (sb h)) (h1 : ∀ l < 3, u (l + 1) 6 = rot (half h (s l) (u l) (m₀ l) (m₁ l)).x 2 (sb h)) :
    RepS (fun l => (half h (s l) (u l) (m₀ l) (m₁ l)).next) (halfW (sb h) v x y) := by
  have a0 := a.1.add a.2.1 (c 0 (by omega))
  have a1 := a0.add hx (c 1 (by omega))
  have d1 := (a.2.2.2.xor a1).rot 4
  have c1 := a.2.2.1.add d1 (c 2 (by omega))
  have b1 := (a.2.1.xor c1).rot 3
  have a2 := a1.add b1 (c 3 (by omega))
  have a3 := a2.add hy (c 4 (by omega))
  have d2 := (d1.xor a3).rot 2
  have c2 := c1.add d2 (c 5 (by omega))
  exact ⟨a3, (b1.xor c2).rot7 (u := fun l => u l 6) _ h0 h1, c2.col 2, d2.col _⟩
variable (w c d : Nat → Pl Bool)
/-- wires of plane l -/
def U : Nat → Nat → Pl Bool
  | 0 => wire0 w
  | l + 1 => gT w c d l
theorem gT_eq (l g k j) : gT w c d l g k j = gA w l (c l) (d l) (U w c d l) g k j * gB w l (c l) (d l) (U w c d l) g k j + gC w l (c l) (d l) (U w c d l) g k j := by
  cases l <;> rfl
theorem bz : ∀ a : Bool, (0 : Bool) * 0 + a = a := by decide
theorem bx : ∀ a b : Bool, a + b = 0 ↔ b = a := by decide
theorem bm : ∀ a b c d : Bool, a * b + (c + d) = 0 ↔ d = a * b + c := by decide
def w32 (q : Nat) (c : Fin 4) : W := mk 32 fun i => w (io (i % 4) + q) (Fin.ofNat 8 (i / 4)) c
theorem mk_get (n f i) : (mk n f).getLsbD i = (decide (i < n) && f i) := by
  simp only [mk, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases h : i < n <;> simp [h]
theorem rep_lane (q) : Rep (fun l => w (io l + q)) (w32 w q) := fun l h k c => by
  rw [w32, mk_get, decide_eq_true (by omega), Bool.true_and, show (4 * k.val + l) % 4 = l by omega]; congr 1; ext; simp; omega
theorem inv {vc vd} (hc : Rep c vc) (hd : Rep d vd) (n : NPlane w c d) : ∀ h ≤ 14,
    RepS (fun l => st w l (c l) (d l) (U w c d l) h) (stW ⟨w32 w 0, w32 w 1, vc, vd⟩ (fun i => w32 w (2 + i / 4) (Fin.ofNat 4 i)) h)
  | 0, _ => ⟨rep_lane w 0, rep_lane w 1, hc, hd⟩
  | h + 1, hh => by
    have m : ∀ y, Rep (fun l => msg w l h y) fun c => w32 w (2 + mi h c y / 4) (Fin.ofNat 4 (mi h c y)) := fun y l hl k c => by
      rw [← rep_lane w _ l hl]; simp only [msg, Nat.add_assoc]
    have e : ∀ j < 8, (8 * h + j) / 8 = h ∧ (8 * h + j) % 8 = j ∧ 8 * h + j < 112 := fun j _ => by omega
    refine step (u := fun l j => U w c d l (8 * h + j)) (inv hc hd n h (by omega)) (m 0) (m 1) (fun j hj => ⟨fun c => ?_, fun k q hk => ?_, fun l hl => ?_⟩) ?_ fun l hl => ?_
    · simp only [U, wire0, e j (by omega), show j ≠ 6 by omega, ite_false, ite_true]; rfl
    · have := n.1 (8 * h + j) (by omega) k q
      rw [gT_eq] at this
      simp only [gA, gB, gC, e j (by omega), hj, hk, and_false, not_false_eq_true, and_self, ite_true, ite_false, bm] at this
      simp only [U, wire0, e j (by omega), show j ≠ 6 by omega, ite_false, show k + 1 ≠ 0 by omega]; exact this
    · funext k q; show gT w c d l _ k q = _
      rw [gT_eq]; simp only [gA, gB, gC, e j (by omega), hj, show l ≠ 3 by omega, false_and, not_false_eq_true, and_self, ite_true, ite_false]; rfl
    · funext k q
      have := n.1 (8 * h + 6) (by omega) k q
      rw [gT_eq] at this
      simp only [gA, gB, gC, e 6 (by omega), Nat.lt_irrefl, false_and, and_false, ite_true, ite_false, bz, bx] at this
      simp only [U, wire0, e 6 (by omega), ite_true]; exact this
    · funext k q; show gT w c d l _ k q = _
      rw [gT_eq]; simp only [gA, gB, gC, e 6 (by omega), Nat.lt_irrefl, false_and, and_false, show l ≠ 3 by omega, ite_true, ite_false, bz]; rfl
theorem Rep.uniq {x u v} (a : Rep x u) (b : Rep x v) : u = v := by
  funext c; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := (a (i % 4) (by omega) ⟨i / 4, by omega⟩ c).symm.trans (b (i % 4) (by omega) ⟨i / 4, by omega⟩ c)
  rwa [show 4 * (i / 4) + i % 4 = i by omega] at this
theorem fin {vc vd} (hc : Rep c vc) (hd : Rep d vd) (n : NPlane w c d) :
    stW ⟨w32 w 0, w32 w 1, vc, vd⟩ (fun i => w32 w (2 + i / 4) (Fin.ofNat 4 i)) 14 = ⟨w32 w 6, w32 w 7, w32 w 8, w32 w 9⟩ := by
  have r := inv w c d hc hd n 14 (by omega)
  have o : ∀ l < 4, ∀ i < 4, ∀ k j, gT w c d l (112 + i) k j = 0 := fun l hl i hi k j => by
    by_cases e : l = 3
    · exact e ▸ n.1 _ (by omega) k j
    · exact n.2 l (by omega) i hi k j
  have f : ∀ i < 4, ∀ l < 4, ∀ k j, w (io l + (6 + i)) k j = [(st w l (c l) (d l) (U w c d l) 14).a, (st w l (c l) (d l) (U w c d l) 14).b, (st w l (c l) (d l) (U w c d l) 14).c, (st w l (c l) (d l) (U w c d l) 14).d].getD i p0 k j := fun i hi l hl k j => by
    have := o l hl i hi k j
    rw [gT_eq] at this
    simp only [gA, gB, gC, show ¬ 112 + i < 112 by omega, show 112 + i < 116 by omega, false_and, ite_true, ite_false, bz, bx, Nat.add_sub_cancel_left] at this
    rw [← Nat.add_assoc]; exact this
  generalize stW _ _ 14 = s at r
  obtain ⟨a, b, c', d'⟩ := s
  congr 1
  · exact r.1.uniq fun l hl k j => (f 0 (by omega) l hl k j).symm.trans (rep_lane w 6 l hl k j)
  · exact r.2.1.uniq fun l hl k j => (f 1 (by omega) l hl k j).symm.trans (rep_lane w 7 l hl k j)
  · exact r.2.2.1.uniq fun l hl k j => (f 2 (by omega) l hl k j).symm.trans (rep_lane w 8 l hl k j)
  · exact r.2.2.2.uniq fun l hl k j => (f 3 (by omega) l hl k j).symm.trans (rep_lane w 9 l hl k j)
theorem word_lo (j) : (word w j).extractLsb' 0 32 = w32 w (j / 2) (Fin.ofNat 4 (2 * j)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', word, w32, mk_get, wbit, hi, Nat.zero_add, show i < 64 by omega, show i / 32 = 0 by omega, decide_true, Bool.true_and, Nat.add_zero]
theorem word_hi (j) : (word w j).extractLsb' 32 32 = w32 w (j / 2) (Fin.ofNat 4 (2 * j + 1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', word, w32, mk_get, wbit, hi, show 32 + i < 64 by omega, show (32 + i) / 32 = 1 by omega, show (32 + i) % 4 = i % 4 by omega, decide_true, Bool.true_and]
  congr 1; ext; simp; omega
theorem join (a : K) : a.extractLsb' 32 32 ++ a.extractLsb' 0 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_append]; split
  · next h => simp [h]
  · rw [BitVec.getLsbD_extractLsb', show 32 + (i - 32) = i by omega]; simp; omega
def h32 (x y : K) (c : Fin 4) : W := (if c.val < 2 then x else y).extractLsb' (32 * (c.val % 2)) 32
theorem rep_plane (x y) : Rep (plane x y) (h32 x y) := fun l h k c => by
  simp only [plane, h32, BitVec.getLsbD_extractLsb', show 4 * k.val + l < 32 by omega, decide_true, Bool.true_and, Nat.add_assoc]
theorem E_gate (ct : D) : E (gate w ct).1 = (let s := RowChecker.unflat (stW ⟨w32 w 0, w32 w 1, h32 ct.a ct.b, h32 ct.c ct.d⟩ (fun i => w32 w (2 + i / 4) (Fin.ofNat 4 i)) 14).l; ⟨.of (s.getD · 0) 0, .of (s.getD · 0) 4⟩) := by
  rw [← rounds_eq _ _ 7 0 (RowChecker.flat ((gate w ct).1.m0.l ++ (gate w ct).1.m1.l))]
  · simp only [E, gate, D.of, D.l, RowChecker.flat, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, word_lo, word_hi]; rfl
  · intro i h
    simp only [gate, D.of, D.l, RowChecker.flat, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, word_lo, word_hi]
    iterate 16 (cases i; rfl; rename_i i)
    omega
/-- Soundness: the gate rows force the committed final state. -/
theorem n4_sound (ct : D) (n : NPlaneb w ct) : (gate w ct).2 = E (gate w ct).1 := by
  rw [E_gate, fin w _ _ (rep_plane _ _) (rep_plane _ _) n]
  have j : ∀ j, w32 w (j / 2) (Fin.ofNat 4 (2 * j + 1)) ++ w32 w (j / 2) (Fin.ofNat 4 (2 * j)) = word w j := fun j => by rw [← word_lo, ← word_hi, join]
  simp only [gate, D.of, ← j]; rfl
#print axioms n4_sound

/-! The gate tables commute with additive maps (so with evaluation at an instance and with folds over instances). -/
section map
variable {M N : Type} [Add M] [Zero M] [Add N] [Zero N] (φ : M → N) (ha : ∀ x y, φ (x + y) = φ x + φ y) (h0 : φ 0 = 0)
def Pl.map (x : Pl M) : Pl N := fun k c => φ (x k c)
def St.map (s : St M) : St N := ⟨s.a.map φ, s.b.map φ, s.c.map φ, s.d.map φ⟩
include ha in
theorem map_pa (x y : Pl M) : pa (x.map φ) (y.map φ) = (pa x y).map φ := by funext k c; exact (ha _ _).symm
omit [Add M] [Zero M] [Add N] [Zero N] in
theorem map_rot (x : Pl M) (i j) : rot (x.map φ) i j = (rot x i j).map φ := rfl
include ha h0
theorem half_map (h s) (u : Nat → Pl M) (x y) : let a := half h (St.map φ s) (fun j => (u j).map φ) (Pl.map φ x) (Pl.map φ y); let b := half h s u x y
    (∀ j, a.p j = (b.p j).map φ) ∧ (∀ j, a.r j = (b.r j).map φ) ∧ a.x = b.x.map φ ∧ a.next = b.next.map φ := by
  have z : (p0 : Pl N) = Pl.map φ p0 := by funext k c; exact h0.symm
  simp only [half, St.map, map_pa φ ha, map_rot]
  refine ⟨fun j => ?_, fun j => ?_, trivial, trivial⟩ <;>
  · iterate 6 (cases j; rfl; rename_i j)
    exact z
variable (w : Nat → Pl M) (l : Nat) (cc cd : Pl M) (u : Nat → Pl M)
theorem st_map : ∀ h, st (fun x => (w x).map φ) l (cc.map φ) (cd.map φ) (fun g => (u g).map φ) h = (st w l cc cd u h).map φ
  | 0 => rfl
  | h + 1 => by rw [st, st, st_map h]; exact (half_map φ ha h0 h _ _ (msg w l h 0) (msg w l h 1)).2.2.2
theorem hf_map (h) : let a := hf (fun x => (w x).map φ) l (cc.map φ) (cd.map φ) (fun g => (u g).map φ) h; let b := hf w l cc cd u h
    (∀ j, a.p j = (b.p j).map φ) ∧ (∀ j, a.r j = (b.r j).map φ) ∧ a.x = b.x.map φ := by
  have := half_map φ ha h0 h (st w l cc cd u h) (fun j => u (8 * h + j)) (msg w l h 0) (msg w l h 1)
  simp only [hf, st_map φ ha h0]; exact ⟨this.1, this.2.1, this.2.2.1⟩
theorem gA_map (g) : gA (fun x => (w x).map φ) l (cc.map φ) (cd.map φ) (fun g => (u g).map φ) g = (gA w l cc cd u g).map φ := by
  funext k c; simp only [gA, (hf_map φ ha h0 w l cc cd u _).1, Pl.map, apply_ite φ, ha, h0]
theorem gB_map (g) : gB (fun x => (w x).map φ) l (cc.map φ) (cd.map φ) (fun g => (u g).map φ) g = (gB w l cc cd u g).map φ := by
  funext k c; simp only [gB, (hf_map φ ha h0 w l cc cd u _).2.1, Pl.map, apply_ite φ, ha, h0]
theorem gC_map (g) : gC (fun x => (w x).map φ) l (cc.map φ) (cd.map φ) (fun g => (u g).map φ) g = (gC w l cc cd u g).map φ := by
  funext k c; simp only [gC, (hf_map φ ha h0 w l cc cd u _).2.2, st_map φ ha h0, Pl.map, b0, rot, apply_ite φ, ha, h0]
  congr 3; generalize g - 112 = j
  iterate 4 (cases j; rfl; rename_i j)
  exact h0.symm
omit ha [Add M] [Add N] in
theorem wire0_map (g) : wire0 (fun x => (w x).map φ) g = (wire0 w g).map φ := by
  funext k c; simp only [wire0, Pl.map]; split
  · simp only [b0, Pl.map, apply_ite φ]
  · simp only [apply_ite φ, h0]
end map
end TowerProofs.Rows
