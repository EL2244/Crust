import TowerProofs.Blake3GateRows
/-! Completeness: every input of a call has a table that meets the gate rows. -/
set_option linter.unusedSimpArgs false
namespace TowerProofs.Rows.GateComplete
open TowerField BlakeCompression
attribute [local instance] addB mulB zeroB
/-- operands of the six adders; at 6 the word b1 xor c2 -/
def ops (s : WS) (x y : Fin 4 → W) (j : Nat) (c : Fin 4) : W × W :=
  let a1 := s.a c + s.b c + x c; let d1 := (s.d c ^^^ a1).rotateRight 16; let c1 := s.c c + d1; let b1 := (s.b c ^^^ c1).rotateRight 12; let d2 := (d1 ^^^ (a1 + b1 + y c)).rotateRight 8
  [(s.a c, s.b c), (s.a c + s.b c, x c), (s.c c, d1), (a1, b1), (a1 + b1, y c), (c1, d2), (b1 ^^^ (c1 + d2), 0)].getD j (0, 0)
def cy (p : W × W) (n : Nat) : Bool := BitVec.carry n p.1 p.2 false
theorem add' {p r x y} {u : Nat → Pl Bool} (a : Rep p x) (b : Rep r y) (h : ∀ l k c, u l k c = cy (x c, y c) (4 * k.val + l)) : Rep (fun l => pa (pa (p l) (r l)) (u l)) fun c => x c + y c :=
  fun l hl k c => by rw [BitVec.getLsbD_add (by omega), ← a l hl, ← b l hl, ← Bool.xor_assoc]; exact congrArg _ (h l k c)
theorem stepT {h s v} {u : Nat → Nat → Pl Bool} {m₀ m₁ x y} (a : RepS s v) (hx : Rep m₀ x) (hy : Rep m₁ y) (c : ∀ j < 6, ∀ l k c, u l j k c = cy (ops v x y j c) (4 * k.val + l)) (b : Rep (u · 6) (halfW (sb h) v x y).b) :
    let H := fun l => half h (s l) (u l) (m₀ l) (m₁ l)
    RepS (fun l => (H l).next) (halfW (sb h) v x y) ∧ Rep (fun l => (H l).x) (fun c => (ops v x y 6 c).1) ∧ ∀ j < 6, Rep (fun l => (H l).p j) (fun c => (ops v x y j c).1) ∧ Rep (fun l => (H l).r j) fun c => (ops v x y j c).2 := by
  have a0 := add' a.1 a.2.1 (c 0 (by omega))
  have a1 := add' a0 hx (c 1 (by omega))
  have d1 := (a.2.2.2.xor a1).rot 4
  have c1 := add' a.2.2.1 d1 (c 2 (by omega))
  have b1 := (a.2.1.xor c1).rot 3
  have a2 := add' a1 b1 (c 3 (by omega))
  have a3 := add' a2 hy (c 4 (by omega))
  have d2 := (d1.xor a3).rot 2
  have c2 := add' c1 d2 (c 5 (by omega))
  exact ⟨⟨a3, b, c2.col 2, d2.col _⟩, b1.xor c2, fun | 0, _ => ⟨a.1, a.2.1⟩ | 1, _ => ⟨a0, hx⟩ | 2, _ => ⟨a.2.2.1, d1⟩ | 3, _ => ⟨a1, b1⟩ | 4, _ => ⟨a2, hy⟩ | 5, _ => ⟨c1, d2⟩⟩
def lanes (V : Nat → Fin 4 → W) (e : Nat → Pl Bool) (x : Nat) : Pl Bool := fun k c => if x < 20 then (V (x % 10) c).getLsbD (4 * k.val + (x / 10 + 1)) else if x < 32 then e (x - 20) k c
  else if x < 52 then (V ((x - 2) % 10) c).getLsbD (4 * k.val + (x - 32) / 10 * 3) else e (x - 40) k c
theorem lane_io (V e q) (h : q < 10) : Rep (fun l => lanes V e (io l + q)) (V q) := fun l hl k c => by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp only [io, lanes, Nat.reduceEqDiff, ite_true, ite_false]
  all_goals (repeat' split) <;> first | omega | (congr 2 <;> omega)
theorem lane_xl (V e y) : lanes V e (xl y) = e y := by
  funext k c; unfold lanes xl; (repeat' split) <;> first | omega | (congr 1 <;> omega)
theorem lane_word {V} (e) (ws : Nat → K) (j) (l : j < 20) (h : V (j / 2) = h32 (ws (j / 2 * 2)) (ws (j / 2 * 2 + 1))) : word (lanes V e) j = ws j := by
  rw [← join (word _ j), word_lo, word_hi, (rep_lane _ _).uniq (lane_io V e _ (by omega)), h, ← join (ws j)]
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · simp only [h32, Fin.val_ofNat, show (2 * (2 * i) + 1) % 4 = 1 by omega, show 2 * (2 * i) % 4 = 0 by omega, show 2 * i / 2 * 2 = 2 * i by omega]; rfl
  · simp only [h32, Fin.val_ofNat, show (2 * (2 * i + 1) + 1) % 4 = 3 by omega, show 2 * (2 * i + 1) % 4 = 2 by omega, show (2 * i + 1) / 2 * 2 = 2 * i by omega]; rfl
theorem st_congr {w : Nat → Pl Bool} {l c d u u'} (e : ∀ h < 14, ∀ j < 7, u (8 * h + j) = u' (8 * h + j)) : ∀ h ≤ 14, st w l c d u h = st w l c d u' h
  | 0, _ => rfl
  | h + 1, m => by simp only [st, half, st_congr e h (by omega), e h m, Nat.reduceLT]
theorem hf_congr {w : Nat → Pl Bool} {l c d u u'} (e : ∀ h < 14, ∀ j < 7, u (8 * h + j) = u' (8 * h + j)) (h) (m : h < 14) : hf w l c d u h = hf w l c d u' h := by
  simp only [hf, half, st_congr e h (by omega), e h m, Nat.reduceLT]
variable (iv : Nat → Fin 4 → W) (vc vd : Fin 4 → W)
def mw (i : Nat) : W := iv (2 + i / 4) (Fin.ofNat 4 i)
def S : Nat → WS := stW ⟨iv 0, iv 1, vc, vd⟩ (mw iv)
def op (h : Nat) : Nat → Fin 4 → W × W := ops (S iv vc vd h) (fun c => mw iv (mi h c 0)) fun c => mw iv (mi h c 1)
/-- the true wires -/
def tw (l g : Nat) : Pl Bool := fun k c => if g % 8 = 6 then ((S iv vc vd (g / 8 + 1)).b c).getLsbD (4 * k.val + l) else cy (op iv vc vd (g / 8) (g % 8) c) (4 * k.val + l)
def V (q : Nat) : Fin 4 → W := let s := S iv vc vd 14; if q < 6 then iv q else [s.a, s.b, s.c, s.d].getD (q - 6) s.a
def tb : Nat → Pl Bool := lanes (V iv vc vd) fun y k => if 84 ≤ y then tw iv vc vd 0 (8 * (y - 74) + 6) k else if k = 0 then tw iv vc vd 0 (8 * (y / 8) + 6) (Fin.ofNat 8 y) else tw iv vc vd 0 (8 * (y / 6) + y % 6) k
theorem tb_io (q) (h : q < 10) : Rep (fun l => tb iv vc vd (io l + q)) (V iv vc vd q) := lane_io _ _ q h
theorem tw6 (l h k c) : tw iv vc vd l (8 * h + 6) k c = ((op iv vc vd h 6 (c + sb h)).1.rotateRight 7).getLsbD (4 * k.val + l) := by
  rw [tw, if_pos (by omega), show (8 * h + 6) / 8 = h by omega]; rfl
theorem twj (l h j k c) (m : j < 6) : tw iv vc vd l (8 * h + j) k c = cy (op iv vc vd h j c) (4 * k.val + l) := by
  rw [tw, if_neg (by omega), show (8 * h + j) / 8 = h by omega, show (8 * h + j) % 8 = j by omega]
theorem tb_b (h) (m : h < 14) : b0 (tb iv vc vd) h = tw iv vc vd 0 (8 * h + 6) := by
  funext k c; simp only [b0, tb, lane_xl]; split
  · subst h; exact lane_io _ _ 7 (by omega) 0 (by omega) k c
  · split
    · rw [if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [if_neg (by omega), if_pos trivial]; congr 1; omega; ext; simp
theorem tb_c (h j k) (m : h < 14) (n : j < 6) (z : k ≠ 0) : tb iv vc vd (xl (6 * h + j)) k = tw iv vc vd 0 (8 * h + j) k := by
  simp only [tb, lane_xl]; rw [if_neg (by omega), if_neg z]; congr 1; omega
variable {vc vd} {c d : Nat → Pl Bool} (hc : Rep c vc) (hd : Rep d vd)
include hc hd
theorem invT : ∀ h, RepS (fun l => st (tb iv vc vd) l (c l) (d l) (tw iv vc vd l) h) (S iv vc vd h) ∧ let H := fun l => hf (tb iv vc vd) l (c l) (d l) (tw iv vc vd l) h
    RepS (fun l => (H l).next) (S iv vc vd (h + 1)) ∧ Rep (fun l => (H l).x) (fun c => (op iv vc vd h 6 c).1) ∧ ∀ j < 6, Rep (fun l => (H l).p j) (fun c => (op iv vc vd h j c).1) ∧ Rep (fun l => (H l).r j) fun c => (op iv vc vd h j c).2 := fun h => by
  have m : ∀ h y, y < 2 → Rep (fun l => msg (tb iv vc vd) l h y) fun c => mw iv (mi h c y) := fun h y _ l hl k c => by
    have := sched_lt (h / 2) (8 * (h % 2) + 2 * c + y) (by omega)
    have e := lane_io (V iv vc vd) (fun y k => tb iv vc vd (xl y) k) (2 + mi h c y / 4) (by unfold mi; omega) l hl k (Fin.ofNat 4 (mi h c y))
    simp only [tb, lane_xl] at e; simp only [msg, Nat.add_assoc, tb, e, V]; rw [if_pos (by unfold mi; omega)]; rfl
  have s := fun h a => And.intro a (stepT (h := h) (s := fun l => st (tb iv vc vd) l (c l) (d l) (tw iv vc vd l) h) (v := S iv vc vd h) (u := fun l j => tw iv vc vd l (8 * h + j)) a (m h 0 (by omega)) (m h 1 (by omega))
    (fun j n l k c => twj iv vc vd l h j k c n) fun l _ k c => tw6 iv vc vd l h k c)
  induction h with
  | zero => exact s 0 ⟨tb_io iv vc vd 0 (by omega), tb_io iv vc vd 1 (by omega), hc, hd⟩
  | succ h ih => exact s _ ih.2.1
theorem nxt {l h j} (hl : l < 4) (n : j < 6) (k q) : let H := hf (tb iv vc vd) l (c l) (d l) (tw iv vc vd l) h
    mj (H.p j) (H.r j) (tw iv vc vd l (8 * h + j)) k q = cy (op iv vc vd h j q) (4 * k.val + l + 1) := by
  have := (invT iv hc hd h).2.2.2 j n; intro H; rw [mj, mj_eq, show H.p j k q = _ from this.1 l hl k q, show H.r j k q = _ from this.2 l hl k q, twj _ _ _ _ _ _ _ _ n, cy, cy, BitVec.carry_succ]
theorem UT : ∀ l < 4, ∀ h < 14, ∀ j < 7, U (tb iv vc vd) c d l (8 * h + j) = tw iv vc vd l (8 * h + j)
  | 0, _, h, m, j, n => by
    simp only [U, wire0, show (8 * h + j) / 8 = h by omega, show (8 * h + j) % 8 = j by omega]; split
    · subst j; exact tb_b iv vc vd h m
    · funext k q; split
      · subst k; rw [twj _ _ _ _ _ _ _ _ (by omega)]; simp [cy]; rfl
      · rw [tb_c iv vc vd h j k m (by omega) ‹_›]
  | l + 1, hl, h, m, j, n => by
    have ih := UT l (by omega); funext k q; show gT _ c d l _ k q = _
    rw [gT_eq]; simp only [gA, gB, gC, show (8 * h + j) / 8 = h by omega, show (8 * h + j) % 8 = j by omega, show 8 * h + j < 112 by omega, show l ≠ 3 by omega, hf_congr ih h m, ih h m j n, false_and, not_false_eq_true, and_true, true_and, ite_true, ite_false]
    by_cases e : j < 6
    · simp only [e, ite_true]; rw [twj _ _ _ (l + 1) _ _ _ _ e]; exact nxt iv hc hd (by omega) e k q
    · obtain rfl : j = 6 := by omega
      simp only [e, ite_true, ite_false, bz]; rw [tw6, ror _ _ _ (by omega) (by omega), rot]; refine ((invT iv hc hd h).2.2.1 l (by omega) _ _).trans ?_; congr 1; omega
theorem last (l) (hl : l < 4) (i) (m : i < 4) (k q) : gT (tb iv vc vd) c d l (112 + i) k q = 0 := by
  have r := (invT iv hc hd 14).1; have e : tb iv vc vd (io l + (6 + i)) k q = _ := lane_io _ _ (6 + i) (by omega) l hl k q
  rw [gT_eq]; simp only [gA, gB, gC, show ¬ 112 + i < 112 by omega, show 112 + i < 116 by omega, false_and, ite_true, ite_false, bz, bx, Nat.add_sub_cancel_left, st_congr (UT iv hc hd l hl) 14 (by omega), Nat.add_assoc, e]
  match i, m with
  | 0, _ => exact (r.1 l hl k q).symm
  | 1, _ => exact (r.2.1 l hl k q).symm
  | 2, _ => exact (r.2.2.1 l hl k q).symm
  | 3, _ => exact (r.2.2.2 l hl k q).symm
theorem n4 : NPlane (tb iv vc vd) c d := by
  refine ⟨fun g m k q => ?_, fun l hl => last iv hc hd l (by omega)⟩
  by_cases a : g < 112
  · obtain ⟨h, j, n, rfl⟩ : ∃ h j, j < 8 ∧ g = 8 * h + j := ⟨g / 8, g % 8, by omega, by omega⟩
    have ih := UT iv hc hd 3 (by omega)
    rw [gT_eq]; simp only [gA, gB, gC, show (8 * h + j) / 8 = h by omega, show (8 * h + j) % 8 = j by omega, a, hf_congr ih h (by omega), true_and, ite_true]
    by_cases e : j < 6
    · by_cases z : k = 7
      · simp only [e, z, not_true, and_false, ite_true, ite_false]; rfl
      · simp only [e, z, not_false_eq_true, and_self, ite_true, ite_false, bm, ih h (by omega) j (by omega)]
        rw [tb_c iv vc vd h j _ (by omega) e (by omega), twj _ _ _ 0 _ _ _ _ e, show 4 * (k + 1).val + 0 = 4 * k.val + 3 + 1 by omega]; exact (nxt iv hc hd (by omega) e k q).symm
    · simp only [e, false_and, ite_false, bz]; split
      · rw [bx, tb_b iv vc vd h (by omega), tw6, ror _ _ _ (by omega) (by omega), rot]; refine Eq.trans ?_ ((invT iv hc hd h).2.2.1 3 (by omega) _ _).symm; congr 1; omega
      · rfl
  · by_cases b : g < 116
    · have := last iv hc hd 3 (by omega) (g - 112) (by omega) k q; rwa [show 112 + (g - 112) = g by omega] at this
    · rw [gT_eq]; simp only [gA, gB, gC, a, b, false_and, ite_false]; rfl
omit hc hd
theorem n4_full (ws : Nat → K) (ct : D) : ∃ w, NPlaneb w ct ∧ ∀ j < 12, word w j = ws j :=
  ⟨_, n4 (fun q => h32 (ws (q * 2)) (ws (q * 2 + 1))) (rep_plane _ _) (rep_plane _ _), fun j m => lane_word _ ws j (by omega) (if_pos (by omega))⟩
theorem any_words (ws : Nat → K) : ∃ w, ∀ j < 20, word w j = ws j := ⟨lanes (fun q => h32 (ws (q * 2)) (ws (q * 2 + 1))) fun _ => p0, fun j m => lane_word _ ws j m rfl⟩
#print axioms n4_full
end TowerProofs.Rows.GateComplete
