import LayoutCheckers.GateTableChecker
import LayoutCheckers.InstanceGateSpec
import CellCircuit.PlaneLayerSoundness
/-! A dump that passes gateOk makes o the output of BLAKE3, with the adder and selector rows. -/
set_option linter.deprecated false
namespace LayoutChecks
open TowerField CompiledCircuits BlakeCompression Bits
def evN (x : Nat → Bool) (m : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => evN x m n ^^ (m.testBit n && x n)
theorem evN_xor (x a b) : ∀ n, evN x (a ^^^ b) n = (evN x a n ^^ evN x b n)
  | 0 => rfl
  | n + 1 => by
    rw [evN, evN, evN, evN_xor x a b n, Nat.testBit_xor]
    cases evN x a n <;> cases evN x b n <;> cases a.testBit n <;> cases b.testBit n <;> cases x n <;> rfl
theorem evN_pow (x i) : ∀ n, evN x (2 ^ i) n = (decide (i < n) && x i)
  | 0 => by simp [evN]
  | n + 1 => by
    rw [evN, evN_pow x i n, Nat.testBit_two_pow]
    by_cases c : i = n
    · simp [c]
    · simp [c, Nat.le_iff_lt_or_eq]
/-- an additive reading of masks under which the facts hold -/
structure Ev (e : Nat → Bool) (F : Nat → Nat → Nat × Nat × Nat) : Prop where
  x : ∀ a b, e (a ^^^ b) = (e a ^^ e b)
  f : ∀ l p, (e (F l p).1 && e (F l p).2.1) = e (F l p).2.2
def Rp (e : Nat → Bool) (s : SW) (x : W) : Prop := ∀ i < 32, e (s.getD i 0) = x.getLsbD i
def RL (e : Nat → Bool) := List.Forall₂ (Rp e)
theorem mkS_get {f i} (h : i < 32) : (mkS f).getD i 0 = f i := by simp [mkS, List.getD, h]
variable {e F} (E : Ev e F) {p r : SW} {x y : W}
theorem RL.set : ∀ {s v}, RL e s v → Rp e p x → ∀ i, RL e (s.set i p) (v.set i x)
  | _, _, .nil, _, _ => .nil
  | _, _, .cons _ b, h, 0 => .cons h b
  | _, _, .cons a b, h, i + 1 => .cons a (RL.set b h i)
theorem set_rd : ∀ (s : List W) i, s.set i (rd s i) = s
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: s, i + 1 => congrArg (a :: ·) (set_rd s i)
theorem Rp.ro (a : Rp e p x) {n} (h : n < 32) : Rp e (ro p n) (x.rotateRight n) := fun i l => by
  rw [LayoutChecks.ro, mkS_get l, a _ (by omega), BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h]
  by_cases c : i < 32 - n
  · simp only [c, ite_true]; congr 1; omega
  · simp only [c, ite_false, l, decide_true, Bool.true_and]; congr 1; omega
include E
theorem Ev.z : e 0 = false := by have := E.x 0 0; simpa using this
theorem RL.get : ∀ {s v}, RL e s v → ∀ i, Rp e (rs s i) (rd v i)
  | _, _, .nil, _ => fun _ _ => by simp [rs, rd, E.z]
  | _, _, .cons a _, 0 => a
  | _, _, .cons _ b, i + 1 => RL.get b i
theorem Rp.xs (a : Rp e p x) (b : Rp e r y) : Rp e (xs p r) (x ^^^ y) := fun i l => by
  rw [LayoutChecks.xs, mkS_get l, E.x, a i l, b i l, BitVec.getLsbD_xor]
theorem add_ok {n j s} (h : add F n j p r = some s) (a : Rp e p x) (b : Rp e r y) : Rp e s (x + y) := fun i l => by
  simp only [add, Option.ite_none_right_eq_some, Option.some.injEq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := (Word.carry_iff x y false (fun i => e (car F n j i)) 31).1 ⟨E.z, fun i l => by
    have f := E.f (i % 4) (pos n j (i / 4))
    rw [(h.1 i l).1, (h.1 i l).2, E.x, E.x, mkS_get (by omega), a i (by omega), b i (by omega)] at f
    rw [f, car, E.x, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]⟩ i (by omega)
  rw [← h.2, xs, mkS_get l, E.x, a.xs E b i l, mkS_get l, BitVec.getLsbD_add l, ← this, BitVec.getLsbD_xor, Bool.xor_assoc]
theorem ren_ok {n s} (h : ren F n p = some s) (a : Rp e p x) : Rp e s x := fun i l => by
  simp only [ren, Option.ite_none_right_eq_some, Option.some.injEq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rw [← h.2, mkS_get l, E.x, ← E.f, h.1 i l, E.z, a i l]; simp
omit E in
def hW (s : List W) (a b c d : Nat) (m : W) (r1 r2 : Nat) : List W :=
  let s := s.set a (rd s a + rd s b + m); let s := s.set d ((rd s d ^^^ rd s a).rotateRight r1)
  let s := s.set c (rd s c + rd s d); s.set b ((rd s b ^^^ rd s c).rotateRight r2)
theorem hG_ok {n j s a b c d r1 r2 t v} (h : hG F n j s a b c d p r1 r2 = some t) (h1 : r1 < 32) (h2 : r2 < 32) (R : RL e s v) (m : Rp e p x) :
    RL e t (hW v a b c d x r1 r2) := by
  simp only [hG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, a1, _, a2, _, a3, rfl⟩ := h
  have R1 := R.set (add_ok E a2 (add_ok E a1 (R.get E a) (R.get E b)) m) a
  have R2 := R1.set (((R1.get E d).xs E (R1.get E a)).ro h1) d
  have R3 := R2.set (add_ok E a3 (R2.get E c) (R2.get E d)) c
  exact R3.set (((R3.get E b).xs E (R3.get E c)).ro h2) b
theorem gS_ok {n s a b c d t v} (h : gS F n a b c d p r s = some t) (m : Rp e p x) (m' : Rp e r y) (R : RL e s v) : RL e t (g v a b c d x y) := by
  simp only [gS, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨_, a1, _, a2, _, a3, rfl⟩ := h
  have R1 := hG_ok E a2 (by omega) (by omega) (hG_ok E a1 (by omega) (by omega) R m) m'
  have := R1.set (ren_ok E a3 (R1.get E b)) b
  rwa [set_rd] at this
theorem rounds_ok : ∀ k n {s m t v w}, roundsS F k n s m = some t → RL e s v → RL e m w → RL e t (rounds k v w)
  | 0, _, _, _, _, _, _, h, R, _ => Option.some.inj h ▸ R
  | k + 1, n, _, _, _, _, _, h, R, M => by
    simp only [roundsS, roundS, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨_, a0, _, a1, _, a2, _, a3, _, a4, _, a5, _, a6, a7⟩, h⟩ := h
    have m := M.get E
    exact rounds_ok k _ h (gS_ok E a7 (m _) (m _) (gS_ok E a6 (m _) (m _) (gS_ok E a5 (m _) (m _) (gS_ok E a4 (m _) (m _)
      (gS_ok E a3 (m _) (m _) (gS_ok E a2 (m _) (m _) (gS_ok E a1 (m _) (m _) (gS_ok E a0 (m _) (m _) R))))))))
      (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i _ => m i)))

theorem spec_of {b d} {sel : Bool} {Wk o : Nat → K} (hio : ∀ j i, 166 ≤ j → j < 193 → i < 64 → j < 180 ∨ 188 ≤ j ∨ (j < 184 ∧ sel) → e (io j i) = (zOf Wk o j).getLsbD i)
    (hom : ∀ t < 8, ∀ i < 64, e (om b d t i) = (o t).getLsbD i)
    (h : (roundsS F 7 0 s0 ((List.range' 336 16).map hf)).any (last b d F sel) = true) : GateSpec sel Wk o := by
  obtain ⟨v, h, L⟩ := Option.any_eq_true _ _ |>.1 h
  have zo : ∀ t < 4, zOf Wk o (184 + t) = o t := fun t c => by rw [zOf, if_pos (by omega), Nat.add_sub_cancel_left]
  have zh : ∀ t < 4, zHi sel Wk o (180 + t) = o (4 + t) ^^^ if sel then zOf Wk o (180 + t) else 0#64 := fun t c => by
    have w : ∀ t < 4, vwd (180 + t - 122) = 180 + t - 116 := by decide
    rw [zHi, if_pos (by omega), zOf, if_neg (show ¬ (184 ≤ 180 + t ∧ _) by omega), w t c, show 180 + t - 176 = 4 + t by omega]
  have zz : Cell.HiRel (zHi sel Wk o) = ((zOf Wk o 167).getLsbD 56 = true → (zOf Wk o 167).getLsbD 63 = true → halves (zHi sel Wk o) (2 * 180) 8 = (List.range 8).map fun i =>
      rd (rounds 7 (halves (zOf Wk o) 352 8 ++ IV.take 4 ++ [half (zOf Wk o) 332, half (zOf Wk o) 333, half (zOf Wk o) 334 &&& 0xff#32, half (zOf Wk o) 335 &&& 0xff#32])
        (halves (zOf Wk o) 336 16)) (i + 8) ^^^ rd (halves (zOf Wk o) 352 8) i) := rfl
  unfold GateSpec; rw [zz]
  generalize zOf Wk o = z at *
  have H : ∀ q, 332 ≤ q → q < 360 → Rp e (hf q) (half z q) := fun q a c i l => by
    rw [hf, mkS_get l, hio _ _ (by omega) (by omega) (by omega) (by omega), half, BitVec.getLsbD_extractLsb']; simp [l]
  have Hs : ∀ q n, 332 ≤ q → q + n ≤ 360 → RL e ((List.range' q n).map hf) (halves z q n) := fun q n a c =>
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i m => by have := List.mem_range'_1.1 m; exact H i (by omega) (by omega)))
  have l8 : ∀ {p x}, Rp e p x → Rp e (lo8 p) (x &&& 0xff#32) := fun a i l => by
    have f : ∀ i < 32, (0xff#32).getLsbD i = decide (i < 8) := by decide +kernel
    rw [lo8, mkS_get l, BitVec.getLsbD_and, f i l, ← a i l]; split <;> simp [*, E.z]
  have R := (rounds_ok E 7 0 h (v := BlockPlanes.st z (fun _ _ => false) 0) (List.rel_append (List.rel_append (Hs _ _ (by omega) (by omega))
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun c _ i l => by
      rw [mkS_get l, apply_ite e, hio _ _ (by omega) (by omega) (by omega) (by omega), E.z, BlockPlanes.bt]
      cases (z 167).getLsbD 56 <;> simp))))
    (.cons (H _ (by omega) (by omega)) (.cons (H _ (by omega) (by omega)) (.cons (l8 (H _ (by omega) (by omega))) (.cons (l8 (H _ (by omega) (by omega))) .nil)))))
    (Hs _ _ (by omega) (by omega))).get E
  generalize hV : rounds 7 _ _ = V at R
  simp only [last, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at L
  have T : ∀ {l p a b c}, F l p = (a, b, c) → (e a && e b) = e c := fun {l p _ _ _} k => by have := E.f l p; rwa [k] at this
  have O : ∀ i < 8, ∀ b < 32, ∀ k, e ((rs v (2 * (i / 2) + k + (32 * (i % 2) + b) / 32)).getD ((32 * (i % 2) + b) % 32) 0) = (rd V (i + k)).getLsbD b := fun i _ b c k => by
    rw [← R _ b c, show 2 * (i / 2) + k + (32 * (i % 2) + b) / 32 = i + k by omega, show (32 * (i % 2) + b) % 32 = b by omega]
  refine ⟨.trans (BlockPlanes.halves8 (q := 184) (f := fun i => rd V i ^^^ rd V (i + 8)) fun i x b y => ?_) (by rw [← hV]; rfl), ?_,
    fun s u x on => BitVec.eq_of_getLsbD_eq fun b y => ?_, fun on x => .trans (BlockPlanes.halves8 (f := fun i => rd V (i + 8) ^^^ rd (halves z 352 8) i) fun i l b y => ?_)
      (by rw [← hV]; simp only [BlockPlanes.st, BlockPlanes.bt, on, if_true, List.map_id'])⟩
  · obtain ⟨a, c, -⟩ := (L (32 * (i % 2) + b) (by omega)).1.1 (i / 2) (by omega)
    have c := congrArg e c
    rw [E.x, E.x, ← E.f, a, E.z, hom _ (by omega) _ (by omega), O i x b y 8] at c
    rw [BlockPlanes.bt, zo _ (by omega), BitVec.getLsbD_xor, ← show _ = (rd V i).getLsbD b from O i x b y 0]; simpa using c
  · have io' := fun j i a c d => hio j i (by omega) c d (.inr (.inl a))
    have c := (Word.carry_iff (z 188) (z 189) (Block.cin z) (fun b => e (io 190 b)) 64).1 ⟨by
      have := T ((L 1 (by omega)).2.2.2.resolve_left (by omega))
      rw [if_pos rfl, E.x, E.z, io' 191 1 (by omega) (by omega) (by omega)] at this
      simpa [Block.cin] using this, fun b l => by
      have := T (L b l).2.1
      rwa [E.x, E.x, E.x, io' 188 b (by omega) (by omega) l, io' 189 b (by omega) (by omega) l] at this⟩
    refine ⟨BitVec.eq_of_getLsbD_eq fun b y => ?_, ?_, fun i l => ?_, BitVec.eq_of_getLsbD_eq fun b y => ?_⟩
    · rw [BitVec.getLsbD_add_add_bool y, ← c b (by omega), io' _ _ (by omega) (by omega) y, BitVec.getLsbD_xor, BitVec.getLsbD_xor, Bool.xor_assoc]
    · rw [← io' 191 0 (by omega) (by omega) (by omega), show io 191 0 = io 190 64 from congrArg (2 ^ ·) rfl, c 64 (by omega)]
      simp [BitVec.carry, Nat.mod_eq_of_lt (z 188).isLt, Nat.mod_eq_of_lt (z 189).isLt]
    · by_cases y : i < 64
      · have := T ((L i y).2.2.2.resolve_left (by omega))
        rw [if_neg (by omega), E.z, io' _ _ (by omega) (by omega) y] at this; exact this.symm
      · exact BitVec.getLsbD_of_ge _ _ (by omega)
    · have := T (L b y).2.2.1
      rw [io' _ _ (by omega) (by omega) y, io' _ _ (by omega) (by omega) y, io' _ _ (by omega) (by omega) y] at this
      rw [BitVec.getLsbD_and, this]
  · have := T ((L b y).1.2.resolve_left (by simp [s]) u x)
    have w : ∀ u < 12, 166 ≤ RowChecker.inW u ∧ RowChecker.inW u < 180 := by decide
    rw [E.x, E.z, hio _ _ (by omega) (by omega) (by omega) (by omega), on, hio _ _ (by omega) (by omega) y (.inr (.inr ⟨by omega, s⟩)),
      hio _ _ (w u x).1 (by have := w u x; omega) y (.inl (w u x).2)] at this
    exact bne_eq_false_iff_eq.1 this
  · have := T ((L (32 * (i % 2) + b) (by omega)).1.1 (i / 2) (by omega)).2.2
    have k : (rd (halves z 352 8) i).getLsbD b = (z (176 + i / 2)).getLsbD (32 * (i % 2) + b) := by
      rw [BlockPlanes.halves8 (q := 176) (f := fun i => (z (176 + i / 2)).extractLsb' (32 * (i % 2)) 32) fun _ _ _ l => by simp [l, BlockPlanes.bt]]; simp [rd, l, y]
    rw [E.x, E.x, O i l b y 8, hio _ _ (by omega) (by omega) (by omega) (by omega), x, hio (176 + _) _ (by omega) (by omega) (by omega) (by omega),
      hom _ (by omega) _ (by omega), Bool.true_and] at this
    rw [BlockPlanes.bt, zh _ (by omega), BitVec.getLsbD_xor, BitVec.getLsbD_xor, k, ← this]
    cases sel
    · simp [E.z, Bool.xor_comm]
    · rw [if_pos rfl, if_pos rfl, hio _ _ (by omega) (by omega) (by omega) (.inr (.inr ⟨by omega, rfl⟩))]
      cases BitVec.getLsbD (z (180 + _)) _ <;> simp [Bool.xor_comm]
omit E

variable (b d sel) (Wk : Nat → K)
structure Val (e : Nat → Bool) : Prop where
  x : ∀ a c, e (a ^^^ c) = (e a ^^ e c)
  z : e 0 = false
  t : ∀ {l p}, l < 4 → p < 4096 → e (tv l p) = low b d sel Wk (l + 1) p
  b : ∀ {j}, j < 6400 → e (2 ^ j) = bit b d sel Wk j
theorem val_ex : ∃ e, Val b d sel Wk e := by
  obtain ⟨n, h⟩ : ∃ n, 22784 ≤ n := ⟨_, Nat.le_refl _⟩
  refine ⟨(evN (fun j => if j < 6400 then bit b d sel Wk j else low b d sel Wk ((j - 6400) / 4096 + 1) ((j - 6400) % 4096)) · n),
    fun _ _ => evN_xor .., by simpa using evN_xor _ 0 0 n, fun {l p} a c => ?_, fun a => ?_⟩
  · rw [tv, evN_pow, if_neg (by omega), decide_eq_true (by omega), show (6400 + 4096 * l + p - 6400) / 4096 = l by omega,
      show (6400 + 4096 * l + p - 6400) % 4096 = p by omega, Bool.true_and]
  · rw [evN_pow, if_pos a, decide_eq_true (by omega), Bool.true_and]
theorem masks_ok (V : Val b d sel Wk e) {l} (a : l < 4) : ∀ n, (masks b d l n).size = n ∧ ∀ c, e (nm l (masks b d l n) c) =
    if c < 10497 + n then node b d sel Wk l (low b d sel Wk l) c else false
  | 0 => ⟨rfl, fun c => by
    rw [nm, node, leaf]
    by_cases p : c ≤ 10496
    · rw [if_pos p, if_pos (show c < _ by omega)]
      split
      · exact V.z
      split
      · cases l
        · exact V.z
        · rw [if_neg (by omega), V.t (by omega) (by omega), Nat.add_sub_cancel]
      · exact V.b (by omega)
    · rw [if_neg p, if_neg (show ¬ c < _ by omega), show ∀ i, (masks b d l 0).getD i 0 = 0 from fun _ => rfl]; exact V.z⟩
  | n + 1 => by
    obtain ⟨s, h⟩ := masks_ok V a n
    refine ⟨by simp [masks, s], fun c => ?_⟩
    by_cases k : c = 10497 + n
    · rw [if_pos (by omega), node, if_neg (by omega), if_neg (by omega), if_neg (by omega), nm, if_neg (by omega), masks,
        Array.getD_eq_getD_getElem?, Array.getElem?_push, if_pos (by omega), Option.getD_some, V.x, V.x, h, h, h, k,
        show d.DG[l]! + (10497 + n) - 10496 = d.DG[l]! + n + 1 by omega]
    · rw [show nm l (masks b d l (n + 1)) c = nm l (masks b d l n) c by
        unfold nm; split; rfl
        rw [masks, Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg (by omega), Array.getD_eq_getD_getElem?], h]
      exact if_congr (by omega) rfl rfl
theorem gate_sound (h : gateOk b d sel = true) (G : Gates b d sel Wk) : GateSpec sel Wk (out b d sel Wk) := by
  obtain ⟨e, V⟩ := val_ex b d sel Wk
  simp only [gateOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine spec_of (e := e) ⟨V.x, fun l p => ?_⟩ (fun j i a1 a2 a3 a4 => ?_) (fun t a i c => ?_) h.2
  · split
    swap
    · simp [V.z]
    rename_i c
    have n : ∀ k < 5, _ := fun k q => ((masks_ok b d sel Wk V c.1 (min (wd b d.DG[l]!) 100000)).2 (dg b d l k p)).trans (if_pos (by have := h.1.2 l c.1 k q p c.2; omega))
    have t : e (if zr b d l p then 0 else tv l p) = low b d sel Wk (l + 1) p := by
      split
      · next z =>
        simp only [zr, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at z
        rw [V.z]; split at z <;> rw [decide_eq_true_eq] at z
        · subst l; exact (G.1 p z.2.1 (by simp [z.1]) z.2.2).symm
        · exact (G.2 l (by omega) p c.2 (by simp [z.1]) z.2).symm
      · exact V.t c.1 c.2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, if_pos c.1]
    simp only [fact, Option.map_some, Option.getD_some, V.x, t, n 0 (by omega), n 1 (by omega), n 2 (by omega), n 3 (by omega), n 4 (by omega), low]
    generalize (_ && _) = x; generalize (_ ^^ node b d sel Wk l _ (dg b d l 4 p)) = y; cases x <;> cases y <;> rfl
  · have w : ∀ j < 193, 166 ≤ j → j < 180 ∨ 188 ≤ j → vwd (j - 122) < 64 := by decide +kernel
    have x : ∀ l : List Bool, (∀ a ∈ l, a = false) → xr l = false := fun l e' => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [xr, List.foldr_cons, ← xr, ih fun c m => e' c (by simp [m]), e' a (by simp)]; rfl
    rw [io, V.b (by omega), bit, x _ fun a m => by
      obtain ⟨k, p, rfl⟩ := List.mem_map.1 m
      rw [decide_eq_false (by have := h.1.1 k (List.mem_range.1 p); omega)]; rfl,
      show (64 * (j - 122) + i) / 64 = j - 122 by omega, show (64 * (j - 122) + i) % 64 = i by omega, zOf, if_neg (by omega),
      decide_eq_true ⟨by omega, by omega, a4.elim (fun k => .inr (w j a2 a1 (.inl k))) fun k => k.elim (fun k => .inr (w j a2 a1 (.inr k))) fun k => .inl k.2⟩]; simp
  · have x : ∀ l : List Nat, (∀ k ∈ l, k < 32) → e ((l.map fun k => if wd b (d.o + 2768 + k) = 64 * t + i then tv 3 (3520 + k) else 0).foldr (· ^^^ ·) 0) =
        xr (l.map fun k => wd b (d.o + 2768 + k) = 64 * t + i && low b d sel Wk 4 (3520 + k)) := fun l e' => by
      induction l with
      | nil => exact V.z
      | cons a l ih =>
        rw [List.map_cons, List.foldr_cons, V.x, ih fun c m => e' c (by simp [m]), apply_ite (e), V.z,
          V.t (by omega) (by have := e' a (by simp); omega)]
        exact congrArg (· ^^ _) (by split <;> simp [*])
    rw [om, V.x, x _ (by simp), V.t (by omega) (by unfold OP PP; split <;> omega), out, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
    simp only [List.getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some]
end LayoutChecks
#print axioms LayoutChecks.gate_sound
