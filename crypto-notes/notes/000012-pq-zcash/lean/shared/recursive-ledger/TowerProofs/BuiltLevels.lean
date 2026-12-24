import TowerProofs.FormatClaims
import TowerProofs.ReferenceTerms
import TowerProofs.ClosedStatement
/-! HL for the built levels. -/
open Finset
namespace TowerProofs.ReferenceVerifier
open IndexMaps WeightExact Fmt
attribute [local irreducible] instFintypeQ
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) (f : Fmt)
def msT (l k : ℕ) : Array Q := ((R 16).map fun k => mat fun i => if l = 0 then (if i / 8 % 8 = k % 8 then f.TF (k / 8 * 16 + i / 64 * 8 + i % 8) else 0) else
  if i / 32 = k % 4 then f.TF (k / 4 * 8 + i % 8) * Q.of (2 ^ (i / 8 % 4)) else 0).getD k #[]
/-- the symbols of a column of words w -/
def decQ (l R : ℕ) (w : ℕ → Q) (k : ℕ) : Q := let a := fun k j => Q.apl ((msT f l k).getD · 0) (w j) 128
  if l = 0 then a (k % 8) (k / 8 * 2) + a (8 + k % 8) (k / 8 * 2 + 1) else if R = 4 then ∑ t ∈ range 4, a (4 * t + k % 4) (4 * t + k / 4) else w k
theorem decQ_fix (h : f.CB = cbQ) (r w k) : decQ f 0 r w k ^ 2 ^ 32 = decQ f 0 r w k := by
  have : ∀ k < 16, ∀ i, (msT f 0 k).getD i 0 ^ 2 ^ 32 = (msT f 0 k).getD i 0 := fun k l i => by
    have t : ∀ c, f.TF c ^ 2 ^ 32 = f.TF c := fun c => by rw [TF, h]; exact tfQ_fix c
    have z : (0 : Q) ^ 2 ^ 32 = 0 := zero_pow (by positivity)
    generalize 2 ^ 32 = N at t z
    by_cases c : i < 128
    · simp only [msT, R, mat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range l, Option.map_some, Option.getD_some, if_true, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, c]
      split_ifs; exacts [t _, z]
    · simpa [msT, R, mat, l, c] using z
  rw [decQ, if_pos rfl, add_pow_char_pow, apl_fix (this _ (by omega)), apl_fix (this _ (by omega))]
theorem zi_fm (t dp) : ∀ n, ((R n).reverse.flatMap fun g => if t.testBit g then (R (2 ^ g)).map (·, dp - g) else []).zipIdx (t / 2 ^ n * 2 ^ n) =
    (R n).reverse.flatMap fun g => if t.testBit g then (R (2 ^ g)).map fun j => ((j, dp - g), off t g + j) else []
  | 0 => rfl
  | n + 1 => by
    have ih := zi_fm t dp n
    simp only [R, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons, List.zipIdx_append] at ih ⊢
    rw [← ih]
    have e := congrArg (· * 2 ^ n) (Nat.div_add_mod (t / 2 ^ n) 2)
    simp only [Nat.div_div_eq_div_mul, ← pow_succ, add_mul, mul_comm 2, mul_assoc] at e
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ n) with x | x <;> simp only [x, zero_mul, one_mul, add_zero] at e ⊢
    · simp [e]
    · simp only [decide_true, if_true, List.length_map, List.length_range, e]
      exact congrArg (· ++ _) (List.ext_getElem (by simp) fun i _ _ => by simp [off])
theorem fm2 {α β γ} (P : β → γ → Prop) (f : α → List β) (g : α → List γ) : ∀ l : List α, (∀ a ∈ l, List.Forall₂ P (f a) (g a)) → List.Forall₂ P (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a :: l, h => List.rel_append (h a (by simp)) (fm2 P f g l fun b m => h b (by simp [m]))
variable {f}
theorem hL {l g0 nv k a0 d D G} {q : Lv} {H : Type} [Fintype H] {π : (ℕ → Q) → H} {eta} (cb : f.CB = cbQ) (n : g0 + fbO l q + nv = f.LN + 16 ∧ q.t < 2048 ∧ 10 ≤ q.lk + lg q.nco ∧ q.lk + lg q.nco ≤ 32 ∧ (l = 0 → q.fb = 1))
    (p : ∀ (o : LV) w, o.length = q.np * (f.LN + 16 - g0) → (∀ i < o.length, w i = C.D (g o i)) → ∀ p < q.np, eta (π w) p = C.dl ((f.ptT l g0 o p).drop g0)) :
    C.HL f l g0 q (C.c.lv f.X (fbO l q) nv k q.t (q.lk + lg q.nco) q.gq q.gf a0 d D G q.np H π eta fun s => decQ f l (fbO l q) (C.dK s)) := by
  refine ⟨⟨rfl, rfl, rfl, n.1⟩, rfl, ⟨π, rfl, p⟩, ⟨fun w (i : Fin ((q.t + 3) / 4)) => w (q.t + i), rfl, fun o w a b => ?_⟩, fun c a i b => ?_⟩
  · have z := zi_fm q.t (q.lk + lg q.nco) 11
    have ok := off_ok _ n.2.1
    rw [Nat.div_eq_of_lt (show q.t < 2 ^ 11 from n.2.1), zero_mul] at z
    rw [qsT, z]; generalize q.lk + lg q.nco = dp at *
    refine ⟨by simp only [List.length_map, List.length_flatMap, apply_ite List.length, R, List.length_range, List.length_nil, ok.1], ?_⟩
    rw [List.map_flatMap]
    dsimp only [Coin.lv, rs, psQ, R]
    refine fm2 _ _ _ _ fun u m => ?_
    replace m : u < 11 := by simpa [R] using m
    split_ifs with y
    swap; · exact .nil
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun j hj => ?_
    have hj : j < 2 ^ u := by simpa [R] using hj
    have lt : (off q.t u + j) / 4 < (q.t + 3) / 4 := by have := (ok.2.2 u m y).1; omega
    have v : ∀ F : Fin (dp - u) → Bool, (Nat.ofBits F + 2 ^ (dp - u) * j) % 2 ^ dp = Nat.ofBits F + 2 ^ (dp - u) * j := fun F => Nat.mod_eq_of_lt (by
      have := Nat.ofBits_lt_two_pow F; rw [show 2 ^ dp = 2 ^ (dp - u) * 2 ^ u by rw [← pow_add]; congr; omega]; nlinarith)
    simp only [Function.comp, TowerProofs.pos, Fin.val_ofNat, v, dif_pos lt, b _ (show q.t + (off q.t u + j) / 4 < o.length by omega)]
    have b0 : 32 * ((off q.t u + j) % 4) ≤ 96 := by omega
    generalize g o _ = x, 32 * ((off q.t u + j) % 4) = s at b0 ⊢
    refine ⟨?_, fun V e => ?_⟩
    · have : ∀ (y : LV) m (F : ℕ → Bool), y.length = m → (∀ i < m, decide (C.D (g y i) = 1) = F i) → C.pos (j, y) = Nat.ofBits (fun i : Fin m => F i) + 2 ^ m * j := fun y m F a b => by
        subst a; simp only [Cx.pos, b _ (Fin.is_lt _)]
      refine this _ _ (fun i => (C.D x).bit (s + i)) (by simp [R]) fun i l => ?_
      have l2 : s + i < 128 := by omega
      have : Q.apl ((((Array.range 128).map fun j => mat fun i => if i = j then (1 : Q) else 0).getD (s + i) #[]).getD · 0) (C.D x) 128 = toK ((C.D x).bit (s + i)) := by
        rw [KL.apl_eq, sum_eq_single (s + i) (fun t m e => by simp [mat, l2, mem_range.mp m, e]) fun e => absurd (mem_range.mpr l2) e]; simp [mat, l2]
      refine (congrArg (fun y => decide (y = 1)) ((d_R C.tv C.ρ _ (fun k => .view (((Array.range 128).map fun j => mat fun i => if i = j then 1 else 0).getD (s + k) #[]) x) l).trans this)).trans ?_
      cases (C.D x).bit (s + i) <;> simp [toK]
    · rw [← cb, geT, show f.LN + 16 - (g0 + fbO l q) = nv by omega, Cx.dl, List.map_drop]
      exact (d_qw C.tv C.ρ f (nb := dp - u) x (by omega) ⟨by omega, b0⟩ fun i => by
        rw [add_comm, Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _)]; split_ifs with c; exacts [by simp [c], rfl]).symm
  · have w : C.dK (C.enc (C.dl c)) = fun j => C.D (g c j) := funext fun j => (C.dec _ _).trans (d_g _ _ _ _).symm
    have vw : ∀ m a, den C.tv C.ρ (.view m a) = Q.apl (m.getD · 0) (den C.tv C.ρ a) 128 := fun _ _ => rfl
    simp only [Coin.lv, w, decQ, colT, msT, Cx.D] at b ⊢
    split_ifs with y z
    · rw [d_R _ _ _ _ (by simpa [fbO, y, n.2.2.2.2 y] using b), d_add, vw, vw]
    · rw [d_R _ _ _ _ (by simpa [z] using b), d_sum, List.map_map, sR]; simp only [Function.comp, vw]
    · rfl
theorem sl_eq {o : LV} {w : ℕ → Q} (b : ∀ i < o.length, w i = C.D (g o i)) {m a} (h : a + m ≤ o.length) : C.dl (sl o a m) = (R m).map fun i => w (i + a) :=
  List.ext_getElem (by simp [Cx.dl, sl, R]; omega) fun i _ l => by
    have l : i < m := by simpa [R] using l
    simp [Cx.dl, sl, R, b _ (show i + a < o.length by omega), g, show i + a < o.length by omega, add_comm a]
theorem pinU {l g0 np m} (h : l ≠ 0) (e : f.LN + 16 - g0 = m) (o : LV) (w : ℕ → Q) (a : o.length = np * (f.LN + 16 - g0)) (b : ∀ i < o.length, w i = C.D (g o i)) (p) (k : p < np) :
    etaU np m (fun a i => w (i + m * a)) p = C.dl ((f.ptT l g0 o p).drop g0) := by
  simp only [ptT, if_neg h, e] at a ⊢
  rw [List.drop_left' (by simp), sl_eq C b (by nlinarith)]
  exact List.ext_getElem (by simp [etaU, k, R]) fun i _ _ => by simp [etaU, k, R, mul_comm]
theorem pinC (cb : f.CB = cbQ) {np nv} (e : f.LN + 16 = 7 + nv ∧ 10 ≤ nv ∧ np ≤ 32) (o : LV) (w : ℕ → Q) (a : o.length = np * (f.LN + 16 - 0)) (b : ∀ i < o.length, w i = C.D (g o i)) (p) (k : p < np) :
    etaC np (7 + 8) (nv - 10) (om cbQ) (fun a => (fun i => w (i + (7 + nv) * a), fun i => w (7 + 10 + i + (7 + nv) * a))) p = C.dl ((f.ptT 0 0 o p).drop 0) := by
  have s := sl_eq C b (m := 7 + nv) (a := p * (7 + nv)) (by rw [a, e.1]; simp; nlinarith)
  simp only [ptT, if_true, e.1, Nat.sub_zero, List.replicate_zero, List.nil_append, List.drop_zero, Cx.dl, List.map_set] at s ⊢
  obtain ⟨x, rfl⟩ : ∃ x, nv = x + 10 := ⟨nv - 10, by omega⟩
  rw [s, R, show List.range (7 + (x + 10)) = List.range (17 + x) by congr 1; omega, List.range_add]
  simp [etaC, k, List.range_succ, List.ofFn_succ, f_om, cb, mul_comm p, ← om_shift cantorQ (show p < 2 ^ 32 by omega), Cx.D, sq]
  exact List.ext_getElem (by simp) fun i _ _ => by simp
/-- the first of the three built kinds of level, lvU; hLC and hLF give the other two -/
theorem hLU {l g0} {q : Lv} {p : LvC} (cb : f.CB = cbQ) (h : l ≠ 0) (e : p.X = f.X ∧ p.R = fbO l q ∧ p.t = q.t ∧ p.gq = q.gq ∧ p.gf = q.gf ∧ q.np = p.R + 3)
    (n : g0 + p.R + p.nv = f.LN + 16 ∧ q.t < 2048 ∧ 10 ≤ q.lk + lg q.nco ∧ q.lk + lg q.nco ≤ 32) : C.HL f l g0 q (C.c.lvU p (q.lk + lg q.nco) fun s => decQ f l p.R (C.dK s)) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := q; obtain ⟨_, _, nv, _, _, _, _, _, _, _, _, _, _, _, _⟩ := p
  dsimp only [fbO] at e n; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact hL C (q := ⟨_, _, _, _, _, _, _⟩) cb ⟨n.1, n.2.1, n.2.2.1, n.2.2.2, fun z => absurd z h⟩ (pinU C h (by dsimp only; omega))
theorem hLC {q : Lv} {p : LvC} (cb : f.CB = cbQ) (e : p.X = f.X ∧ p.R = 7 ∧ q.fb = 1 ∧ p.t = q.t ∧ p.gq = q.gq ∧ p.gf = q.gf ∧ q.np = 13)
    (n : 7 + p.nv = f.LN + 16 ∧ 10 ≤ p.nv ∧ q.t < 2048 ∧ 10 ≤ q.lk + lg q.nco ∧ q.lk + lg q.nco ≤ 32) : C.HL f 0 0 q (C.c.lvC p (q.lk + lg q.nco) fun s => decQ f 0 7 (C.dK s)) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := q; obtain ⟨_, _, nv, _, _, _, _, _, _, _, _, _, _, _, _⟩ := p
  dsimp only at e n; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact hL C (q := ⟨1, _, _, _, _, _, 13⟩) cb ⟨by show 0 + 7 + (8 + 2 + (nv - 10)) = _; omega, n.2.2.1, n.2.2.2.1, n.2.2.2.2, fun _ => rfl⟩ (pinC C cb ⟨n.1.symm, n.2.1, by norm_num⟩)
theorem hLF {l g0} {q : Lv} {p : UdC} (cb : f.CB = cbQ) (e : p.X = f.X ∧ p.R = fbO l q ∧ p.t = q.t ∧ p.gq = q.gq ∧ p.gf = q.gf ∧ q.np = 0)
    (n : g0 + p.R + p.nv = f.LN + 16 ∧ q.t < 2048 ∧ 10 ≤ q.lk + lg q.nco ∧ q.lk + lg q.nco ≤ 32 ∧ (l = 0 → q.fb = 1)) : C.HL f l g0 q (C.c.lvF p (q.lk + lg q.nco) fun s => decQ f l p.R (C.dK s)) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := q; obtain ⟨_, _, nv, _, _, _, _, _, _, _, _, _, _, _, _⟩ := p
  dsimp only [fbO] at e n; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact hL C (q := ⟨_, _, _, _, _, _, 0⟩) cb n fun _ _ _ _ _ z => absurd z (Nat.not_lt_zero _)
#print axioms hLU
#print axioms hLC
#print axioms hLF
end TowerProofs.ReferenceVerifier
