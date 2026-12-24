import TowerZeroKnowledge.TableShifts
/-! For any table and coins that pass the tests, the free part of the view is uniform. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Cell : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2]
local notation "ι" => algebraMap F K
theorem cmb_add {F : Type} [Field F] (B : ℕ → F[X]) (n) (a b : ℕ → F) : cmb B n (a + b) = cmb B n a + cmb B n b := by simp [cmb, add_mul, sum_add_distrib]
theorem cmb_tr (B : ℕ → F[X]) {t n} (l : t ≤ n) (a : ℕ → F) : cmb B n (trunc t a) = cmb B t a :=
  (sum_subset (range_mono l) fun i _ m => by simp [trunc, mt mem_range.mpr m]).symm.trans (sum_congr rfl fun i m => by rw [trunc, if_pos (mem_range.mp m)])
theorem interp {B : ℕ → F[X]} (b : Mon B) {t} {x : Fin t → F} (i : Function.Injective x) (d : Fin t → F) : ∃ a, ∀ j, (cmb B t a).eval (x j) = d j := by
  obtain ⟨a, e⟩ := cmb_ex b t _ (by simpa using Lagrange.degree_interpolate_lt (s := univ) d i.injOn)
  exact ⟨a, fun j => e ▸ Lagrange.eval_interpolate_at_node d i.injOn (mem_univ j)⟩
def ex0 {A : Type} [Zero A] {n} (d : Fin n → A) (i : ℕ) : A := if h : i < n then d ⟨i, h⟩ else 0
namespace NL
variable (N : NL F K Cell) (w t : ℕ) (mk : ℕ → ℕ → Prop) (Ω : Type)
abbrev Om := (Fin w × Fin N.kd → F) × Ω
abbrev Yt := {c : Fin N.kd // c.1 ≠ N.pc 0} → K
abbrev Ct := Fin t → {i : Fin w // ∀ j < 8, N.rm j ≠ i.1} → F
/-- s, padded words, e2, e3, e1, y but one place, opened symbols but cell m -/
abbrev Th := ((((((Unit × (Fin 16 → K)) × (Fin (N.n1 + N.n2) → K)) × K) × K) × K) × N.Yt) × N.Ct w t
variable {w t Ω}
/-- the committed rows: W plus fresh uniform symbols on the mask places -/
noncomputable def tab (W : ℕ → ℕ → F) (ω : N.Om w Ω) (i c : ℕ) : F := W i c + if h : i < w ∧ c < N.kd ∧ mk i c then ω.1 (⟨i, h.1⟩, ⟨c, h.2.1⟩) else 0
noncomputable def uF (B : ℕ → F[X]) (m : Md K) (x : K) (pt : Fin t → F) (M : (ℕ → ℕ → F) → (ℕ → K) → Fin (N.n1 + N.n2) → K) (f : ℕ → ℕ → F) : N.Th w t :=
  ((((((((), fun c => N.sF (N.bits w f) m.r m.a c), M (N.sym w f) (N.pdF w f)), N.e2 w f m), N.e3 w f m), N.e1 w f m), fun c => N.yF w m x f c.1), fun j i => (cmb B N.kd (f i.1)).eval (pt j))
variable {N mk} [Fintype Ω] [AddGroup Ω] {W : ℕ → ℕ → F}
theorem tab_add {δ} (s : N.Sup w mk δ) (ω : N.Om w Ω) : N.tab mk W (ω + (fun p => δ p.1 p.2, 0)) = N.tab mk W ω + δ := funext₂ fun i c => by
  simp only [tab, Pi.add_apply]; split_ifs with h
  · simp [add_assoc]
  · rw [show δ i c = 0 by by_contra n; exact h (s i c n)]; simp
variable (N w mk Ω W) in
def UT {V : Type} [Fintype V] (ψ : (ℕ → ℕ → F) → V) : Prop := Unif fun ω : N.Om w Ω => ψ (N.tab mk W ω)
theorem utab {U V : Type} [Fintype U] [Fintype V] [AddGroup U] {ψ : (ℕ → ℕ → F) → V} (h : N.UT w mk Ω W ψ) (φ : (ℕ → ℕ → F) → U)
    (s : ∀ d, ∃ δ, N.Sup w mk δ ∧ ∀ f, ψ (f + δ) = ψ f ∧ φ (f + δ) = φ f + d) : N.UT w mk Ω W fun f => (ψ f, φ f) :=
  Unif.add h _ fun d => let ⟨_, a, b⟩ := s d; ⟨_, fun ω => by rw [tab_add a]; exact b _⟩
theorem bits_eq {f g : ℕ → ℕ → F} (e : N.sym w f = N.sym w g) : N.bits w f = N.bits w g := by unfold bits; rw [e]
variable {J1 J2} (z : N.HZ w t mk J1 J2)
include z
theorem shift2 (D : ℕ → ℕ → F) (kp km : ℕ → K) (sD : N.Sup w mk D) (sp : ∀ c, kp c ≠ 0 → c = N.off) (sm : ∀ c, km c ≠ 0 → c < N.kd) (lo : ∀ i c, D i c ≠ 0 → c < N.off)
    (hp : ∀ i, N.cell w N.rp (D · (N.pc i)) = 0) (m x) : ∃ δ, N.Sup w mk δ ∧ (∀ i, (∀ j < 8, N.rm j ≠ i) → kp = 0 → δ i = D i) ∧ ∀ f, N.sym w (f + δ) = N.sym w f ∧ N.pdF w (f + δ) = N.pdF w f ∧
      N.e2 w (f + δ) m = N.e2 w f m + N.e2 w D m ∧ N.e3 w (f + δ) m = N.e3 w f m + (N.e3 w D m + dot N.kd (N.Aw m) km) ∧
      N.e1 w (f + δ) m = N.e1 w f m + (N.e1 w D m + dot N.kd (N.Lw m) km + dot N.kd (N.Aw m) kp) ∧ ∀ c, N.yF w m x (f + δ) c = N.yF w m x f c + (N.yF w m x D c + x * kp c + x ^ 2 * km c) := by
  obtain ⟨δ, a, b, e⟩ := shift z D kp km sD (fun c n => sp c n ▸ ⟨z.off.2, fun j l => (z.pm j l).2.2.1⟩) sm lo
  refine ⟨δ, a, b, fun f => ⟨(e f).1, funext fun i => ?_, ?_, ?_, ?_, fun c => ?_⟩⟩
  · simp only [pdF, trunc, (e f).2, hp, show kp (N.pc i) = 0 by by_contra n; exact (z.pc i).2 (sp _ n), add_zero]
  all_goals simp only [e1, e2, e3, yF, (e f).2, dot_add]; try ring
variable [Fintype Cell] {ε : ℝ} (h : N.OK ε)
include h
theorem uni {B : ℕ → F[X]} (hB : Mon B) {m : Md K} {x : K} {pt : Fin t → F} (pi : Function.Injective pt) {M} (hM : ∀ Y p p', M Y p = M Y p' → ∀ i < N.n1 + N.n2, p i = p' i)
    (lr : m.r.length = N.NI) (g1 : N.G1 J1 m.r m.a) (g2 : N.G2 w J2 m) (x0 : x ≠ 0) : Unif fun ω : N.Om w Ω => N.uF (w := w) B m x pt M (N.tab mk W ω) := by
  have o1 := z.off.1; have o2 := z.off.2; have tp := (z.pc 0).1
  have s0 : N.Sup w mk 0 := fun _ _ n => (n rfl).elim
  have n0 : (∀ r c, N.cell w r ((0 : ℕ → ℕ → F) · c) = 0) ∧ ∀ c, N.g0 w m ((0 : ℕ → ℕ → F) · c) = 0 := ⟨fun _ _ => cell_nil fun _ _ => rfl, fun _ => g0_nil fun _ _ _ _ _ => rfl⟩
  have E0 : N.e1 w 0 m = 0 ∧ N.e2 w 0 m = 0 ∧ N.e3 w 0 m = 0 ∧ ∀ c, N.yF w m x 0 c = 0 := by simp only [e1, e2, e3, yF, n0]; simp [dot]
  have on : ∀ {a c} {k : K}, pt1 a k c ≠ 0 → c = a := fun n => by by_contra y; exact n (if_neg y)
  have d0 : ∀ A : ℕ → K, dot N.kd A 0 = 0 := fun A => by simp [dot]
  have sh := fun kp km a b => shift2 z 0 kp km s0 a b (fun _ _ n => (n rfl).elim) (fun _ => n0.1 _ _) m x
  simp only [E0, zero_add, add_zero] at sh
  have u1 := utab (W := W) (Ω := Ω) (ψ := fun _ => ()) Unif.unit (fun f (c : Fin 16) => N.sF (N.bits w f) m.r m.a c) fun d =>
    let ⟨δ, a, b⟩ := ring z h lr g1 (ex0 d); ⟨δ, a, fun f => ⟨rfl, funext fun c => by simp [b f c c.2, ex0]⟩⟩
  choose δ sδ _ eδ using fun d : Fin (N.n1 + N.n2) → K => shift z 0 (fun c => ∑ i, pt1 (N.pc i.1) (d i) c) 0 s0 (fun c n => by
    obtain ⟨i, -, y⟩ := exists_ne_zero_of_sum_ne_zero n; rw [on y]; exact ⟨(z.pad i i.2).1, (z.pad i i.2).2.1⟩) (fun _ n => (n rfl).elim) fun _ _ n => (n rfl).elim
  have u2 := Unif.step u1 (fun ω => M (N.sym w (N.tab mk W ω)) (N.pdF w (N.tab mk W ω))) (fun d => (fun p => δ d p.1 p.2, 0)) (fun ω d => by simp only [tab_add (sδ d), bits_eq (eδ d _).1])
    fun ω d d' e => funext fun i => by
      simp only [tab_add (sδ _), (eδ _ _).1] at e
      have k : ∀ d : Fin (N.n1 + N.n2) → K, ∑ j, pt1 (N.pc j.1) (d j) (N.pc i) = d i := fun d =>
        (sum_eq_single i (fun j _ n => if_neg fun y => n (Fin.ext ((z.pad i i.2).2.2 j j.2 y.symm))) (by simp)).trans (if_pos rfl)
      simpa only [pdF, trunc, if_pos (z.pad i i.2).1, (eδ _ _).2, k, add_right_inj] using hM _ _ _ e i i.2
  have u3 := utab (ψ := fun f => (((), fun c : Fin 16 => N.sF (N.bits w f) m.r m.a c), M (N.sym w f) (N.pdF w f))) u2 (N.e2 w · m) fun d => by
    obtain ⟨e, a, b⟩ := g2.2.2 (d / N.Lw m (N.pc 0))
    have q : ∀ i c, (if c = N.pc 0 then e i else 0) ≠ 0 → c = N.pc 0 ∧ i ∈ J2 := fun i c n => by split_ifs at n with y; exacts [⟨y, a i n⟩, (n rfl).elim]
    obtain ⟨δ, s, -, k⟩ := shift2 z (fun i c => if c = N.pc 0 then e i else 0) 0 0 (fun i c n => (q i c n).1 ▸ ⟨(z.j2 i (q i c n).2).1, by omega, (z.j2 i (q i c n).2).2.1⟩)
      (fun _ n => (n rfl).elim) (fun _ n => (n rfl).elim) (fun i c n => (q i c n).1 ▸ o1) (fun i => cell_nil fun j l => by by_contra n; exact (z.j2 _ (q _ _ n).2).2.2 j l rfl) m x
    refine ⟨δ, s, fun f => ⟨by simp only [k f, bits_eq (k f).1], (k f).2.2.1.trans (congrArg _ ?_)⟩⟩
    rw [e2, show (fun c => N.g0 w m fun i => if c = N.pc 0 then e i else 0) = pt1 (N.pc 0) (N.g0 w m e) from funext fun c => by unfold pt1; split_ifs; exacts [rfl, n0.2 0], dot_one (by omega), b, mul_div_cancel₀ _ g2.1]
  have u4 := utab u3 (N.e3 w · m) fun d => by
    obtain ⟨δ, s, -, k⟩ := sh 0 (pt1 N.off (d / N.Aw m N.off)) (fun _ n => (n rfl).elim) fun c n => on n ▸ o2
    exact ⟨δ, s, fun f => ⟨by simp only [k f, bits_eq (k f).1], by rw [(k f).2.2.2.1, dot_one o2, mul_div_cancel₀ _ g2.2.1]⟩⟩
  have u5 := utab u4 (N.e1 w · m) fun d => by
    obtain ⟨δ, s, -, k⟩ := sh 0 (pt1 (N.pc 0) (d / N.Lw m (N.pc 0))) (fun _ n => (n rfl).elim) fun c n => on n ▸ o1.trans o2
    exact ⟨δ, s, fun f => ⟨by simp only [k f, bits_eq (k f).1, dot_one (o1.trans o2), Aw_nil m o1, zero_mul, add_zero], by rw [(k f).2.2.2.2.1, dot_one (o1.trans o2), mul_div_cancel₀ _ g2.1, d0, add_zero]⟩⟩
  have u6 := utab u5 (fun f (c : {c : Fin N.kd // c.1 ≠ N.pc 0}) => N.yF w m x f c.1) fun d => by
    let e : ℕ → K := fun c => if y : c < N.kd ∧ c ≠ N.pc 0 then d ⟨⟨c, y.1⟩, y.2⟩ / x ^ 2 else 0
    let a := dot N.kd (N.Aw m) e / N.Aw m N.off
    let b := (dot N.kd (N.Lw m) e + N.Lw m N.off * a + N.Aw m N.off * (x * a)) / N.Lw m (N.pc 0)
    obtain ⟨δ, s, -, k⟩ := sh (pt1 N.off (x * a)) (fun c => e c + pt1 N.off a c + pt1 (N.pc 0) b c) (fun _ n => on n) fun c n => by
      by_contra y; exact n (by simp [e, pt1, y, show c ≠ N.off by omega, show c ≠ N.pc 0 by omega])
    refine ⟨δ, s, fun f => ⟨?_, funext fun c => ?_⟩⟩
    · simp only [k f, bits_eq (k f).1, dot_add, dot_one (o1.trans o2), dot_one o2, Aw_nil m o1, a, b, mul_div_cancel₀ _ g2.1, mul_div_cancel₀ _ g2.2.1, zero_mul, add_zero, CharTwo.add_self_eq_zero, Prod.mk.injEq, true_and, add_eq_left]
      rw [← add_assoc _ _ (N.Aw m N.off * _), CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]
    · simp only [k f, Pi.add_apply, add_right_inj, e, pt1, if_neg c.2, dif_pos (And.intro c.1.2 c.2), mul_add, mul_div_cancel₀ _ (pow_ne_zero 2 x0)]
      split_ifs; exacts [by linear_combination x ^ 2 * a * two0 (K := K), by simp]
  refine utab u6 (fun f (j : Fin t) (i : {i : Fin w // ∀ j < 8, N.rm j ≠ i.1}) => (cmb B N.kd (f i.1)).eval (pt j)) fun d => ?_
  choose a ea using fun i => interp hB pi (d · i)
  let D : ℕ → ℕ → F := fun i => if y : i < w ∧ ∀ j < 8, N.rm j ≠ i then trunc t (a ⟨⟨i, y.1⟩, y.2⟩) else 0
  have q : ∀ i c, D i c ≠ 0 → i < w ∧ c < t := fun i c n => by
    simp only [D] at n; split_ifs at n with y; exacts [⟨y.1, by by_contra l; exact n (if_neg l)⟩, (n rfl).elim]
  have q0 : ∀ c, t ≤ c → (D · c) = ((0 : ℕ → ℕ → F) · c) := fun c l => funext fun i => by by_contra n; have := (q i c n).2; omega
  have dz : ∀ g : ℕ → K, (∀ c, t ≤ c → g c = 0) → dot N.kd (N.Lw m) g = 0 ∧ dot N.kd (N.Aw m) g = 0 := fun g y =>
    ⟨dot_nil fun c => (lt_or_ge c t).imp (fun l => Lw_nil m fun i => by have := (z.pc i).1; omega) (y c), dot_nil fun c => (lt_or_ge c t).imp (fun l => Aw_nil m (by omega)) (y c)⟩
  have y0 : ∀ c, t ≤ c → N.yF w m x D c / x ^ 2 = 0 := fun c l => by rw [yF, q0 c l, ← yF, E0.2.2.2, zero_div]
  obtain ⟨δ, s, r, k⟩ := shift2 z D 0 (fun c => N.yF w m x D c / x ^ 2) (fun i c n => ⟨(q i c n).1, by have := q i c n; omega, z.zone i (q i c n).1 c (q i c n).2⟩) (fun _ n => (n rfl).elim)
    (fun c n => by by_contra l; exact n (y0 c (by omega))) (fun i c n => by have := q i c n; omega) (fun i => by rw [q0 _ (z.pc i).1, n0.1]) m x
  refine ⟨δ, s, fun f => ⟨?_, funext₂ fun j i => ?_⟩⟩
  · have c0 := fun r => dz (fun c => N.cell w r (D · c)) fun c l => by rw [q0 c l, n0.1]
    have : N.e1 w D m = 0 ∧ N.e2 w D m = 0 ∧ N.e3 w D m = 0 := by simp only [e1, e2, e3, c0, dz (fun c => N.g0 w m (D · c)) fun c l => by rw [q0 c l, n0.2], add_zero, and_self]
    simp only [k f, bits_eq (k f).1, this, dz _ y0, d0, add_zero, Pi.zero_apply, mul_zero, mul_div_cancel₀ _ (pow_ne_zero 2 x0), CharTwo.add_self_eq_zero]
  · rw [Pi.add_apply, cmb_add, eval_add, r _ i.2 rfl, Pi.add_apply, Pi.add_apply, ← ea i j]
    simp only [D, dif_pos (And.intro i.1.2 i.2), cmb_tr B (show t ≤ N.kd by omega)]
end NL
end TowerProofs
