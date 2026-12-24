import Vrf.Lattice.Proof.Rate.Inside
import Vrf.Lattice.Proof.Walk.Survive
import Vrf.Lattice.Proof.Correct.Main
import Vrf.Math.Cantelli
/-! # The rate from its parts -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Vrf.Core Vrf.Streams Vrf.Lattice.Streams Vrf.Math Vrf.Math.Cantelli Finset
open scoped ENNReal
variable {P : Params}

theorem Shape.fits (h : Shape P) : Walk.Fits P := Walk.fits h.sized h.μ
/-- A sum over all symbols of numbers that depend on the kind alone. -/
theorem sum_le {F : Sym P → ℝ} {c z x x' : ℝ} {g : Fin (P.L1.ℓ + 1) → ℝ} {g' : Fin (P.L2.ℓ + 1) → ℝ} (hc : ∀ j, F (.inl j) ≤ c)
    (hz : ∀ j, F (.inr (.inl j)) ≤ z) (h : ∀ j, F (.inr (.inr (.inl j))) ≤ g j.1) (h' : ∀ j, F (.inr (.inr (.inr j))) ≤ g' j.1)
    (s : ∑ d, g d ≤ x) (s' : ∑ d, g' d ≤ x') : ∑ j, F j ≤ P.T * c + 256 * (P.n0 * z + P.n1 * x + P.n2 * x') := by
  have k {M : Masked} {n : ℕ} {g : Fin (M.ℓ + 1) → ℝ} {x : ℝ} (s : ∑ d, g d ≤ x) : ∑ j : Calls M n, g j.1 ≤ 256 * (n * x) := by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast
    rw [mul_comm (n : ℝ) 256, mul_assoc]; gcongr
  simp only [Fintype.sum_sum_type]
  have a := sum_le_sum (s := univ) fun j _ => hc j
  have b := sum_le_sum (s := univ) fun j _ => hz j
  have d := (sum_le_sum fun j _ => h j).trans (k s)
  have d' := (sum_le_sum fun j _ => h' j).trans (k s')
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at a b
  push_cast at b
  linarith
/-- The rate is the chance to survive, to meet the bounds, and then to pass the rest. -/
theorem le_rate (h : Shape P) (K : Head P) (K7 : Binding P) (b : Lattice.Vec P.n6) (claim : Bytes) (G : State P → Prop)
    (hG : ∀ y, G y → Guard y K K7 b claim ∧ y.Hints K ∧ y.cost K ≤ 8 * P.body - 16) :
    Walk.survival P * (cMeets P * zMeets P * mass (inside P) {y | G y}) ≤ rate K K7 b claim := by
  have s := Walk.survival_eq h.fits
  rw [rate, mass, mass, ← cShare_eq, ← zShare_eq, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ← mean_ind, mean_survivor, s,
    ← ENNReal.toReal_ofReal (Walk.lives_pos h.fits).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (event_ne_top _ _) ?_
  rw [← mean_ind, mean_map, Walk.ends_split h.fits, mean_bind', Walk.mean_chanceOf, Walk.chanceOf_true (Walk.lives_le h.fits)]
  refine le_add_right (mul_le_mul_right ?_ _)
  simp only [mean_bind', mean_pure', if_true]
  refine mean_mono _ fun y _ => ?_
  rw [← ind_and]
  refine ind_mono fun ⟨e, g⟩ => ?_
  obtain ⟨g, i, c⟩ := hG y g
  simpa [judge, e, g, Verdict.body] using (Correct.Main.bodyFits P K y h.sized e).1 i c
theorem seen_congr {K K' : Head P} (h : K.K1 = K'.K1) (h' : K.K2 = K'.K2) (y : State P) : seen K y = seen K' y := funext fun j => by
  rcases j with j | j | j | j <;> simp only [seen, State.first, h, h']
theorem pos_of_mul_pos_of_nonneg_left {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  by_contra c; nlinarith [mul_nonneg ha (neg_nonneg.2 (not_lt.1 c))]
theorem mass_cover {α : Type} (p : PMF α) {A B C : α → Prop} (h : ∀ y, A y → B y ∨ C y) :
    mass p {y | A y} ≤ mass p {y | B y} + mass p {y | C y} :=
  toReal_le_add (event_ne_top _ _) (event_ne_top _ _) <| by
    simp only [← mean_ind]; exact (mean_ind_mono p fun y _ => h y).trans (mean_ind_or_le ..)

variable (P) in
def symbols : ℕ := P.T + 256 * (P.n0 + (P.L1.ℓ + 1) * P.n1 + (P.L2.ℓ + 1) * P.n2)
variable (P) in
/-- The arithmetic of Theorem 3: the survival s, the bounds b, the mean m and variance V of the charges, lost hints f, and too
many odd coefficients t. The errors of Lemma 8 total less than 2^-20 but for a share 2^-300. -/
structure Sums (e H a : ℕ) (s b m V f t r : ℝ) : Prop where
  gap : 1 ≤ (8 * P.body - 16 : ℝ) - m + a
  errors : (2048 * (symbols P + a + 1) ^ 2 * 4 + checks P * 2) * 2 ^ (20 + 300) ≤ 2 ^ e
  guard : H * per P + base P ≤ 1
  signs : 0 ≤ s ∧ 0 ≤ b ∧ 0 < r
  rate : r ≤ s * (b * ((1 - (V + a ^ 2) / ((8 * P.body - 16 : ℝ) - m + a) ^ 2 - f - t) * (1 - (H * per P + base P : ℚ)) - 1 / 2 ^ 20))

theorem errors_le {N C e k k' : ℕ} (h : (N * 4 + C * 2) * 2 ^ (k + k') ≤ 2 ^ e) :
    (N : ℝ≥0∞) * (4 * 2⁻¹ ^ e) + C * (2 * 2⁻¹ ^ e) ≤ 2⁻¹ ^ k * 2⁻¹ ^ k' := by
  have u (k : ℕ) : (2 : ℝ≥0∞) ^ k * 2⁻¹ ^ k = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  have e1 : ((N : ℝ≥0∞) * 4 + C * 2) * 2 ^ (k + k') ≤ 2 ^ e := by exact_mod_cast h
  calc _ = ((N : ℝ≥0∞) * 4 + C * 2) * 2 ^ (k + k') * 2⁻¹ ^ (k + k') * 2⁻¹ ^ e := by rw [mul_assoc _ (2 ^ (k + k')), u]; ring
    _ ≤ 2 ^ e * 2⁻¹ ^ (k + k') * 2⁻¹ ^ e := by gcongr
    _ = _ := by rw [mul_right_comm, u, one_mul, pow_add]
theorem toReal_half (k : ℕ) : ((2 : ℝ≥0∞)⁻¹ ^ k).toReal = 2⁻¹ ^ k := by simp
theorem same_K1 (A : Shared P) (S : Secrets P) : (Head.make ⟨A.A1, A.A2, 0, 0, 0, 0⟩ S).K1 = (Head.make A S).K1 := by simp only [Head.make]
theorem same_K2 (A : Shared P) (S : Secrets P) : (Head.make ⟨A.A1, A.A2, 0, 0, 0, 0⟩ S).K2 = (Head.make A S).K2 := by simp only [Head.make]
theorem succeeds_of (charges : Charges) (pairs : Pairs) (guards : Guards) [NeZero P.q] {e H a : ℕ}
    {s bc bz mc vc mz vz t m v f m' v' f' r : ℝ} (h : Shape P) (sm : Smooth P e) (hs : s ≤ Walk.survival P)
    (pl : Plain P bc bz mc vc mz vz H t) (c1 : Cuts P P.L1 m v f) (c2 : Cuts P P.L2 m' v' f') (bc0 : 0 ≤ bc) (bz0 : 0 ≤ bz)
    (n : Sums P e H a s (bc * bz) (P.T * mc + 256 * (P.n0 * mz + P.n1 * m + P.n2 * m')) (P.T * vc + 256 * (P.n0 * vz + P.n1 * v + P.n2 * v'))
      (256 * (P.n1 * f + P.n2 * f')) t r) : Succeeds P r := fun S => by
  obtain ⟨range, ch⟩ := charges P h
  have B (j) : Bdd (price P j) := ⟨16, fun x => abs_le.2 ⟨by linarith [range j x], (range j x).2⟩⟩
  have sq (j) (x : ℝ) : Bdd fun y => (price P j y - x) ^ 2 := by simpa only [sq] using ((B j).sub (.const x)).mul ((B j).sub (.const x))
  have : Nontrivial (Sym P) := ⟨⟨.inl ⟨0, by linarith [h.two]⟩, .inl ⟨1, h.two⟩, by simp⟩⟩
  obtain ⟨xc, hc⟩ := pl.vc
  obtain ⟨xz, hz⟩ := pl.vz
  obtain ⟨E, E0, hE, hl⟩ := overflow (κ := drawnLaw P) (p := inside P) (s := fun u y => seen (.make u.1 S) y) (q := ideal P)
    (pairs P e h sm S) (price P) range (Missed P) (L := 8 * P.body - 16) (a := a) (f := 256 * (P.n1 * f + P.n2 * f'))
    (sum_le (fun j => (ex_map _ _ (B (.inl j))).trans_le pl.mc) (fun j => (ex_map _ _ (B (.inr (.inl j)))).trans_le pl.mz)
      (fun _ => le_rfl) (fun _ => le_rfl) c1.m c2.m)
    (sum_le (fun j => (var_le _ (B _) xc).trans ((ex_map _ _ (sq (.inl j) _)).trans_le hc))
      (fun j => (var_le _ (B _) xz).trans ((ex_map _ _ (sq (.inr (.inl j)) _)).trans_le hz))
      (fun j => (var_le _ (B _) 0).trans_eq (by simp only [sub_zero]; rfl)) (fun j => (var_le _ (B _) 0).trans_eq (by simp only [sub_zero]; rfl))
      c1.v c2.v)
    ((sum_le (c := 0) (z := 0) (fun j => by simp [Missed, mass]) (fun j => by simp [Missed, mass]) (fun _ => le_rfl) (fun _ => le_rfl)
      c1.f c2.f).trans_eq (by ring)) n.gap
  let bad (K : Head P) (y : State P) := (8 * P.body - 16 : ℝ) < ∑ j, price P j (seen K y j) ∨ ∃ j, Missed P j (seen K y j)
  obtain ⟨E', hE', hg⟩ := guards P e H h sm S (fun A A' y => ¬ bad (.make ⟨A, A', 0, 0, 0, 0⟩ S) y ∧ oddCount y.1 ≤ H) fun _ _ _ g => g.2
  have same (A : Shared P) : bad (.make ⟨A.A1, A.A2, 0, 0, 0, 0⟩ S) = bad (.make A S) := by
    have e (y : State P) : seen (.make ⟨A.A1, A.A2, 0, 0, 0, 0⟩ S) y = seen (.make A S) y := seen_congr (same_K1 A S) (same_K2 A S) y
    funext y; simp only [bad, e]
  simp only [same] at hg
  have small (u : Drawn P) (claim) (ok : ClaimOk P claim) (lt : .ofReal (E u) + E' u < 2⁻¹ ^ 20) :
      r ≤ rate (.make u.1 S) (.make u.2.1 S) u.2.2 claim := by
    have top : E' u ≠ ⊤ := ne_top_of_lt (le_add_self.trans_lt lt)
    have lt' : E u + (E' u).toReal ≤ 1 / 2 ^ 20 := by
      have := ENNReal.toReal_mono (by simp) lt.le
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top top, ENNReal.toReal_ofReal (E0 u), toReal_half] at this
      rwa [one_div, ← inv_pow]
    have x0 : (0 : ℝ) ≤ (H * per P + base P : ℚ) := by unfold per base; positivity
    have x1 : ((H * per P + base P : ℚ) : ℝ) ≤ 1 := by exact_mod_cast n.guard
    have g1 := toReal_le_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top _ _)) top (hg u claim ok)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal x0] at g1
    let good (y : State P) := ¬ bad (.make u.1 S) y ∧ oddCount y.1 ≤ H
    let pass (y : State P) := Guard y (.make u.1 S) (.make u.2.1 S) u.2.2 claim
    have g2 := mass_cover (inside P) (A := good) (B := fun y => good y ∧ pass y) (C := fun y => good y ∧ ¬ pass y) fun y g => by tauto
    have g3 := mass_cover (inside P) (A := fun _ => True) (B := good) (C := fun y => ¬ good y) fun y _ => Classical.em _
    have g4 := mass_cover (inside P) (A := fun y => ¬ good y) (B := bad (.make u.1 S)) (C := fun y => H < oddCount y.1) fun y g => by
      rw [← not_le]; tauto
    have g5 : mass (inside P) {y | H < oddCount y.1} ≤ t := by
      refine le_of_eq_of_le ?_ pl.tail
      simp only [mass, ← mean_ind, inside, mean_parts, mean_const]
    have g6 : mass (inside P) {_y | True} = 1 := by rw [mass_eq]; simp [I_pos]
    have g7 := hl u
    have g8 := le_rate h _ _ _ claim (fun y => good y ∧ pass y) fun y ⟨⟨g, _⟩, p⟩ =>
      ⟨p, (ch _ y).2 fun j e => g (.inr ⟨j, e⟩), (ch _ y).1.trans (not_lt.1 fun e => g (.inl e))⟩
    change mass (inside P) {y | good y ∧ ¬ pass y} ≤ _ * mass (inside P) {y | good y} + _ at g1
    change mass (inside P) {y | bad (.make u.1 S) y} ≤ _ at g7
    obtain ⟨s0, b0, r0⟩ := n.signs
    have g9 := n.rate
    refine g9.trans (le_trans ?_ g8)
    generalize (P.T * vc + 256 * (P.n0 * vz + P.n1 * v + P.n2 * v') + a ^ 2 : ℝ) / _ = k at *
    generalize ((H * per P + base P : ℚ) : ℝ) = x at *
    have z0 : 0 ≤ zMeets P := by linarith [h.half]
    have w : (1 - k - 256 * (P.n1 * f + P.n2 * f') - t) * (1 - x) - 1 / 2 ^ 20 ≤ mass (inside P) {y | good y ∧ pass y} := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 - k - 256 * (P.n1 * f + P.n2 * f') - t - E u ≤ mass (inside P) {y | good y} by linarith)
        (sub_nonneg.2 x1), mul_nonneg (E0 u) x0]
    have w0 := (pos_of_mul_pos_of_nonneg_left (pos_of_mul_pos_of_nonneg_left (r0.trans_le g9) s0) b0).le
    exact mul_le_mul hs (mul_le_mul (mul_le_mul pl.c pl.z bz0 (bc0.trans pl.c)) w w0 (mul_nonneg (bc0.trans pl.c) z0))
      (mul_nonneg b0 w0) (s0.trans hs)
  have card : Fintype.card (Sym P) = symbols P := by simp [symbols]; ring
  have mk := (markov (drawnLaw P) (fun u => .ofReal (E u) + E' u) (2⁻¹ ^ 20)).trans ((mean_add ..).trans_le (add_le_add hE hE'))
  have fin := (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 (mk.trans (by rw [card]; exact errors_le n.errors))
  have := ENNReal.toReal_mono (by simp) ((mean_ind_mono (drawnLaw P) (E := fun u => ∃ claim, ClaimOk P claim ∧
    rate (.make u.1 S) (.make u.2.1 S) u.2.2 claim < r) fun u _ ⟨claim, ok, lt⟩ => not_lt.1 fun e => lt.not_ge (small u claim ok e)).trans fin)
  rw [mean_ind] at this
  exact this.trans_eq (toReal_half 300)
end Vrf.Lattice.Rate
