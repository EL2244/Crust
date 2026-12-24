import Vrf.Lattice.Proof.Rate.Pairs.Digits
import Vrf.Math.Leftover.Main
/-! # Two calls of one layer, by Lemma 8 -/
noncomputable section
namespace Vrf.Lattice.Rate.Pairs
open Classical Common Finset Function Vrf.Leftover
open scoped ENNReal
variable {P : Params}

/-- Two functions of the matrices differ by at most δ on average. -/
def Near (δ : ℝ≥0∞) (x x' : Drawn P → ℝ≥0∞) : Prop :=
  ∃ E : Drawn P → ℝ≥0∞, mean (drawnLaw P) E ≤ δ ∧ ∀ u, x u ≤ x' u + E u ∧ x' u ≤ x u + E u
variable {δ δ' : ℝ≥0∞} {x x' x'' : Drawn P → ℝ≥0∞}
theorem Near.of_eq (h : ∀ u, x u = x' u) : Near δ x x' := ⟨fun _ => 0, by simp, fun u => by simp [h u]⟩
theorem Near.trans : Near δ x x' → Near δ' x' x'' → Near (δ + δ') x x''
  | ⟨E, a, b⟩, ⟨E', a', b'⟩ => ⟨fun u => E u + E' u, by rw [mean_add]; gcongr, fun u =>
    ⟨(b u).1.trans ((add_le_add_left (b' u).1 _).trans_eq (by ring)),
      (b' u).2.trans ((add_le_add_left (b u).2 _).trans_eq (by ring))⟩⟩
theorem Near.congr {z z' : Drawn P → ℝ≥0∞} (h : Near δ x x') (e : ∀ u, z u = x u) (e' : ∀ u, z' u = x' u) : Near δ z z' := by
  rwa [funext e, funext e']
theorem Near.mul {c : ℝ≥0∞} (hc : c ≤ 1) : Near δ x x' → Near δ (fun u => x u * c) fun u => x' u * c
  | ⟨E, a, b⟩ => have k {s t e : ℝ≥0∞} (h : s ≤ t + e) : s * c ≤ t * c + e :=
      (mul_le_mul_left h c).trans (by rw [add_mul]; gcongr; exact mul_le_of_le_one_right' hc)
    ⟨E, a, fun u => ⟨k (b u).1, k (b u).2⟩⟩

theorem mean_multiples {G : Type} [AddCommGroup G] [Fintype G] (n : ℕ) (f : G → ℝ≥0∞) :
    mean (unif (multiples n G)) (fun k => f k) = mean (unif G) fun x => f (n • x) := by
  have := Math.unif_map_hom (H := multiples n G) (nsmulAddMonoidHom n : G →+ G).rangeRestrict
    (AddMonoidHom.rangeRestrict_surjective _)
  rw [← this, mean_map]
  rfl
theorem inj_two {α : Type} {a b : α} (h : a ≠ b) : Injective ![a, b] := fun s t e => by
  fin_cases s <;> fin_cases t <;> simp_all [eq_comm]
variable {M : Masked} (h : M.logB + 2 ≤ M.logq) (h' : 2 ≤ M.logB * M.ℓ)
/-- The mean of a test over the block, for a given mask. -/
def bar (M : Masked) (d : Fin (M.ℓ + 1)) (F : ℤ × ℤ → ℝ≥0∞) (a : ℤ) : ℝ≥0∞ := av (parts M d) fun t => F (4 * t, a)
theorem mean_callLaw (d : Fin (M.ℓ + 1)) (F : ℤ × ℤ → ℝ≥0∞) : mean (callLaw P M d) F = mean (maskLaw P M) (bar M d F) := by
  simp only [callLaw, Streams.both, mean_bind, mean_map]
  exact mean_comm _ _ _
include h h'
theorem places (a : Fin 2 → Fin (M.ℓ + 1) → ℤ) (g : Fin 2 → Fin M.ℓ → ZMod M.q) (F : Fin 2 × Fin (M.ℓ + 1) → ℤ → ℝ≥0∞) :
    mean (unif (multiples 4 (Fin 2 → Fin M.ℓ → ZMod M.q))) (fun k => ∏ p, F p (blk M (a p.1) ((g + k.1) p.1) p.2)) =
      ∏ p, av (parts M p.2) fun t => F p (4 * t) := by
  rw [mean_multiples 4 fun k => ∏ p, F p (blk M (a p.1) ((g + k) p.1) p.2), ← mean_unif_congr (finTwoArrowEquiv _).symm,
    mean_unif_prod]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two]
  rw [← blocks (a 0) (g 0) h h', ← blocks (a 1) (g 1) h h', ← mean_mul_const]
  exact mean_congr _ fun x _ => by rw [← mean_mul]; rfl
theorem two (a : Fin 2 → Fin (M.ℓ + 1) → ℤ) (g : Fin 2 → Fin M.ℓ → ZMod M.q) {p p' : Fin 2 × Fin (M.ℓ + 1)} (ne : p ≠ p')
    (F F' : ℤ → ℝ≥0∞) : mean (unif (multiples 4 (Fin 2 → Fin M.ℓ → ZMod M.q)))
      (fun k => F (blk M (a p.1) ((g + k.1) p.1) p.2) * F' (blk M (a p'.1) ((g + k.1) p'.1) p'.2)) =
      (av (parts M p.2) fun t => F (4 * t)) * av (parts M p'.2) fun t => F' (4 * t) := by
  have := places h h' a g fun s => if s = p then F else if s = p' then F' else fun _ => 1
  rw [Fintype.prod_eq_mul p p' ne fun s e => by simp [e.1, e.2, av_const]] at this
  simp only [if_true, if_neg ne.symm] at this
  rw [← this]
  refine mean_congr _ fun k _ => ?_
  rw [Fintype.prod_eq_mul p p' ne fun s e => by simp [e.1, e.2]]
  simp only [if_true, if_neg ne.symm]

variable {n : ℕ} {W : Type} {others : Drawn P → Drawn P} {side : State P → W} (mask : W → Blocks (M.ℓ + 1) n)
  {φ : Drawn P → State P → Blocks M.ℓ n}
  (I : ∀ π : Fin 2 → Fin n × Fin 256, π.Injective → Inner (multiples 4 _) δ others side fun u y => atPlaces M.q π (φ u y))
  {r : Drawn P → State P → ℝ≥0∞} (r1 : ∀ u y, r u y ≤ 1) (ro : ∀ u, r (others u) = r u)
include I r1 ro
/-- Two calls. -/
theorem calls {j j' : Calls M n} (ne : j ≠ j') {F F' : ℤ × ℤ → ℝ≥0∞} (f : ∀ x, F x ≤ 1) (f' : ∀ x, F' x ≤ 1) :
    Near δ (fun u => mean (inside P) fun y => r u y * (F (call M (mask (side y)) (φ u y) j) * F' (call M (mask (side y)) (φ u y) j')))
      fun u => mean (inside P) fun y => r u y *
        (bar M j.1 F (mask (side y) j.1 j.2.1 j.2.2) * bar M j'.1 F' (mask (side y) j'.1 j'.2.1 j'.2.2)) := by
  obtain ⟨π, t, inj, e, e', ne'⟩ : ∃ (π : Fin 2 → Fin n × Fin 256) (t : Fin 2), π.Injective ∧ π 0 = j.2 ∧ π t = j'.2 ∧
      ((0 : Fin 2), j.1) ≠ (t, j'.1) := by
    by_cases s : j.2 = j'.2
    · exact ⟨![j.2, (j.2.1, j.2.2 + 1)], 0, inj_two (by simp [Prod.ext_iff]), rfl, s,
        fun e => ne (Prod.ext (Prod.ext_iff.1 e).2 s)⟩
    · exact ⟨![j.2, j'.2], 1, inj_two s, rfl, rfl, by simp⟩
  let a (w : W) (s : Fin 2) (d : Fin (M.ℓ + 1)) := mask w d (π s).1 (π s).2
  refine ⟨_, I π inj r r1, fun u => ?_⟩
  have := tests _ _ _ (multiples 4 _) (inside P) (r (others u)) (fun y => (y.1, side y)) (fun y => atPlaces M.q π (φ u y))
    (fun w g => F (blk M (a w.2 0) (g 0) j.1, a w.2 0 j.1) * F' (blk M (a w.2 t) (g t) j'.1, a w.2 t j'.1))
    fun _ _ => mul_le_one' (f _) (f' _)
  have b (w : W) (g) := two h h' (a w) g ne' (fun s => F (s, a w 0 j.1)) fun s => F' (s, a w t j'.1)
  simp only [b] at this
  simp only [call_eq, bar, ← e, ← e']
  rw [ro] at this ⊢
  exact ⟨this.1, this.2.1⟩
/-- One call. -/
theorem single (j : Calls M n) {F : ℤ × ℤ → ℝ≥0∞} (f : ∀ x, F x ≤ 1) :
    Near δ (fun u => mean (inside P) fun y => r u y * F (call M (mask (side y)) (φ u y) j))
      fun u => mean (inside P) fun y => r u y * bar M j.1 F (mask (side y) j.1 j.2.1 j.2.2) := by
  simpa [bar, av_const] using calls h h' mask I r1 ro (j := j) (j' := (j.1, j.2.1, j.2.2 + 1)) (by simp [Prod.ext_iff]) f
    (F' := fun _ => 1) fun _ => le_rfl
end Vrf.Lattice.Rate.Pairs
