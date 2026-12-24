import Vrf.Lattice.Proof.Rate.Plan
/-! # The share of residues that fail a guard -/
noncomputable section
namespace Vrf.Lattice.Rate.Guards
open Classical Common Finset
open scoped ENNReal

theorem unif_le {q : ℕ} [NeZero q] {β : Type} (T : Finset β) (f : β → ZMod q) (E : ZMod q → Prop) (h : ∀ x, E x → ∃ b ∈ T, f b = x) :
    mean (unif (ZMod q)) (fun x => ind (E x)) ≤ #T / q := by
  have := mean_unif_set {x | E x} #T ((Set.encard_le_encard (t := f '' T) fun x hx => by simpa using h x hx).trans
    ((Set.encard_image_le _ _).trans (by simp)))
  rwa [ZMod.card] at this
theorem mean_top {G : Type} [AddCommGroup G] [Fintype G] (g : G) (F : G → ℝ≥0∞) :
    mean (unif (⊤ : AddSubgroup G)) (fun k => F (g + k)) = mean (unif G) F := by
  rw [← mean_unif_equiv (Equiv.addLeft g) F]
  exact mean_unif_congr AddSubgroup.topEquiv.toEquiv fun x => F (g + x)

variable {q Δ p : ℕ} [NeZero q]
theorem rest_share (hq : q = p * Δ + 1) (hΔ : 0 < Δ) (h : ℕ) :
    mean (unif (ZMod q)) (fun x => ind (¬ Keeps ((x.val : ℤ) % Δ) h Δ)) ≤ (h * (2 * p + 1) : ℕ) / q := by
  refine (unif_le ((range (p + 1) ×ˢ range h).disjSum (range p ×ˢ range h))
    (Sum.elim (fun a => (a.1 * Δ + a.2 : ℕ)) fun a => (a.1 * Δ + (Δ - 1 - a.2) : ℕ)) _ fun x hx => ?_).trans (le_of_eq ?_)
  · have l := x.val_lt
    have e := Nat.div_add_mod' x.val Δ
    have m := Nat.mod_lt x.val hΔ
    have d : x.val / Δ < p + 1 := by rw [Nat.div_lt_iff_lt_mul hΔ]; nlinarith
    rw [Keeps, ← Int.natCast_mod] at hx
    by_cases c : x.val % Δ < h
    · exact ⟨.inl (x.val / Δ, x.val % Δ), by simp [c]; omega, by simp [e, -Nat.cast_add]⟩
    · have d' : x.val / Δ < p := by
        by_contra n
        have : x.val / Δ = p := by omega
        rw [this] at e
        omega
      refine ⟨.inr (x.val / Δ, Δ - 1 - x.val % Δ), by simp [d']; omega, ?_⟩
      rw [Sum.elim_inr, show Δ - 1 - (Δ - 1 - x.val % Δ) = x.val % Δ by omega, e, ZMod.natCast_zmod_val]
  · congr 2; simp; ring
theorem floor_share (hq : q = p * Δ + 1) (hΔ : 0 < Δ) (h : ℕ) :
    mean (unif (ZMod q)) (fun x => ind (¬ Keeps ((x.val : ℤ) / Δ) h p)) ≤ (2 * h * Δ + 1 : ℕ) / q := by
  refine (unif_le ((range (h * Δ)).disjSum (range (h * Δ + 1)))
    (Sum.elim (fun a => (a : ℕ)) fun a => (q - 1 - a : ℕ)) _ fun x hx => ?_).trans (le_of_eq ?_)
  · have l := x.val_lt
    rw [Keeps, ← Int.natCast_div] at hx
    by_cases c : x.val / Δ < h
    · exact ⟨.inl x.val, by simpa using (Nat.div_lt_iff_lt_mul hΔ).1 c, by simp⟩
    · have : p ≤ x.val / Δ + h := by omega
      have e := Nat.div_mul_le_self x.val Δ
      have : p * Δ ≤ x.val + h * Δ := by nlinarith
      refine ⟨.inr (q - 1 - x.val), by simp; omega, ?_⟩
      rw [Sum.elim_inr, show q - 1 - (q - 1 - x.val) = x.val by omega, ZMod.natCast_zmod_val]
  · congr 2; simp; ring

theorem mean_double {G : Type} [AddCommGroup G] [Fintype G] (n : ℕ) (F : G → ℝ≥0∞) :
    mean (unif (multiples n G)) (fun k => F k) = mean (unif G) fun y => F (n • y) := by
  let φ : G →+ multiples n G := (nsmulAddMonoidHom n : G →+ G).rangeRestrict
  have s : Function.Surjective φ := AddMonoidHom.rangeRestrict_surjective _
  choose r hr using s
  calc _ = mean (unif G) fun y => mean (unif (multiples n G)) fun k => F (φ y + k : multiples n G) := by
        rw [← mean_const (unif G) (mean _ _)]
        exact mean_congr _ fun y _ => (mean_unif_equiv (Equiv.addLeft (φ y)) fun k => F k).symm
    _ = mean (unif (multiples n G)) fun k => mean (unif G) fun y => F (n • y) := by
        rw [mean_comm]
        refine mean_congr _ fun k _ => ?_
        rw [← mean_unif_equiv (Equiv.addRight (r k)) fun y => F (n • y)]
        refine mean_congr _ fun y _ => congrArg F ?_
        rw [← hr k, ← map_add, hr]; rfl
    _ = _ := mean_const _ _
/-- On a coset of 2, a window of 2V residues modulo 2GV has the share 1/G. -/
theorem value_share {Q N G V : ℕ} [NeZero Q] (hQ : Q = N * (G * (2 * V))) (g : ZMod Q) (a : ℤ) :
    mean (unif (multiples 2 (ZMod Q))) (fun k => ind (¬ Keeps ((((g + k).val : ℤ) - a) % Q % (G * (2 * V : ℕ))) V (G * (2 * V : ℕ)))) ≤
      (G : ℝ≥0∞)⁻¹ := by
  have h0 : 0 < N * (G * (2 * V)) := hQ ▸ Nat.pos_of_neZero Q
  have hV : 0 < V := by by_contra h; simp [show V = 0 by omega] at h0
  have hG : 0 < G := by by_contra h; simp [show G = 0 by omega] at h0
  have hN : 0 < N := by by_contra h; simp [show N = 0 by omega] at h0
  set b : ℤ := ((g.val : ℤ) - a + V) / 2
  rw [mean_double 2 fun k => ind (¬ Keeps ((((g + k).val : ℤ) - a) % Q % (G * (2 * V : ℕ))) V (G * (2 * V : ℕ))),
    ← mean_unif_equiv (Equiv.subRight (b : ZMod Q))]
  refine (unif_le (range (2 * N) ×ˢ range V) (fun x => (x.1 * (G * V) + x.2 : ℕ)) _ fun x hx => ?_).trans (le_of_eq ?_)
  · have W : 0 < G * V := by positivity
    have l := x.val_lt
    refine ⟨(x.val / (G * V), x.val % (G * V)), ?_, by rw [Nat.div_add_mod', ZMod.natCast_zmod_val]⟩
    simp only [mem_product, mem_range]
    refine ⟨by rw [Nat.div_lt_iff_lt_mul W]; nlinarith, ?_⟩
    have dv : ((G : ℤ) * (2 * V : ℕ)) ∣ Q := ⟨N, by rw [hQ]; push_cast; ring⟩
    rw [Int.emod_emod_of_dvd _ dv] at hx
    have c : (((g + 2 • (x - b)).val : ℤ)) ≡ g.val + 2 * (x.val - b) [ZMOD Q] := by
      rw [← ZMod.intCast_eq_intCast_iff]; simp
    obtain ⟨t, ht⟩ := (c.of_dvd dv).dvd
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (x.val : ℤ) = G * V * s + (x.val % (G * V) : ℕ) :=
      ⟨x.val / (G * V), by push_cast; rw [Int.mul_ediv_add_emod]⟩
    have m := Nat.mod_lt x.val W
    generalize x.val % (G * V) = ρ at hs m
    by_contra n
    apply hx
    have b2 : (g.val : ℤ) - a + V = 2 * b + (g.val - a + V) % 2 := by rw [Int.mul_ediv_add_emod]
    have b3 := Int.emod_two_eq ((g.val : ℤ) - a + V)
    generalize ((g.val : ℤ) - a + V) % 2 = ε at b2 b3
    have m' : (ρ : ℤ) < G * V := by exact_mod_cast m
    have : (((g + 2 • ((Equiv.subRight (b : ZMod Q)) x)).val : ℤ) - a) % (G * (2 * V : ℕ)) = 2 * ρ + ε - V := by
      rw [Equiv.subRight_apply, show (((g + 2 • (x - b)).val : ℤ) - a) = 2 * ρ + ε - V + (G * (2 * V : ℕ)) * (s - t) by
        push_cast at ht ⊢; linear_combination b2 + 2 * hs - ht, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by push_cast; rcases b3 with h | h <;> nlinarith)
    rw [this]
    constructor
    · omega
    · push_cast; rcases b3 with h | h <;> nlinarith
  · rw [hQ, card_product, card_range, card_range, show N * (G * (2 * V)) = (2 * N * V) * G by ring, Nat.cast_mul (2 * N * V),
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
      ENNReal.inv_mul_cancel (by simp; omega) (ENNReal.natCast_ne_top _), one_mul]
end Vrf.Lattice.Rate.Guards
