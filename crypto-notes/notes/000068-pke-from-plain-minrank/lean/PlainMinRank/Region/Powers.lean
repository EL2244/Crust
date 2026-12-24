import PlainMinRank.Stages
import PlainMinRank.Region.Arrow

/-!
# Sizes as exponents

From here on every size is a power of `q`, and is named by its exponent. Sums of sizes cost one more factor `q`, and the tactic
`power_bound` keeps track of that.
-/

noncomputable section
namespace PlainMinRank
open Complexity

/-- `x ≤ q ^ e` for large `q`, in a form from which the exponent can be read off by unification. -/
structure PowerBound (q x e : ℕ) : Prop where
  le : 8 ≤ q → x ≤ q ^ e

namespace PowerBound
variable {q x y e f : ℕ}

theorem pow : PowerBound q (q ^ e) e := ⟨fun _ => le_rfl⟩

theorem of_le (h : x ≤ q ^ e) : PowerBound q x e := ⟨fun _ => h⟩

theorem small (h : x ≤ q) : PowerBound q x 1 := ⟨fun _ => by simpa using h⟩

theorem mul (hx : PowerBound q x e) (hy : PowerBound q y f) : PowerBound q (x * y) (e + f) :=
  ⟨fun hq => pow_add q e f ▸ Nat.mul_le_mul (hx.le hq) (hy.le hq)⟩

theorem le_pow (hq : 8 ≤ q) (hx : PowerBound q x e) (le : e ≤ f) : x ≤ q ^ f :=
  (hx.le hq).trans (Nat.pow_le_pow_right (by omega) le)

theorem add (hx : PowerBound q x e) (hy : PowerBound q y f) : PowerBound q (x + y) (max e f + 1) := ⟨fun hq => by
  have := hx.le_pow hq (le_max_left e f)
  have := hy.le_pow hq (le_max_right e f)
  have := Nat.mul_le_mul_left (q ^ max e f) hq
  rw [pow_succ]
  omega⟩

end PowerBound

/-- Proves `x ≤ q ^ e`, for a sum `x` of products of powers of `q`, by comparing exponents. The argument proves `8 ≤ q`. -/
macro "power_bound " hq:term : tactic => `(tactic| (
  try simp -failIfUnchanged only [Fintype.card_fin, Fintype.card_prod, Fintype.card_sum, Fintype.card_option]
  apply PowerBound.le_pow $hq
  repeat first
    | with_reducible apply PowerBound.pow
    | with_reducible apply PowerBound.mul
    | with_reducible apply PowerBound.add
    | (with_reducible apply PowerBound.of_le; with_reducible assumption)
    | (with_reducible apply PowerBound.small); omega
  omega))

variable {l : Filter Scale} {ε : ℝ}

/-- A loss by the factor `n` is within any larger factor. -/
theorem loss_le {x : ℝ} {N : ℕ} (hε : 0 < ε) (n : ℕ) (h : n ≤ N) (le : x ≤ n * ε := by push_cast; linarith) : x ≤ N * ε :=
  le.trans (by gcongr)

/-- MinRank is hard with side `q ^ n`, with `q ^ k` matrices and with rank `q ^ r`. -/
def HasInstance (l : Filter Scale) (n k r : ℕ) : Prop :=
  ∀ᶠ s in l, s.tests.Near s.ε (minRank (s.q ^ n) (s.q ^ n) (s.q ^ k) (s.q ^ r)) (unif _)

/-- The shapes whose exponents are in `S`. Fewer members will do. -/
def shapesIn (q : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (r k c : ℕ) : Prop := ∃ t ∈ S, r = q ^ t.1 ∧ k ≤ q ^ t.2.1 ∧ c = q ^ t.2.2

/-- There is a common-support pad on families of `q ^ d` matrices of size `q ^ p × q ^ m`, with `O(q ^ k)` public families and
relative inner dimension `O(1 / q ^ g)`. Because of the constant, `k` and `g` stay the same through a recursion of fixed depth. -/
def Reaches (l : Filter Scale) (k g p d m : ℕ) : Prop :=
  ∃ c : ℕ, ∀ᶠ s in l, s.tests.CommonPad s.ε (Fin (s.q ^ p)) (Fin (s.q ^ d)) (Fin (s.q ^ m)) (c * s.q ^ k) (c / (s.q ^ g : ℕ))

/-- The same for a *wide* family, the paper's `ψ(H, e)`: it has `q ^ 2e` members, each `q ^ e` times wider than tall. -/
abbrev ReachesWide (l : Filter Scale) (k g H e : ℕ) : Prop := Reaches l k g H (2 * e) (H + e)

namespace Reaches
variable {k g p d m p' d' m' : ℕ}

theorem transpose (h : Reaches l k g p d m) : Reaches l k g m d p := h.imp fun _ h => h.mono fun _ h => h.transpose

variable [Regime l]

theorem mono (h : Reaches l k g p d m) (rows : p' = p := by omega) (members : d' ≤ d := by omega) (columns : m' = m := by omega) :
    Reaches l k g p' d' m' := h.imp fun c h => by
  filter_upwards [h, Regime.large (l := l) 8] with s h hq
  exact h.mono le_rfl (by rw [rows]) (by power_bound hq) (by rw [columns]) le_rfl le_rfl

/-- The rule (Entries-as-secret), which ends each recursion. -/
theorem of_entries (few : p + d + m ≤ k) : Reaches l k g p d m := ⟨1, by
  filter_upwards [Regime.pos l, Regime.large (l := l) 8] with s pos hq
  exact Tests.CommonPad.of_entries.mono pos.le rfl le_rfl rfl (by rw [one_mul]; power_bound hq) (by positivity)⟩

/-- Groups of `q ^ t` members are stacked into one. -/
theorem stack {t : ℕ} (h : Reaches l k g p (d + t) m) : Reaches l k g (p + t) d m := h.imp fun c h => by
  filter_upwards [h] with s h
  refine ((Tests.Arrow.of_stacking (R := Fin (s.q ^ p)) (H := Fin (s.q ^ t)) (J := Fin (s.q ^ d)) (C := Fin (s.q ^ m))).commonPad
    (θ := 0) (by simp) (by simp) fun r k c ⟨hr, hk, hc⟩ => h.mono le_rfl ?_ ?_ ?_ le_rfl le_rfl).mono ?_ ?_ le_rfl rfl ?_ ?_ <;>
    simp_all [pow_add]

/-- **Lemma 16.8.** A wide family is stacked into any taller one of the same width that has no more entries. -/
theorem fill {H e : ℕ} (wide : ReachesWide l k g H e) (sizes : H ≤ p ∧ d + p ≤ H + 2 * e ∧ m = H + e := by omega) :
    Reaches l k g p d m := (stack (p := H) (d := d) (t := p - H) (m := m) (mono wide)).mono

/-- An arrow is blown up by `q ^ h₁` rows and `q ^ h₂` columns, and pads are substituted for its smaller families. -/
theorem of_arrow {n : ℕ} (S : Finset (ℕ × ℕ × ℕ)) (h₁ h₂ : ℕ) (smaller : ∀ t ∈ S, Reaches l k g (h₁ + t.1) t.2.1 (h₂ + t.2.2))
    (arrow : ∀ᶠ s in l, ∃ (R C : Type) (_ : Fintype R) (_ : Fintype C) (a w : ℕ),
      s.tests.Arrow s.ε R (Fin (s.q ^ d)) C a w n (shapesIn s.q S) ∧ Fintype.card R = s.q ^ p ∧ Fintype.card C = s.q ^ m ∧
      s.q ^ (max h₁ h₂ + 1) * a * s.q ^ g ≤ s.q ^ (h₁ + p) ∧ s.q ^ (max h₁ h₂ + 1) * w * s.q ^ g ≤ s.q ^ (h₂ + m)) :
    Reaches l k g (h₁ + p) d (h₂ + m) := by
  choose c pads using fun t : S => smaller t.1 t.2
  refine ⟨1 + n * ∑ t, c t, Regime.absorb (h₁ + h₂ + 2) ?_⟩
  filter_upwards [arrow, Filter.eventually_all.2 pads, Regime.hasTiling l (max h₁ h₂), Regime.pos l, Regime.large (l := l) 8,
    Regime.large (l := l) n] with s ⟨R, C, _, _, a, w, arrow, hR, hC, ha, hw⟩ pads tiling pos hq hn
  obtain ⟨tiling⟩ := tiling.tiling (Fin (s.q ^ h₁)) (Fin (s.q ^ h₂)) (Fin (s.q ^ (max h₁ h₂ + 1))) (by power_bound hq)
    (by power_bound hq) (by simp)
  have relative {x y : ℕ} (h : x * s.q ^ g ≤ y) : (x : ℝ) ≤ 1 / (s.q ^ g : ℕ) * y := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast h
  have pad := (arrow.blowUp tiling
    (shape' := fun r k c => ∃ t : S, r = s.q ^ (h₁ + t.1.1) ∧ k ≤ s.q ^ t.1.2.1 ∧ c = s.q ^ (h₂ + t.1.2.2))
    fun r k c ⟨t, ht, hr, hk, hc⟩ => ⟨⟨t, ht⟩, by simp [hr, pow_add], hk, by simp [hc, pow_add]⟩).commonPad
    (K := (∑ t, c t) * s.q ^ k) (θ' := (∑ t, c t : ℕ) / (s.q ^ g : ℕ))
    (relative (by simpa [hR, pow_add _ h₁] using ha)) (relative (by simpa [hC, pow_add _ h₂] using hw))
    fun r k _ ⟨t, hr, hk, hc⟩ =>
      have le : c t ≤ ∑ t, c t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      (pads t).mono le_rfl (by simp [hr]) (by simpa using hk) (by simp [hc]) (Nat.mul_le_mul_right _ le)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 le) (Nat.cast_nonneg _))
  simp only [Fintype.card_fin] at pad
  exact pad.mono (loss_le pos (s.q ^ h₁ * s.q ^ h₂ + n) (by power_bound hq)) (by simp [hR, pow_add]) le_rfl
    (by simp [hC, pow_add]) (by nlinarith [Nat.zero_le (s.q ^ k)]) (le_of_eq (by push_cast; ring))

/-- **Lemma 16.1.** The blow-up of one instance, cut into `q ^ d` slices of columns. -/
theorem move {n κ r h₁ h₂ : ℕ} (smaller : Reaches l k g h₁ κ h₂) (hard : HasInstance l n κ r) (slices : d ≤ n)
    (noise : max h₁ h₂ + 1 + r + g ≤ h₁ + n) : Reaches l k g (h₁ + n) d (h₂ + (n - d)) := by
  refine of_arrow (n := 1) {(0, κ, 0)} h₁ h₂ (by simpa using smaller) ?_
  filter_upwards [hard, Regime.large (l := l) 8] with s hard hq
  have hard := hard.minRank_on (Fin (s.q ^ n)) (Fin (s.q ^ r)) (Fin (s.q ^ (n - d)) × Fin (s.q ^ d)) (by simp) (by simp)
    (by power_bound hq)
  exact ⟨_, _, _, _, _, _, .of_instance hard ⟨(0, κ, 0), by simp⟩, by simp, by simp, by power_bound hq, by simp⟩

/-- **Lemmas 16.1 and 16.8 together.** A family with `d + m = p + e` is reduced to a wide one with smaller matrices. -/
theorem of_wide {n κ r H e e' : ℕ} (smaller : ReachesWide l k g H e') (hard : HasInstance l n κ r)
    (sizes : d + m = p + e ∧ d ≤ n ∧ r + e + g < n ∧ κ ≤ e + e' ∧ e ≤ e' ∧ H + e' + n = p + e) : Reaches l k g p d m :=
  have stacked : Reaches l k g (H + (e' - e)) κ (H + e') := fill smaller
  (stacked.move (d := d) hard (by omega) (by omega)).mono

/-- One more factor `q` pays for the constant, and the public part is forgotten. -/
theorem familyPad (h : Reaches l k (g + 1) p d p) : ∀ᶠ s in l,
    s.tests.FamilyPad s.ε (s.q ^ p) (s.q ^ d) (s.q ^ p) (s.q ^ (k + 1)) (s.q ^ (p - g)) (s.q ^ (p - g)) := by
  obtain ⟨c, h⟩ := h
  filter_upwards [h, Regime.large (l := l) 8, Regime.large (l := l) c] with s h hq hc
  obtain ⟨π, ι, _, P, Ω, μ, T, E, a, w, ⟨card, ha, hw⟩, hP, -, noise, fools, mem⟩ := h
  have bound : (c / (s.q ^ (g + 1) : ℕ) * Fintype.card (Fin (s.q ^ p)) : ℝ) ≤ (s.q ^ (p - g) : ℕ) := by
    rw [Fintype.card_fin, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast (by rw [← pow_add]; power_bound hq : c * s.q ^ p ≤ s.q ^ (p - g) * s.q ^ (g + 1))
  refine .of fools (fun x => P x.1) (card.trans (by power_bound hq)) (fun x _ => ⟨E x.1 x.2, ?_, ?_⟩) (hP.comap _)
  · exact compression_mono (Nat.cast_le.1 (ha.trans bound)) (Nat.cast_le.1 (hw.trans bound))
      (submatrix_mem_compression (noise x.2) (x.1, ·) id id)
  · obtain ⟨_, rfl, h⟩ := mem x.1 x.2
    rwa [add_zero] at h

end Reaches

end PlainMinRank
