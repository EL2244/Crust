import Vrf.Lattice.Proof.Bytes.Pack
import Vrf.Lattice.Statement.Moves
import Vrf.Lattice.Statement.Unique
/-! # Two responses with one first message (proofs.md, Theorem 1, second paragraph) -/
noncomputable section
namespace Vrf.Lattice.UniqueProof
open Classical Common Digest
variable {P : Params}

theorem close_of_div {a b W : ℤ} (hW : 0 < W) (h : a / W = b / W) : |a - b| < W := by
  have := Int.emod_add_mul_ediv a W; have := Int.emod_add_mul_ediv b W
  have := Int.emod_nonneg a hW.ne'; have := Int.emod_nonneg b hW.ne'
  have := Int.emod_lt_of_pos a hW; have := Int.emod_lt_of_pos b hW
  rw [h] at *; rw [abs_lt]; constructor <;> linarith
theorem modEq_of_eq {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ rfl
theorem toLE_int {n : ℕ} {a b : ℤ} (ha : 0 ≤ a ∧ a < 256 ^ n) (hb : 0 ≤ b ∧ b < 256 ^ n)
    (e : toLE n a.toNat = toLE n b.toNat) : a = b := by
  have k {a : ℤ} (ha : 0 ≤ a ∧ a < 256 ^ n) : a.toNat < 256 ^ n := (Int.toNat_lt ha.1).2 (by exact_mod_cast ha.2)
  have := toLE_inj (k ha) (k hb) e
  omega
theorem Q_pos : (0 : ℤ) < P.Q := by unfold Params.Q; positivity
theorem Δ_pos : (0 : ℤ) < P.Δ := by unfold Params.Δ; positivity
theorem unit_pos (hP : P.Sized) {n : ℕ} (h : n ≤ P.longest) : (0 : ℤ) < P.G * P.unit n := by
  have : P.places n ≤ P.logQ := (Nat.div_le_div_right (Nat.mul_le_mul_left 8 h)).trans hP.value.2.2.2.2.1.le
  have : 0 < P.unit n := Nat.div_pos (Nat.pow_le_pow_right two_pos this) (by positivity)
  unfold Params.G; positivity
theorem bind_cell (hP : P.Sized) (a : ℤ) : 0 ≤ a % P.q / P.Δ ∧ a % P.q / P.Δ < 256 ^ P.cell := by
  have hq : (P.q : ℤ) = P.p * P.Δ + 1 := by exact_mod_cast hP.prime.1
  have hp : (P.p : ℤ) < 256 ^ P.cell := by exact_mod_cast hP.prime.2.2
  have q0 : (0 : ℤ) < P.q := by rw [hq]; positivity
  refine ⟨Int.ediv_nonneg (Int.emod_nonneg _ q0.ne') Δ_pos.le, lt_of_le_of_lt (Int.ediv_le_of_le_mul Δ_pos ?_) hp⟩
  have := Int.emod_lt_of_pos a q0; omega
theorem value_cell (hP : P.Sized) (a : ℤ) {W : ℤ} (hW : 0 < W) :
    0 ≤ a % P.Q - a % P.Q % W ∧ a % P.Q - a % P.Q % W < 256 ^ (P.logQ / 8) := by
  have e : (256 : ℤ) ^ (P.logQ / 8) = P.Q := by
    rw [Params.Q, ← Nat.mul_div_cancel' hP.value.1, Nat.mul_div_cancel_left _ (by norm_num), pow_mul]; norm_num
  have h0 := Int.emod_nonneg a (Q_pos (P := P)).ne'
  have := Int.emod_lt_of_pos a (Q_pos (P := P)); have := Int.emod_nonneg (a % P.Q) hW.ne'
  have := Int.emod_add_mul_ediv (a % P.Q) W; have := mul_nonneg hW.le (Int.ediv_nonneg h0 hW.le)
  constructor <;> linarith

/-- The first message fixes the claim and the cells. -/
theorem message_parts (hP : P.Sized) {K7 : Binding P} {b claim claim'} {c c' : Fin P.T → ℤ} {z z'}
    (hl : claim.length ≤ P.longest) (hl' : claim'.length ≤ P.longest)
    (e : firstMessage K7 b claim c z = firstMessage K7 b claim' c' z') :
    claim = claim' ∧ ∀ j : Fin P.T, (∀ i k, |bindPhase K7 (c j) (z j) i k - bindPhase K7 (c' j) (z' j) i k| < P.Δ) ∧
      ∀ i, |valuePhase b claim (c j) (z j) i - valuePhase b claim (c' j) (z' j) i| < P.G * P.unit claim.length := by
  simp only [firstMessage, List.append_assoc] at e
  obtain ⟨l, e⟩ := List.append_inj e (by simp only [toLE_length])
  have long := hP.value.2.2.2.2.2.1
  obtain ⟨rfl, e⟩ := List.append_inj e (toLE_inj (by omega) (by omega) l)
  have w (v : Vec P.bind) := flatMap_length (f := fun φ : ℤ => toLE P.cell (φ / P.Δ).toNat) (fun _ => toLE_length ..) v.list
  simp only [Vec.list_length] at w
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by rw [bindCells, bindCells, length_rows fun _ => w _, length_rows fun _ => w _])
  refine ⟨rfl, fun j => ⟨fun i k => ?_, fun i => ?_⟩⟩
  · have := flatMap_inj (fun _ _ => by simp) (by simp) (congrFun (rows_inj (fun _ => by rw [w, w]) e₁) j)
    have := congrArg (·.getD (256 * i + k) (toLE P.cell ((0 : ℤ) / P.Δ).toNat)) this
    simp only [List.getD_map _ _ fun φ : ℤ => toLE P.cell (φ / P.Δ).toNat, Vec.list_getD] at this
    exact close_of_div Δ_pos (toLE_int (bind_cell hP _) (bind_cell hP _) this)
  · have hW := unit_pos hP hl
    have := flatMap_inj (fun _ _ => by simp) (by simp) (congrFun (rows_inj (fun _ => by
      rw [flatMap_length fun _ => toLE_length .., flatMap_length fun _ => toLE_length ..]; simp) e₂) j)
    rw [List.map_ofFn, List.map_ofFn] at this
    have := toLE_int (value_cell hP _ hW) (value_cell hP _ hW) (congrFun (List.ofFn_injective this) i)
    refine close_of_div hW (mul_left_cancel₀ hW.ne' ?_)
    have k (a W : ℤ) : W * (a / W) = a - a % W := by rw [Int.emod_def]; ring
    rw [k, k]; exact this

/-! ## Digits -/
theorem top_mod {B Q w : ℤ} (hB : 0 < B) (hQ : 0 < Q) : B * (w % Q) / Q = B * w / Q % B := by
  have h0 := Int.emod_nonneg w hQ.ne'; have h1 := Int.emod_lt_of_pos w hQ
  conv_rhs => rw [← Int.emod_add_mul_ediv w Q, mul_add, mul_left_comm, Int.add_mul_ediv_left _ _ hQ.ne', Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (Int.ediv_nonneg (by positivity) hQ.le) (Int.ediv_lt_of_lt_mul hQ (by gcongr))).symm
/-- A clear claim gives the top bits of all that lies within J·G·U of J·v, modulo Q. -/
theorem digits_near {claim : Bytes} (h : Clear P claim) {w : Fin P.m → ℤ}
    (near : ∀ i, ∃ e : ℤ, |e| ≤ J * (P.G * P.unit claim.length) ∧ w i ≡ J * centres P claim i + e [ZMOD P.Q]) :
    digits P (centres P claim) = top P w := by
  refine congrArg (fun f => pack P.β (List.ofFn f)) (funext fun i => congrArg Int.toNat ?_)
  obtain ⟨e, he, hw⟩ := near i
  have B : (0 : ℤ) < 2 ^ P.β := by positivity
  have key (e : ℤ) (he : |e| ≤ J * (P.G * P.unit claim.length)) : 2 ^ P.β * (J * centres P claim i + e) / P.Q =
      2 ^ P.β * J * (centres P claim i - P.G * P.unit claim.length) / P.Q := by
    rw [abs_le] at he
    refine le_antisymm ((Int.ediv_le_ediv Q_pos ?_).trans (h i).ge) (Int.ediv_le_ediv Q_pos ?_) <;>
      rw [mul_assoc] <;> gcongr <;> linarith [he.1, he.2]
  have := key 0 (by positivity)
  rw [add_zero] at this
  rw [hw, top_mod B Q_pos, top_mod B Q_pos, this, key e he]
/-- A scalar of Dot, with no reduction. -/
def scalar (b : Vec P.n6) (i : ℕ) : Vec P.n6 →+ ℤ where
  toFun z := at' (∑ l, b l * z l) i
  map_zero' := by simp [at']
  map_add' z z' := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, at']; split_ifs <;> simp
theorem odd_dvd_J : ∀ c : ℤ, Odd c → |c| < 2 * (8 : ℕ) → c ∣ J := fun c o h => by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  push_cast at h1 h2
  interval_cases c <;> first | (exfalso; revert o; decide) | decide

section
variable {c c' : ℤ} {z z' : Vec P.n6}
/-- Equal binding cells: the difference fits. -/
theorem fits_of {K7 : Binding P} (h : ∀ i k, |bindPhase K7 c z i k - bindPhase K7 c' z' i k| < P.Δ) :
    Binding.Fits P.q P.Δ (K7.t 0) (K7.A 0) ((c, z) - (c', z')) := fun i k => ⟨_, h i k, by
  refine .trans (modEq_of_eq ?_) ((Int.mod_modEq _ _).symm.sub (Int.mod_modEq _ _).symm)
  refine congrFun (?_ : (_ : R) = K7.phase c z 0 i - K7.phase c' z' 0 i) k
  simp only [Layer.phase, Mat.app, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Int.cast_sub]
  ring⟩
/-- Equal value cells: if J·z̄ = c̄·K, a clear claim gives the top bits of Dot(K). -/
theorem digits_of {b claim} (clear : Clear P claim) (hc : |c| ≤ 8) (hc' : |c'| ≤ 8) (o : Odd (c - c')) {K : Vec P.n6}
    (e : (J : ℤ) • (z - z') = (c - c') • K)
    (h : ∀ i, |valuePhase b claim c z i - valuePhase b claim c' z' i| < P.G * P.unit claim.length) :
    digits P (centres P claim) = top P (dot P b K) := by
  obtain ⟨u, hu⟩ := odd_dvd_J _ o (by have := Int.odd_iff.1 o; rw [abs_lt, abs_le] at *; omega)
  have c0 : c - c' ≠ 0 := fun z => by simp [z] at o
  refine digits_near clear fun i => ⟨u * (valuePhase b claim c z i - valuePhase b claim c' z' i), ?_, ?_⟩
  · rw [abs_mul]
    refine mul_le_mul ?_ (h i).le (abs_nonneg _) (by positivity)
    exact Int.le_of_dvd (by decide) ((abs_dvd ..).2 ⟨_, hu.trans (mul_comm ..)⟩)
  · have e := congrArg (scalar b i) e
    rw [map_zsmul, map_zsmul, hu, smul_eq_mul, smul_eq_mul, mul_assoc, map_sub] at e
    have v (c z) : valuePhase b claim c z i ≡ scalar b i z - c * centres P claim i [ZMOD P.Q] :=
      (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).sub_right _)
    refine (Int.mod_modEq _ _).trans (.trans (modEq_of_eq ?_) (((v _ _).sub (v _ _)).mul_left u |>.add_left _).symm)
    refine (mul_left_cancel₀ c0 e).symm.trans ?_
    rw [hu]; ring
end
end Vrf.Lattice.UniqueProof
