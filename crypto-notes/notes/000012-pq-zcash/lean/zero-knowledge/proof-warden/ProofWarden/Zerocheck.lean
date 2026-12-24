import ProofWarden.LogRingSwitch
import Mathlib.LinearAlgebra.Lagrange

/-! Zerocheck with eq split off; tables are indexed by gate number. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset
namespace WardenIop
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F]

def lo (T : ℕ → F) : ℕ → F := fun g => T (2*g)
def df (T : ℕ → F) : ℕ → F := fun g => T (2*g) + T (2*g+1)
/-- fix the lowest variable of the multilinear extension to x -/
def fold (x : F) : (ℕ → F) →ₗ[F] (ℕ → F) where
  toFun T := fun g => T (2*g) + x * (T (2*g) + T (2*g+1))
  map_add' _ _ := by funext g; simp; ring
  map_smul' _ _ := by funext g; simp; ring
def foldL : List F → (ℕ → F) →ₗ[F] (ℕ → F)
  | [] => LinearMap.id
  | x :: l => foldL l ∘ₗ fold x
/-- multilinear extension at l, i.e. sum_g eq(l,g) T(g) over g < 2^|l| -/
def mle (l : List F) : (ℕ → F) →ₗ[F] F := LinearMap.proj 0 ∘ₗ foldL l
lemma mle_cons (x : F) (l T) : mle (x :: l) T = mle l (fold x T) := rfl
lemma fold_apply (x : F) (T g) : fold x T g = T (2*g) + x * (T (2*g) + T (2*g+1)) := rfl

lemma mle_zero : ∀ (l : List F) (T : ℕ → F), (∀ g < 2^l.length, T g = 0) → mle l T = 0
  | [], T, h => h 0 (by simp)
  | x :: l, T, h => mle_zero l _ fun g hg => by
      have e : 2^(x :: l).length = 2 * 2^l.length := by simp [pow_succ']
      rw [fold_apply, h (2*g) (by omega), h (2*g+1) (by omega)]; simp

theorem r_sound : ∀ (n : ℕ) (T : ℕ → F), (∃ g < 2^n, T g ≠ 0) →
    avgL n (fun r => ind (mle r T = 0)) ≤ n / Fintype.card F
  | 0, T, ⟨g, hg, h⟩ => by
      obtain rfl : g = 0 := by simpa using hg
      simp only [avgL]; rw [ind_false (by exact h)]; simp
  | n+1, T, ⟨g, hg, h⟩ => by
      have e1 : ((n+1:ℕ):ℝ) / Fintype.card F
          = (1:ℕ) / Fintype.card F + n / Fintype.card F := by push_cast; ring
      rw [e1]
      refine round_le (T (2*(g/2))) ![T (2*(g/2)) + T (2*(g/2)+1)] ?_ (by positivity)
        (fun e => avgL_le n fun _ _ => ind_le _) fun x hx => r_sound n (fold x T) ⟨g/2, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        have h2 := congrFun hc.2 0
        simp [hc.1] at h2
        rcases Nat.mod_two_eq_zero_or_one g with h3 | h3
        · exact h (by rw [← hc.1]; congr 1; omega)
        · exact h (by rw [← h2]; congr 1; omega)
      · rw [pow_succ] at hg; omega
      · rw [fold_apply, mul_comm x]; simpa using hx

/-- true coefficients (h1,h2) of the round polynomials -/
def hraw : List F → List F → (ℕ → F) → (ℕ → F) → (ℕ → F) → ℕ → Fin 2 → F
  | _, [], _, _, _, _ => 0
  | r, _ :: _, A, B, C, 0 =>
      ![mle r.tail (lo A * df B + df A * lo B + df C), mle r.tail (df A * df B)]
  | r, z :: zs, A, B, C, s+1 => hraw r.tail zs (fold z A) (fold z B) (fold z C) s
/-- sum_d (r + z^d) g_d -/
def linR {d : ℕ} (r z : F) : (Fin d → F) →ₗ[F] F :=
  ∑ i : Fin d, (r + z^(i.val+1)) • LinearMap.proj i
lemma linR_apply {d : ℕ} (r z : F) (g : Fin d → F) :
    linR r z g = r * ∑ i, g i + ∑ i, g i * z^(i.val+1) := by
  simp only [linR, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
def lin2 : List F → List F → (ℕ → Fin 2 → F) →ₗ[F] F
  | _, [] => 0
  | r, z :: zs => linR (r.headD 0) z ∘ₗ LinearMap.proj 0
      + lin2 r.tail zs ∘ₗ LinearMap.funLeft F _ Nat.succ
lemma lin2_cons (r : List F) (z zs g) : lin2 r (z :: zs) g
    = linR (r.headD 0) z (g 0) + lin2 r.tail zs (fun s => g (s+1)) := rfl
lemma lin2_congr : ∀ (zs r : List F) (g g' : ℕ → Fin 2 → F), (∀ s < zs.length, g s = g' s) →
    lin2 r zs g = lin2 r zs g'
  | [], _, _, _, _ => rfl
  | z :: zs, r, g, g', h => by
      rw [lin2_cons, lin2_cons, h 0 (by simp),
        lin2_congr zs _ _ _ fun s hs => h (s+1) (by simpa using hs)]
theorem hraw_causal : ∀ (s : ℕ) (r zs zs' : List F) (A B C : ℕ → F), zs.length = zs'.length →
    zs.take s = zs'.take s → hraw r zs A B C s = hraw r zs' A B C s
  | _, _, [], [], _, _, _, _, _ => rfl
  | _, _, [], _ :: _, _, _, _, h, _ => by simp at h
  | _, _, _ :: _, [], _, _, _, h, _ => by simp at h
  | 0, _, _ :: _, _ :: _, _, _, _, _, _ => rfl
  | s+1, _, _ :: _, _ :: _, _, _, _, h, h' => by
      simp at h h'; obtain ⟨rfl, h'⟩ := h'
      exact hraw_causal s _ _ _ _ _ _ h h'

lemma linR_round {d : ℕ} (Δ r : F) (δ : Fin d → F) (h : ¬ (Δ = 0 ∧ δ = 0)) {g : F → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h1 : ∀ x, g x ≤ 1) (h2 : ∀ x, Δ + linR r x δ ≠ 0 → g x ≤ c) :
    avg g ≤ d / Fintype.card F + c := by
  refine round_le (Δ + r * ∑ i, δ i) δ ?_ hc h1 fun x hx => h2 x (by rwa [linR_apply, ← add_assoc])
  by_cases hδ : δ = 0
  · left; simpa [hδ] using h
  · exact Or.inr hδ

theorem zc_sound : ∀ (n : ℕ) (r : List F) (A B C : ℕ → F) (p : ℕ → Fin 2 → F) (Δ : F)
    (G : List F → Fin 2 → F),
    avgL n (fun zs => ind (Δ + lin2 r zs (fun s => G (zs.take s) - (hraw r zs A B C s + p s)) = 0 ∧
      ¬ (Δ = 0 ∧ ∀ s < n, G (zs.take s) = hraw r zs A B C s + p s))) ≤ 2 * n / Fintype.card F
  | 0, r, A, B, C, p, Δ, G => by
      simp only [avgL]; rw [ind_false (by simp [lin2])]; simp
  | n+1, r, A, B, C, p, Δ, G => by
      have e1 : (2 * ((n+1:ℕ):ℝ)) / Fintype.card F
          = (2:ℕ) / Fintype.card F + 2 * n / Fintype.card F := by push_cast; ring
      rw [e1]
      set δ := G [] - (hraw r [0] A B C 0 + p 0) with hδ
      have IH := fun z => zc_sound n r.tail (fold z A) (fold z B) (fold z C) (fun s => p (s+1))
        (Δ + linR (r.headD 0) z δ) (fun l => G (z :: l))
      by_cases h : Δ = 0 ∧ δ = 0
      · refine (avg_le fun z => le_trans ?_ (IH z)).trans (le_add_of_nonneg_left (by positivity))
        refine (avgL_le_add (c := 0) n fun l hl => ?_).trans (add_zero _).le
        rw [add_zero]
        refine ind_mono fun ⟨h1, h2⟩ => ⟨(add_assoc _ _ _).trans h1, fun h3 => h2 ⟨h.1, ?_⟩⟩
        intro s hs
        cases s with
        | zero => exact sub_eq_zero.1 h.2
        | succ s => exact h3.2 s (by omega)
      · refine linR_round Δ (r.headD 0) δ h (by positivity)
          (fun e => avgL_le n fun _ _ => ind_le _) fun z hz => le_trans ?_ (IH z)
        refine (avgL_le_add (c := 0) n fun l hl => ?_).trans (add_zero _).le
        rw [add_zero]
        exact ind_mono fun ⟨h1, _⟩ => ⟨(add_assoc _ _ _).trans h1, fun h3 => hz h3.1⟩

/-- last round: coefficients 1..4 of (a+X(X+1)al)(b+X(X+1)be)+c -/
def h4 (A B C : ℕ → F) (α β : F) : Fin 4 → F :=
  ![A 0 * (df B 0 + β) + (df A 0 + α) * B 0 + df C 0,
    A 0 * β + (df A 0 + α) * (df B 0 + β) + α * B 0, (df A 0 + α) * β + α * (df B 0 + β), α * β]

/-- Vandermonde count for the b top coefficients -/
theorem top_count {t b k : ℕ} (htb : t ≤ b) (x : Fin t → F) (hx : Function.Injective x)
    (h0 : ∀ j, x j ≠ 0) (y : Fin t → F) :
    Nat.card {u : Fin b → F // ∀ j, ∑ i, x j ^ (k + i.val) * u i = y j}
      = Fintype.card F ^ (b - t) := by
  let L : (Fin b → F) →ₗ[F] (Fin t → F) :=
    LinearMap.pi fun j => ∑ i : Fin b, x j ^ (k + i.val) • LinearMap.proj i
  have hL : ∀ u j, L u j = ∑ i, x j ^ (k + i.val) * u i := by intro u j; simp [L]
  have hs : Function.Surjective L := by
    intro y
    set p := Lagrange.interpolate univ x (fun j => y j / x j ^ k) with hp
    have hd : p.degree < b := (Lagrange.degree_interpolate_lt _ hx.injOn).trans_le
      (by simpa using htb)
    refine ⟨fun i => p.coeff i, funext fun j => ?_⟩
    have e1 : p.eval (x j) = y j / x j ^ k :=
      Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ j)
    have e2 := Polynomial.sum_fin (fun i c => c * x j ^ i) (by simp) hd
    rw [Polynomial.eval_eq_sum, ← e2, eq_div_iff (pow_ne_zero _ (h0 j)), sum_mul] at e1
    rw [hL, ← e1]
    exact sum_congr rfl fun _ _ => by ring
  obtain ⟨u0, rfl⟩ := hs y
  have e : {u : Fin b → F // ∀ j, ∑ i, x j ^ (k + i.val) * u i = L u0 j} ≃ LinearMap.ker L :=
    (Equiv.subRight u0).subtypeEquiv fun u => by
      simp only [Equiv.subRight_apply, LinearMap.mem_ker, map_sub, sub_eq_zero, funext_iff, hL]
  have hr := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hs] at hr
  simp only [finrank_top, Module.finrank_fin_fun] at hr
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  congr 1; omega

variable [CharP F 2]
theorem zc_id : ∀ (zs r : List F) (A B C : ℕ → F), r.length = zs.length + 1 →
    mle r (A * B + C) + lin2 r zs (hraw r zs A B C)
      = mle [r.getD zs.length 0] (foldL zs A * foldL zs B + foldL zs C)
  | [], [r], A, B, C, _ => by simp [lin2, foldL]
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | z :: zs, r :: rs, A, B, C, h => by
      have ih := zc_id zs rs (fold z A) (fold z B) (fold z C) (by simpa using h)
      have e1 : fold r (A * B + C) = (lo A * lo B + lo C)
          + r • (lo A * df B + df A * lo B + df C) + r • (df A * df B) := by
        funext g; simp [fold_apply, lo, df]
        linear_combination (-r * (A (2*g) * B (2*g) + A (2*g) * B (2*g+1) + A (2*g+1) * B (2*g)))
          * two0 (F := F)
      have e2 : fold z A * fold z B + fold z C = (lo A * lo B + lo C)
          + z • (lo A * df B + df A * lo B + df C) + (z^2) • (df A * df B) := by
        funext g; simp [fold_apply, lo, df]; ring
      refine Eq.trans ?_ ih
      rw [lin2_cons, mle_cons, e1, e2, linR_apply]
      generalize lo A * lo B + lo C = T0
      simp only [hraw, List.tail_cons, List.headD_cons, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      generalize lo A * df B + df A * lo B + df C = T1
      simp only [map_add, map_smul, smul_eq_mul]
      linear_combination r * (mle rs T1 + mle rs (df A * df B)) * two0 (F := F)

theorem last_id (A B C : ℕ → F) (α β r z : F) :
    mle [r] (A * B + C) + linR r z (h4 A B C α β)
      = (mle [z] A + z * (z+1) * α) * (mle [z] B + z * (z+1) * β) + mle [z] C := by
  have e : ∀ (x : F) T, mle [x] T = T 0 + x * (T 0 + T 1) := fun _ _ => rfl
  simp [e, linR_apply, h4, Fin.sum_univ_four, df]
  linear_combination r * (2 * A 0 * B 0 + A 1 * B 1 + A 0 * B 1 + A 1 * B 0 + C 0 + C 1
    + 2 * A 0 * β + A 1 * β + 2 * α * B 0 + α * B 1 + 2 * α * β) * two0 (F := F)
end
end WardenIop
#print axioms WardenIop.r_sound
#print axioms WardenIop.zc_sound
#print axioms WardenIop.zc_id
#print axioms WardenIop.last_id
#print axioms WardenIop.top_count
