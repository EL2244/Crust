import Mathlib
open Polynomial Finset
open Classical

set_option linter.deprecated false
namespace MultiplierTest

/-- Counting, abstract form: a map that meets every proper subspace at most n - 1 times. -/
theorem count_aux {L V : Type*} [Field L] [Fintype L] [AddCommGroup V] [Module L V] [Module.Finite L V]
    (a : L → V) (n : ℕ) (ha : ∀ W : Submodule L V, W < ⊤ → (univ.filter (fun g => a g ∈ W)).card + 1 ≤ n) :
    ∀ (k : ℕ) (W : Submodule L V) (v : V), Module.finrank L W + k ≤ Module.finrank L V →
      (univ.filter (fun f : Fin k → L × L => (∑ t, (f t).1 • a (f t).2) - v ∈ W)).card
        ≤ (n * Fintype.card L) ^ k := by
  intro k
  induction k with
  | zero => intro W v _; exact (card_le_univ _).trans (by simp)
  | succ k ih =>
    intro W v hk
    have hW : W < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by omega)
    set q := Fintype.card L with hq
    have key : ∀ g : L, ((univ.filter (fun f : Fin (k+1) → L × L => (∑ t, (f t).1 • a (f t).2) - v ∈ W)).filter
        (fun f => (f 0).2 = g)).card ≤ (if a g ∈ W then q * (n * q) ^ k else 0) + (if a g ∈ W then 0 else (n * q) ^ k) := by
      intro g
      by_cases hg : a g ∈ W
      · simp only [hg, if_true, add_zero]
        refine le_trans (card_le_card_of_injOn (t := (univ : Finset L) ×ˢ (univ.filter (fun f : Fin k → L × L => (∑ t, (f t).1 • a (f t).2) - v ∈ W)))
          (fun f => ((f 0).1, Fin.tail f)) ?_ ?_) ?_
        · intro f hf
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_product, coe_univ, Set.mem_prod, Set.mem_univ] at hf ⊢
          obtain ⟨h1, h2⟩ := hf
          rw [Fin.sum_univ_succ, h2] at h1
          have := W.sub_mem h1 (W.smul_mem (f 0).1 hg)
          convert this using 1
          simp only [Fin.tail]; abel
        · intro f hf f' hf' h
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Prod.mk.injEq] at hf hf' h
          rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail f', h.2]
          congr 1
          exact Prod.ext h.1 (hf.2.trans hf'.2.symm)
        · rw [card_product, card_univ]
          exact Nat.mul_le_mul_left _ (ih W v (by omega))
      · simp only [hg, if_false, zero_add]
        have hr : Module.finrank L ↥(W ⊔ Submodule.span L {a g}) ≤ Module.finrank L W + 1 :=
          (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
            (Nat.add_le_add_left ((finrank_span_le_card ({a g} : Set V)).trans (by simp)) _)
        refine le_trans (card_le_card_of_injOn (t := univ.filter (fun f : Fin k → L × L => (∑ t, (f t).1 • a (f t).2) - v ∈ W ⊔ Submodule.span L {a g}))
          (fun f => Fin.tail f) ?_ ?_) (ih _ v (by omega))
        · intro f hf
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf ⊢
          obtain ⟨h1, h2⟩ := hf
          rw [Fin.sum_univ_succ, h2] at h1
          have := (W ⊔ Submodule.span L {a g}).sub_mem (Submodule.mem_sup_left h1)
            (Submodule.mem_sup_right (Submodule.smul_mem _ (f 0).1 (Submodule.mem_span_singleton_self (a g))))
          convert this using 1
          simp only [Fin.tail]; abel
        · intro f hf f' hf' h
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hf hf' h
          have hc : (f 0).1 = (f' 0).1 := by
            by_contra hne
            have h1 := hf.1; have h2 := hf'.1
            rw [Fin.sum_univ_succ, hf.2] at h1
            rw [Fin.sum_univ_succ, hf'.2] at h2
            have hs : ∑ t : Fin k, (f t.succ).1 • a (f t.succ).2 = ∑ t : Fin k, (f' t.succ).1 • a (f' t.succ).2 :=
              sum_congr rfl (fun t _ => by have := congrFun h t; simp only [Fin.tail] at this; rw [this])
            have h3 : ((f 0).1 - (f' 0).1) • a g ∈ W := by
              have := W.sub_mem h1 h2
              convert this using 1
              rw [hs, sub_smul]; abel
            exact hg ((W.smul_mem_iff (sub_ne_zero.mpr hne)).mp h3)
          rw [← Fin.cons_self_tail f, ← Fin.cons_self_tail f', h]
          congr 1
          exact Prod.ext hc (hf.2.trans hf'.2.symm)
    rw [card_eq_sum_card_fiberwise (f := fun f : Fin (k+1) → L × L => (f 0).2) (t := univ) (fun _ _ => mem_univ _)]
    refine (sum_le_sum (fun g _ => key g)).trans ?_
    rw [sum_add_distrib]
    have h1 : ∑ g : L, (if a g ∈ W then q * (n * q) ^ k else 0) = (univ.filter (fun g => a g ∈ W)).card * (q * (n * q) ^ k) := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    have h2 : ∑ g : L, (if a g ∈ W then 0 else (n * q) ^ k) ≤ q * (n * q) ^ k := by
      refine (sum_le_sum (g := fun _ => (n * q) ^ k) (fun g _ => by split_ifs <;> simp)).trans ?_
      rw [sum_const, card_univ, smul_eq_mul]
    have h3 := ha W hW
    rw [h1]
    calc _ ≤ ((univ.filter (fun g => a g ∈ W)).card + 1) * (q * (n * q) ^ k) := by rw [add_mul, one_mul]; exact Nat.add_le_add_left h2 _
      _ ≤ n * (q * (n * q) ^ k) := Nat.mul_le_mul_right _ h3
      _ = (n * q) ^ (k + 1) := by ring

/-- Counting: power coins on vectors that no nonzero functional kills. -/
theorem count {L κ : Type*} [Field L] [Fintype L] [Fintype κ] (r n : ℕ) (e : κ → ℕ) (he : Function.Injective e)
    (hn : ∀ k, e k < n) (h : κ → Fin (r+1) → L)
    (hs : ∀ φ : (Fin (r+1) → L) →ₗ[L] L, (∀ k, φ (h k) = 0) → φ = 0) (v : Fin (r+1) → L) :
    (univ.filter (fun f : Fin (r+1) → L × L => (∑ k, (∑ t, (f t).1 * (f t).2 ^ e k) • h k) = v)).card
      ≤ (n * Fintype.card L) ^ (r+1) := by
  have := count_aux (fun g : L => ∑ k, g ^ e k • h k) n ?_ (r+1) ⊥ v (by simp)
  · refine le_trans (le_of_eq ?_) this
    congr 1
    ext f
    simp only [mem_filter, mem_univ, true_and, Submodule.mem_bot, sub_eq_zero]
    have : (∑ k, (∑ t, (f t).1 * (f t).2 ^ e k) • h k) = ∑ t, (f t).1 • ∑ k, (f t).2 ^ e k • h k := by
      simp only [sum_smul, smul_sum, mul_smul]; exact sum_comm
    rw [this]
  · intro W hW
    obtain ⟨φ, hφ, hk⟩ := W.exists_le_ker_of_lt_top hW
    by_contra hc
    apply hφ
    apply hs
    intro k0
    have hp : (∑ k, monomial (e k) (φ (h k)) : L[X]) = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (univ.filter (fun g : L => (∑ k, g ^ e k • h k) ∈ W)) (fun g hg => ?_) ?_
      · have := hk (mem_filter.mp hg).2
        rw [LinearMap.mem_ker, map_sum] at this
        rw [eval_finsetSum, ← this]
        exact sum_congr rfl (fun k _ => by simp [mul_comm])
      · have : (∑ k, monomial (e k) (φ (h k)) : L[X]).natDegree ≤ n - 1 :=
          natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_monomial_le _).trans (by have := hn k; omega))
        have := hn k0
        omega
    have := congrArg (fun p => p.coeff (e k0)) hp
    simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rwa [sum_eq_single k0 (fun b _ hb => if_neg (fun hh => hb (he hh))) (by simp), if_pos rfl] at this

variable {P : Type*}

/-- Syndrome of a word on S. -/
noncomputable def sig {F : Type*} [Field F] (ξ : P → F) (S : Finset P) (w : P → F) : F :=
  ∑ p ∈ S, w p / ∏ p' ∈ S.erase p, (ξ p - ξ p')

/-- Syndromes, one way: if ξ is injective on S, deg R ≤ m and m + b + 2 ≤ |S|, the syndrome of ξ^b R on S is zero; so on d + 2 + 2r places a polynomial of degree at most d + r has r + 1 zero syndromes. -/
theorem sig_poly {F : Type*} [Field F] (ξ : P → F) (S : Finset P) (hS : Set.InjOn ξ S) (R : F[X]) (m b : ℕ)
    (hR : R.natDegree ≤ m) (hb : m + b + 2 ≤ S.card) : sig ξ S (fun p => ξ p ^ b * R.eval (ξ p)) = 0 := by
  have hd : (X ^ b * R).natDegree ≤ b + m := natDegree_mul_le.trans (Nat.add_le_add (by simp) hR)
  have h1 := Lagrange.coeff_eq_sum hS (P := X ^ b * R)
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega)))
  rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h1
  rw [sig, h1]
  exact sum_congr rfl (fun p _ => by simp)

/-- Syndromes, the other way. -/
theorem poly_of_sig {F : Type*} [Field F] (ξ : P → F) (S : Finset P) (hS : Set.InjOn ξ S) (w : P → F) (m r : ℕ)
    (hc : S.card = m + r + 2) (h : ∀ j ≤ r, sig ξ S (fun p => ξ p ^ j * w p) = 0) :
    ∃ G : F[X], G.natDegree ≤ m ∧ ∀ p ∈ S, w p = G.eval (ξ p) := by
  refine ⟨Lagrange.interpolate S ξ w, ?_, fun p hp => (Lagrange.eval_interpolate_at_node w hS hp).symm⟩
  set G := Lagrange.interpolate S ξ w with hG
  by_contra hm
  have hG0 : G ≠ 0 := fun h0 => hm (by simp [h0])
  have hlt : G.natDegree < S.card := (natDegree_lt_iff_degree_lt hG0).mpr (Lagrange.degree_interpolate_lt w hS)
  obtain ⟨j, hj⟩ : ∃ j, G.natDegree + j = S.card - 1 := ⟨S.card - 1 - G.natDegree, by omega⟩
  have hd : (X ^ j * G).natDegree ≤ j + G.natDegree := natDegree_mul_le.trans (Nat.add_le_add_right (by simp) _)
  have h1 := Lagrange.coeff_eq_sum hS (P := X ^ j * G)
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega)))
  rw [← hj, coeff_X_pow_mul, coeff_natDegree] at h1
  refine (leadingCoeff_ne_zero.mpr hG0) (h1.trans (Eq.trans ?_ (h j (by omega))))
  exact sum_congr rfl (fun p hp => by rw [eval_mul, eval_pow, eval_X, hG, Lagrange.eval_interpolate_at_node w hS hp])

/-- D c_i = F_i on A. -/
def Fits {F ι : Type*} [Field F] (ξ : P → F) (c : P → ι → F) (d r : ℕ) (A : Finset P) (D : F[X]) (G : ι → F[X]) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ r ∧ (∀ i, (G i).natDegree ≤ d + r) ∧ ∀ p ∈ A, ∀ i, D.eval (ξ p) * c p i = (G i).eval (ξ p)

def Flat {F ι : Type*} [Field F] (ξ : P → F) (c : P → ι → F) (d r : ℕ) (A : Finset P) : Prop :=
  ∃ D G, Fits ξ c d r A D G

/-- Uniqueness: two fits sharing more than d + 2r places give the same fractions. -/
theorem unique_frac {F ι : Type*} [Field F] (ξ : P → F) (c : P → ι → F) (d r : ℕ) (A A' T : Finset P)
    (D D' : F[X]) (G G' : ι → F[X]) (h : Fits ξ c d r A D G) (h' : Fits ξ c d r A' D' G')
    (hT : T ⊆ A) (hT' : T ⊆ A') (hi : Set.InjOn ξ T) (hc : d + 2 * r < T.card) (i : ι) : D' * G i = D * G' i := by
  have b1 : (D' * G i).natDegree ≤ d + 2 * r := natDegree_mul_le.trans (by have := h'.2.1; have := h.2.2.1 i; omega)
  have b2 : (D * G' i).natDegree ≤ d + 2 * r := natDegree_mul_le.trans (by have := h.2.1; have := h'.2.2.1 i; omega)
  refine eq_of_degrees_lt_of_eval_index_eq T hi (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega)))
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) (fun p hp => ?_)
  rw [eval_mul, eval_mul, ← h.2.2.2 p (hT hp) i, ← h'.2.2.2 p (hT' hp) i]; ring

/-- If all s-subsets are r-flat, so is the set. -/
theorem flat_of_subsets {F ι : Type*} [Field F] (ξ : P → F) (c : P → ι → F) (d r : ℕ) :
    ∀ (n : ℕ) (A : Finset P), Set.InjOn ξ A → A.card = d + 2 + 2 * r + n →
      (∀ S ⊆ A, S.card = d + 2 + 2 * r → Flat ξ c d r S) → Flat ξ c d r A := by
  intro n
  induction n with
  | zero => intro A _ hc h; exact h A subset_rfl hc
  | succ n ih =>
    intro A hi hc h
    obtain ⟨p, hp⟩ : A.Nonempty := card_pos.mp (by omega)
    have hB : A.erase p ⊆ A := erase_subset _ _
    have hBc : (A.erase p).card = d + 2 + 2 * r + n := by rw [card_erase_of_mem hp]; omega
    obtain ⟨D, G, hf⟩ := ih (A.erase p) (hi.mono hB) hBc (fun S hS => h S (hS.trans hB))
    have hO : ((A.erase p).filter (fun q => D.eval (ξ q) = 0)).card ≤ r := by
      by_contra hn
      refine hf.1 (eq_zero_of_degree_lt_of_eval_index_eq_zero ((A.erase p).filter (fun q => D.eval (ξ q) = 0))
        (hi.mono ((filter_subset _ _).trans hB)) ?_ (fun q hq => (mem_filter.mp hq).2))
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by have := hf.2.1; omega))
    obtain ⟨T, hOT, hTB, hTc⟩ := exists_subsuperset_card_eq (filter_subset (fun q => D.eval (ξ q) = 0) (A.erase p))
      (n := d + 1 + 2 * r) (by omega) (by omega)
    have hpT : p ∉ T := fun hh => notMem_erase p A (hTB hh)
    obtain ⟨D', G', hf'⟩ := h (insert p T) (insert_subset hp (hTB.trans hB)) (by rw [card_insert_of_notMem hpT]; omega)
    refine ⟨D', G', hf'.1, hf'.2.1, hf'.2.2.1, fun q hq i => ?_⟩
    by_cases hq1 : q ∈ insert p T
    · exact hf'.2.2.2 q hq1 i
    · have hqB : q ∈ A.erase p := mem_erase.mpr ⟨fun hh => hq1 (hh ▸ mem_insert_self _ _), hq⟩
      have hD : D.eval (ξ q) ≠ 0 := fun h0 => hq1 (mem_insert_of_mem (hOT (mem_filter.mpr ⟨hqB, h0⟩)))
      have hu := congrArg (eval (ξ q)) (unique_frac ξ c d r _ _ T D D' G G' hf hf' hTB (subset_insert _ _)
        (hi.mono (hTB.trans hB)) (by omega) i)
      rw [eval_mul, eval_mul, ← hf.2.2.2 q hqB i] at hu
      exact mul_left_cancel₀ hD (by linear_combination hu)

section Main
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype L] [Fintype ι]

/-- p passes for the response R under the coins f = (c_t, gam_t): R(xi_p) = cbar_p + sum_(i,j) psi_(e(i,j)) B_j(xi_p) c_(p,i). -/
def Passes (ξ : P → K) (c : P → ι → K) (cb : P → L) (r : ℕ) (B : Fin (r+1) → K[X]) (e : ι × Fin (r+1) → ℕ)
    (f : Fin (r+1) → L × L) (R : L[X]) (p : P) : Prop :=
  R.eval (algebraMap K L (ξ p)) = cb p +
    ∑ k : ι × Fin (r+1), (∑ t, (f t).1 * (f t).2 ^ e k) * algebraMap K L ((B k.2).eval (ξ p) * c p k.1)

omit [Fintype ι] in
/-- If the syndrome vectors do not span, S is r-flat. -/
theorem flat_of_not_span (ξ : P → K) (c : P → ι → K) (d r : ℕ) (B : Fin (r+1) → K[X])
    (hB : ∀ j ≤ r, (X ^ j : K[X]) ∈ Submodule.span K (Set.range B)) (S : Finset P) (hS : Set.InjOn ξ S)
    (hc : S.card = d + 2 + 2 * r)
    (hlt : Submodule.span K (Set.range (fun k : ι × Fin (r+1) => fun b : Fin (r+1) =>
      sig ξ S (fun p => ξ p ^ (b : ℕ) * ((B k.2).eval (ξ p) * c p k.1)))) < ⊤) : Flat ξ c d r S := by
  obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  set lam : Fin (r+1) → K := fun b => φ (fun j => if b = j then 1 else 0) with hlam
  set D : K[X] := ∑ b : Fin (r+1), monomial (b : ℕ) (lam b) with hD
  have hev : ∀ x, D.eval x = ∑ b : Fin (r+1), lam b * x ^ (b : ℕ) := fun x => by simp [hD, eval_finsetSum]
  have h0 : ∀ i, ∀ g ∈ Submodule.span K (Set.range B), sig ξ S (fun p => g.eval (ξ p) * (D.eval (ξ p) * c p i)) = 0 := by
    intro i g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      have := hk (Submodule.subset_span ⟨(i, j), rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at this
      rw [← this]
      simp only [sig, hev, smul_eq_mul, sum_mul, mul_sum, sum_div]
      rw [sum_comm]
      exact sum_congr rfl (fun b _ => sum_congr rfl (fun p _ => by rw [hlam]; ring))
    | zero => simp [sig]
    | add g g' _ _ h1 h2 =>
      simp only [sig, eval_add, add_mul, add_div, sum_add_distrib] at h1 h2 ⊢
      rw [h1, h2, add_zero]
    | smul a g _ h1 =>
      simp only [sig, eval_smul, smul_eq_mul, mul_assoc, mul_div_assoc, ← mul_sum] at h1 ⊢
      rw [h1, mul_zero]
  have h1 : ∀ i, ∃ G : K[X], G.natDegree ≤ d + r ∧ ∀ p ∈ S, D.eval (ξ p) * c p i = G.eval (ξ p) := fun i =>
    poly_of_sig ξ S hS _ (d + r) r (by omega) (fun j hj => by simpa using h0 i _ (hB j hj))
  choose G hG using h1
  refine ⟨D, G, fun hz => hφ ?_, natDegree_sum_le_of_forall_le _ _ (fun b _ => (natDegree_monomial_le _).trans (by omega)),
    fun i => (hG i).1, fun p hp i => (hG i).2 p hp⟩
  have hl : ∀ b, lam b = 0 := by
    intro b
    have := congrArg (fun p => p.coeff (b : ℕ)) hz
    simp only [hD, finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rwa [sum_eq_single b (fun b' _ hb => if_neg (fun hh => hb (Fin.ext hh))) (by simp), if_pos rfl] at this
  refine LinearMap.ext (fun x => ?_)
  rw [LinearMap.pi_apply_eq_sum_univ]
  exact sum_eq_zero (fun b _ => by have := hl b; rw [hlam] at this; simp only at this; rw [this, smul_zero])

/-- One s-set that is not r-flat passes for at most (n |L|)^(r+1) coins. -/
theorem one_set (ξ : P → K) (c : P → ι → K) (cb : P → L) (d r n : ℕ) (B : Fin (r+1) → K[X])
    (hB : ∀ j ≤ r, (X ^ j : K[X]) ∈ Submodule.span K (Set.range B)) (e : ι × Fin (r+1) → ℕ)
    (he : Function.Injective e) (hn : ∀ k, e k < n) (S : Finset P) (hS : Set.InjOn ξ S)
    (hc : S.card = d + 2 + 2 * r) (hf : ¬ Flat ξ c d r S) :
    (univ.filter (fun f : Fin (r+1) → L × L => ∃ R : L[X], R.natDegree ≤ d + r ∧ ∀ p ∈ S, Passes ξ c cb r B e f R p)).card
      ≤ (n * Fintype.card L) ^ (r+1) := by
  set h : ι × Fin (r+1) → Fin (r+1) → K := fun k b => sig ξ S (fun p => ξ p ^ (b : ℕ) * ((B k.2).eval (ξ p) * c p k.1)) with hh
  have hsp : Submodule.span K (Set.range h) = ⊤ := by
    by_contra hne
    exact hf (flat_of_not_span ξ c d r B hB S hS hc (lt_top_iff_ne_top.mpr hne))
  have hs : ∀ φ : (Fin (r+1) → L) →ₗ[L] L, (∀ k, φ (fun b => algebraMap K L (h k b)) = 0) → φ = 0 := by
    intro φ hk
    have h1 : ∀ x ∈ Submodule.span K (Set.range h), φ (fun b => algebraMap K L (x b)) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hk k
      | zero =>
        have : (fun b => algebraMap K L ((0 : Fin (r+1) → K) b)) = 0 := by ext b; simp
        rw [this, map_zero]
      | add x y _ _ h1 h2 =>
        have : (fun b => algebraMap K L ((x + y) b)) = (fun b => algebraMap K L (x b)) + (fun b => algebraMap K L (y b)) := by
          ext b; simp
        rw [this, map_add, h1, h2, add_zero]
      | smul a x _ h1 =>
        have : (fun b => algebraMap K L ((a • x) b)) = algebraMap K L a • (fun b => algebraMap K L (x b)) := by
          ext b; simp
        rw [this, map_smul, h1, smul_zero]
    refine LinearMap.ext (fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine sum_eq_zero (fun b _ => ?_)
    have := h1 (fun j => if b = j then 1 else 0) (by rw [hsp]; trivial)
    simp only [apply_ite (algebraMap K L), map_one, map_zero] at this
    rw [this, smul_zero]
  refine le_trans (card_le_card ?_) (count r n e he hn (fun k b => algebraMap K L (h k b)) hs
    (fun b => - sig (fun p => algebraMap K L (ξ p)) S (fun p => algebraMap K L (ξ p) ^ (b : ℕ) * cb p)))
  intro f hf
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  obtain ⟨R, hR, hp⟩ := hf
  funext b
  have hi : Set.InjOn (fun p => algebraMap K L (ξ p)) S := fun p hp q hq hh => hS hp hq ((algebraMap K L).injective hh)
  have h0 := sig_poly (fun p => algebraMap K L (ξ p)) S hi R (d + r) b hR (by omega)
  rw [eq_neg_iff_add_eq_zero, ← h0]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hh, sig, map_sum, map_div₀, map_prod, map_sub]
  simp only [mul_sum S]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl (fun p hpS => ?_)
  rw [hp p hpS, mul_add, add_div, add_comm, mul_sum, sum_div]
  congr 1
  exact sum_congr rfl (fun k _ => by rw [map_mul, map_pow]; ring)

/-- Extraction for lists: Dom is any finite set of columns, several may share a place; A takes one version a place. -/
theorem multiplier_extract_list (ξ : P → K) (c : P → ι → K) (cb : P → L) (d r n : ℕ) (B : Fin (r+1) → K[X])
    (hB : ∀ j ≤ r, (X ^ j : K[X]) ∈ Submodule.span K (Set.range B)) (e : ι × Fin (r+1) → ℕ)
    (he : Function.Injective e) (hn : ∀ k, e k < n) (Dom : Finset P) :
    (univ.filter (fun f : Fin (r+1) → L × L => ∃ R : L[X], R.natDegree ≤ d + r ∧ ∃ A ⊆ Dom, Set.InjOn ξ A ∧
      d + 2 + 2 * r ≤ A.card ∧ (∀ p ∈ A, Passes ξ c cb r B e f R p) ∧ ¬ Flat ξ c d r A)).card
      ≤ ((powersetCard (d + 2 + 2 * r) Dom).filter (fun S : Finset P => Set.InjOn ξ S)).card * (n * Fintype.card L) ^ (r+1) := by
  refine le_trans (card_le_card (t := ((powersetCard (d + 2 + 2 * r) Dom).filter (fun S : Finset P => Set.InjOn ξ S)).biUnion
    (fun S => univ.filter (fun f : Fin (r+1) → L × L => ¬ Flat ξ c d r S ∧ ∃ R : L[X], R.natDegree ≤ d + r ∧ ∀ p ∈ S, Passes ξ c cb r B e f R p))) ?_)
    (card_biUnion_le_card_mul _ _ _ ?_)
  · intro f hf
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard] at hf ⊢
    obtain ⟨R, hR, A, hA, hi, hc, hp, hn⟩ := hf
    by_contra hx
    refine hn (flat_of_subsets ξ c d r (A.card - (d + 2 + 2 * r)) A hi (by omega) (fun S hS hSc => ?_))
    by_contra hSf
    exact hx ⟨S, ⟨⟨hS.trans hA, hSc⟩, hi.mono hS⟩, hSf, R, hR, fun p hpS => hp p (hS hpS)⟩
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    by_cases hf : Flat ξ c d r S
    · simp [hf]
    · refine le_trans (card_le_card (fun f hf' => ?_)) (one_set ξ c cb d r n B hB e he hn S h2 (mem_powersetCard.mp h1).2 hf)
      simp only [mem_filter, mem_univ, true_and] at hf' ⊢
      exact hf'.2

end Main

/-- At most v versions a place on N places: at most C(N, s) v^s sets with one version a place. -/
theorem transversal_count {K : Type*} (ξ : P → K) (Dom : Finset P) (v s N : ℕ)
    (hv : ∀ x, (Dom.filter (fun p => ξ p = x)).card ≤ v) (hN : (Dom.image ξ).card ≤ N) :
    ((powersetCard s Dom).filter (fun S : Finset P => Set.InjOn ξ S)).card ≤ v ^ s * N.choose s := by
  have aux : ∀ T : Finset K, (Dom.powerset.filter (fun S : Finset P => Set.InjOn ξ S ∧ S.image ξ = T)).card ≤ v ^ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine le_trans (card_le_card (t := {∅}) (fun S hS => ?_)) (by simp)
      simpa using (mem_filter.mp hS).2.2
    | insert x T hx ih =>
      refine le_trans (card_le_card (t := ((Dom.filter (fun p => ξ p = x)) ×ˢ
        (Dom.powerset.filter (fun S : Finset P => Set.InjOn ξ S ∧ S.image ξ = T))).image (fun z => insert z.1 z.2)) (fun S hS => ?_)) ?_
      · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hS
        rw [mem_powerset] at h1
        obtain ⟨p, hp, hpx⟩ := mem_image.mp (h3 ▸ mem_insert_self x T : x ∈ S.image ξ)
        refine mem_image.mpr ⟨(p, S.erase p), mem_product.mpr ⟨mem_filter.mpr ⟨h1 hp, hpx⟩,
          mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans h1), h2.mono (erase_subset _ _), ?_⟩⟩, insert_erase hp⟩
        ext y
        constructor
        · intro hy
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
          obtain ⟨hq1, hq2⟩ := mem_erase.mp hq
          rcases mem_insert.mp (h3 ▸ mem_image_of_mem ξ hq2 : ξ q ∈ insert x T) with h | h
          · exact absurd (h2 hq2 hp (h.trans hpx.symm)) hq1
          · exact h
        · intro hy
          obtain ⟨q, hq, rfl⟩ := mem_image.mp (h3 ▸ mem_insert_of_mem hy : y ∈ S.image ξ)
          exact mem_image_of_mem ξ (mem_erase.mpr ⟨fun h => hx (by rw [← hpx, ← h]; exact hy), hq⟩)
      · refine card_image_le.trans ?_
        rw [card_product, card_insert_of_notMem hx, pow_succ, mul_comm]
        exact Nat.mul_le_mul ih (hv x)
  refine le_trans (card_le_mul_card_image_of_maps_to (f := fun S : Finset P => S.image ξ) (t := powersetCard s (Dom.image ξ)) ?_ (v ^ s) ?_) ?_
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    obtain ⟨h3, h4⟩ := mem_powersetCard.mp h1
    exact mem_powersetCard.mpr ⟨image_subset_image h3, by rw [card_image_of_injOn h2, h4]⟩
  · intro T hT
    rw [← (mem_powersetCard.mp hT).2]
    refine le_trans (card_le_card (fun S hS => ?_)) (aux T)
    obtain ⟨h1, h2⟩ := mem_filter.mp hS
    obtain ⟨h3, h4⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp h3).1, h4, h2⟩
  · rw [card_powersetCard]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hN)

/-- Lists: if all s-sets of U with one version a place are r-flat, any two of them carry the same fractions. -/
theorem list_unique {F ι : Type*} [Field F] (ξ : P → F) (c : P → ι → F) (d r : ℕ) (U : Finset P)
    (h : ∀ S ⊆ U, Set.InjOn ξ S → S.card = d + 2 + 2 * r → Flat ξ c d r S) (S' : Finset P) (hU' : S' ⊆ U)
    (hi' : Set.InjOn ξ S') (hc' : S'.card = d + 2 + 2 * r) (D' : F[X]) (G' : ι → F[X]) (hf' : Fits ξ c d r S' D' G') (i : ι) :
    ∀ (n : ℕ) (S : Finset P), (S' \ S).card = n → S ⊆ U → Set.InjOn ξ S → S.card = d + 2 + 2 * r →
      ∀ D G, Fits ξ c d r S D G → D' * G i = D * G' i := by
  intro n
  induction n with
  | zero =>
    intro S hn _ _ _ D G hf
    exact unique_frac ξ c d r S S' S' D D' G G' hf hf' (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)) subset_rfl hi' (by omega) i
  | succ n ih =>
    intro S hn hU hi hc D G hf
    obtain ⟨p', hp'⟩ : (S' \ S).Nonempty := card_pos.mp (by omega)
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp'
    obtain ⟨p, hpS, hpS', hpl⟩ : ∃ p ∈ S, p ∉ S' ∧ ∀ q ∈ S, q ≠ p → ξ q ≠ ξ p' := by
      by_cases hx : ∃ p ∈ S, ξ p = ξ p'
      · obtain ⟨p, hp, hpe⟩ := hx
        exact ⟨p, hp, fun hh => hp2 (hi' hh hp1 hpe ▸ hp), fun q hq hne he => hne (hi hq hp (he.trans hpe.symm))⟩
      · have : ¬ S ⊆ S' := fun hs => hp2 ((eq_of_subset_of_card_le hs (by omega)).symm ▸ hp1)
        obtain ⟨p, hp, hp'⟩ := not_subset.mp this
        exact ⟨p, hp, hp', fun q hq _ he => hx ⟨q, hq, he⟩⟩
    have hne : p' ∉ S.erase p := fun hh => hp2 (mem_of_mem_erase hh)
    have hce : (S.erase p).card = d + 1 + 2 * r := by rw [card_erase_of_mem hpS]; omega
    have hU2 : insert p' (S.erase p) ⊆ U := insert_subset (hU' hp1) ((erase_subset _ _).trans hU)
    have hc2 : (insert p' (S.erase p)).card = d + 2 + 2 * r := by rw [card_insert_of_notMem hne]; omega
    have hi2 : Set.InjOn ξ (insert p' (S.erase p) : Finset P) := by
      intro a ha b hb hab
      rcases mem_insert.mp (mem_coe.mp ha) with h1 | h1 <;> rcases mem_insert.mp (mem_coe.mp hb) with h2 | h2
      · rw [h1, h2]
      · exact absurd (hab.symm.trans (congrArg ξ h1)) (hpl b (mem_of_mem_erase h2) (ne_of_mem_erase h2))
      · exact absurd (hab.trans (congrArg ξ h2)) (hpl a (mem_of_mem_erase h1) (ne_of_mem_erase h1))
      · exact hi (mem_of_mem_erase h1) (mem_of_mem_erase h2) hab
    obtain ⟨D2, G2, hf2⟩ := h _ hU2 hi2 hc2
    have hd : S' \ insert p' (S.erase p) = (S' \ S).erase p' := by
      ext q
      simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]
      constructor
      · rintro ⟨a, b, e⟩; exact ⟨b, a, e (fun hh => hpS' (hh ▸ a))⟩
      · rintro ⟨a, b, e⟩; exact ⟨b, a, fun _ => e⟩
    have e1 := ih _ (by rw [hd, card_erase_of_mem hp']; omega) hU2 hi2 hc2 D2 G2 hf2
    have e2 := unique_frac ξ c d r S _ (S.erase p) D D2 G G2 hf hf2 (erase_subset _ _) (subset_insert _ _)
      (hi.mono (erase_subset _ _)) (by omega) i
    exact mul_left_cancel₀ hf2.1 (by linear_combination D' * e2 + D * e1)

/-- A monic family with deg B_j = j meets the hypothesis hB. -/
theorem monic_basis {K : Type*} [Field K] (r : ℕ) (B : Fin (r+1) → K[X]) (hm : ∀ j, (B j).Monic)
    (hd : ∀ j, (B j).natDegree = j) : ∀ j ≤ r, (X ^ j : K[X]) ∈ Submodule.span K (Set.range B) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h1 := (hm ⟨j, by omega⟩).as_sum
    rw [hd] at h1
    have h2 : (X ^ j : K[X]) = B ⟨j, by omega⟩ - ∑ i ∈ range j, C ((B ⟨j, by omega⟩).coeff i) * X ^ i :=
      eq_sub_of_add_eq h1.symm
    rw [h2]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.sum_mem _ (fun i hi => ?_))
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega))

/-- The exponent (r+1) i + j is injective and below (r+1) nc. -/
theorem expo (r nc : ℕ) : Function.Injective (fun k : Fin nc × Fin (r+1) => (r+1) * k.1.val + k.2.val) ∧
    ∀ k : Fin nc × Fin (r+1), (r+1) * k.1.val + k.2.val < (r+1) * nc := by
  constructor
  · intro a b h
    apply finProdFinEquiv.injective
    apply Fin.ext
    simp only [finProdFinEquiv_apply_val] at h ⊢
    omega
  · intro k
    have h1 := k.1.isLt; have h2 := k.2.isLt
    nlinarith [Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt h1)]

/-- Equal fractions have equal polynomial parts, so the extractor's reading is well defined. -/
theorem part_eq {K : Type*} [Field K] (D D' G G' : K[X]) (hD : D ≠ 0) (hD' : D' ≠ 0) (h : D' * G = D * G') :
    G / D = G' / D' := by
  have e1 := EuclideanDomain.div_add_mod G D
  have e2 := EuclideanDomain.div_add_mod G' D'
  have h1 : D * D' * (G / D - G' / D') = D * (G' % D') - D' * (G % D) := by linear_combination D' * e1 - D * e2 + h
  have h2 : (D * (G' % D') - D' * (G % D)).degree < (D * D').degree := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hD) (degree_mod_lt _ hD')
    · rw [mul_comm D D', degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hD') (degree_mod_lt _ hD)
  have h3 := eq_zero_of_dvd_of_degree_lt ⟨_, h1.symm⟩ h2
  rw [h3] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hD hD'))

/-- J step: a V of degree at most d that fits more than d + r places of a flat set is the sum of the polynomial parts. -/
theorem j_step {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] (ξ : P → K) (c : P → ι → K) (d r : ℕ)
    (A T : Finset P) (D : K[X]) (G : ι → K[X]) (hf : Fits ξ c d r A D G) (hT : T ⊆ A) (hi : Set.InjOn ξ T)
    (hc : d + r < T.card) (u : ι → L) (V : L[X]) (hV : V.natDegree ≤ d)
    (hp : ∀ p ∈ T, V.eval (algebraMap K L (ξ p)) = ∑ i, u i * algebraMap K L (c p i)) :
    V = ∑ i, C (u i) * (G i / D).map (algebraMap K L) := by
  set a := algebraMap K L with ha
  have hD : D.map a ≠ 0 := map_ne_zero hf.1
  have b1 : (D.map a * V).natDegree ≤ d + r := natDegree_mul_le.trans (by have := hf.2.1; rw [natDegree_map]; omega)
  have b2 : (∑ i, C (u i) * (G i).map a).natDegree ≤ d + r :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans (by rw [natDegree_map]; exact hf.2.2.1 i))
  have hid : D.map a * V = ∑ i, C (u i) * (G i).map a := by
    refine eq_of_degrees_lt_of_eval_index_eq (v := fun p => a (ξ p)) T (fun p hp q hq hh => hi hp hq (a.injective hh))
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega)))
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) (fun p hpT => ?_)
    rw [eval_mul, hp p hpT, eval_finsetSum, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [eval_mul, eval_C, eval_map_apply, eval_map_apply, ← hf.2.2.2 p (hT hpT) i, map_mul]; ring
  have h1 : D.map a * (V - ∑ i, C (u i) * (G i / D).map a) = ∑ i, C (u i) * (G i % D).map a := by
    rw [mul_sub, hid, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    have := congrArg (Polynomial.map a) (EuclideanDomain.div_add_mod (G i) D)
    rw [Polynomial.map_add, Polynomial.map_mul] at this
    rw [← this]; ring
  have h2 : (∑ i, C (u i) * (G i % D).map a).degree < (D.map a).degree := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hD))).mpr (fun i _ => ?_))
    rw [← smul_eq_C_mul]
    refine lt_of_le_of_lt (degree_smul_le _ _) ?_
    rw [degree_map, degree_map]
    exact degree_mod_lt _ hf.1
  rw [eq_zero_of_dvd_of_degree_lt ⟨_, h1.symm⟩ h2] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hD)

/-- The form used by the protocol: nc rows, exponents (r+1) i + j, monic B_j of degree j, at most v versions on each of at most N places (v = 1 is the case of one column a place). -/
theorem multiplier_test_rows {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype L] (nc d r v N : ℕ) (ξ : P → K)
    (c : P → Fin nc → K) (cb : P → L) (B : Fin (r+1) → K[X]) (hm : ∀ j, (B j).Monic) (hd : ∀ j, (B j).natDegree = j)
    (Dom : Finset P) (hv : ∀ x, (Dom.filter (fun p => ξ p = x)).card ≤ v) (hN : (Dom.image ξ).card ≤ N) :
    (univ.filter (fun f : Fin (r+1) → L × L => ∃ R : L[X], R.natDegree ≤ d + r ∧ ∃ A ⊆ Dom, Set.InjOn ξ A ∧
      d + 2 + 2 * r ≤ A.card ∧ (∀ p ∈ A, Passes ξ c cb r B (fun k => (r+1) * k.1.val + k.2.val) f R p) ∧ ¬ Flat ξ c d r A)).card
      ≤ v ^ (d + 2 + 2 * r) * N.choose (d + 2 + 2 * r) * ((r+1) * nc * Fintype.card L) ^ (r+1) :=
  (multiplier_extract_list ξ c cb d r _ B (monic_basis r B hm hd) _ (expo r nc).1 (expo r nc).2 Dom).trans
    (Nat.mul_le_mul_right _ (transversal_count ξ Dom v _ N hv hN))

/-- A set with one version a place extends to one that meets every place of U. -/
theorem extend {K : Type*} (ξ : P → K) (U T : Finset P) (hne : U.Nonempty) (hT : T ⊆ U) (hi : Set.InjOn ξ T) :
    ∃ A, T ⊆ A ∧ A ⊆ U ∧ Set.InjOn ξ A ∧ A.card = (U.image ξ).card := by
  have : Nonempty P := ⟨hne.choose⟩
  have h : ∀ x ∈ U.image ξ, ∃ p, p ∈ U ∧ ξ p = x ∧ ∀ q ∈ T, ξ q = x → p = q := by
    intro x hx
    by_cases hq : ∃ q ∈ T, ξ q = x
    · obtain ⟨q, hq, hqx⟩ := hq
      exact ⟨q, hT hq, hqx, fun q' hq' h' => hi hq hq' (hqx.trans h'.symm)⟩
    · obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
      exact ⟨p, hp, hpx, fun q' hq' h' => absurd ⟨q', hq', h'⟩ hq⟩
  choose! g hg using h
  refine ⟨(U.image ξ).image g, fun q hq => ?_, fun p hp => ?_, fun a ha b hb hab => ?_, card_image_of_injOn (fun x hx y hy hxy => ?_)⟩
  · have hx := mem_image_of_mem ξ (hT hq)
    exact mem_image.mpr ⟨_, hx, (hg _ hx).2.2 q hq rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact (hg x hx).1
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    rw [(hg x hx).2.1, (hg y hy).2.1] at hab
    rw [hab]
  · rw [← (hg x hx).2.1, ← (hg y hy).2.1, hxy]

/-- Completeness of round 1: the honest R has degree at most d + r and every position passes. -/
theorem complete {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] (ξ : P → K) (d r : ℕ)
    (B : Fin (r+1) → K[X]) (hd : ∀ j, (B j).natDegree ≤ r) (e : ι × Fin (r+1) → ℕ) (f : Fin (r+1) → L × L)
    (Q : ι → K[X]) (hQ : ∀ i, (Q i).natDegree ≤ d) (Λ : L[X]) (hΛ : Λ.natDegree ≤ d + r) :
    ∃ R : L[X], R.natDegree ≤ d + r ∧ ∀ p, Passes ξ (fun p i => (Q i).eval (ξ p))
      (fun p => Λ.eval (algebraMap K L (ξ p))) r B e f R p := by
  refine ⟨Λ + ∑ k : ι × Fin (r+1), C (∑ t, (f t).1 * (f t).2 ^ e k) * (B k.2 * Q k.1).map (algebraMap K L), ?_, fun p => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le hΛ (natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_C_mul_le _ _).trans ?_)))
    rw [natDegree_map]
    exact natDegree_mul_le.trans (by have := hd k.2; have := hQ k.1; omega)
  · rw [Passes, eval_add, eval_finsetSum]
    congr 1
    exact sum_congr rfl (fun k _ => by rw [eval_mul, eval_C, eval_map_apply, eval_mul])

end MultiplierTest
#print axioms MultiplierTest.count
#print axioms MultiplierTest.sig_poly
#print axioms MultiplierTest.poly_of_sig
#print axioms MultiplierTest.unique_frac
#print axioms MultiplierTest.flat_of_subsets
#print axioms MultiplierTest.flat_of_not_span
#print axioms MultiplierTest.one_set
#print axioms MultiplierTest.multiplier_extract_list
#print axioms MultiplierTest.transversal_count
#print axioms MultiplierTest.list_unique
#print axioms MultiplierTest.part_eq
#print axioms MultiplierTest.j_step
#print axioms MultiplierTest.multiplier_test_rows
#print axioms MultiplierTest.complete
