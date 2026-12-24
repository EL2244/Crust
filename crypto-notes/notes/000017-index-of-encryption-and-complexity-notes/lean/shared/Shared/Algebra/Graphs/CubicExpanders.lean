import Shared.Algebra.Graphs.Expanders

/-! # Simple cubic expanders

Each vertex of an expander is replaced by a cycle, over which its edges are spread. A function that changes little along
the new edges is nearly constant on each cycle, so the Poincaré inequality of the old graph applies. -/

noncomputable section

open Finset Equiv

namespace Multigraph
variable {V W E F : Type*}

/-- The same graph with its vertices and edges renamed. -/
def reindex (G : Multigraph V E) (v : V ≃ W) (e : F ≃ E) : Multigraph W F := ⟨fun f => v (G.tail (e f)), fun f => v (G.head (e f))⟩

theorem IsSimple.reindex {G : Multigraph V E} (h : G.IsSimple) (v : V ≃ W) (e : F ≃ E) : (G.reindex v e).IsSimple :=
  ⟨fun _ => v.injective.ne (h.1 _), fun _ _ eq => e.injective (h.2 (Sym2.map.injective v.injective eq))⟩

theorem IsRegularOfDegree.reindex [Fintype E] [Fintype F] {G : Multigraph V E} {d : ℕ} (h : G.IsRegularOfDegree d) (v : V ≃ W)
    (e : F ≃ E) : (G.reindex v e).IsRegularOfDegree d := fun w => by
  classical
  rw [← h (v.symm w), degree_eq, degree_eq]
  congr 1 <;> refine card_equiv e fun f => ?_ <;> simp only [mem_filter, mem_univ, true_and] <;> exact v.eq_symm_apply.symm

theorem HasSpectralGap.reindex [Fintype V] [Fintype W] [Fintype E] [Fintype F] {G : Multigraph V E} {γ : ℝ}
    (h : G.HasSpectralGap γ) (v : V ≃ W) (e : F ≃ E) : (G.reindex v e).HasSpectralGap γ := fun x hx => by
  have := h (fun a => x (v a)) (by rwa [v.sum_comp])
  rw [← e.sum_comp] at this
  rw [dotProduct, ← v.sum_comp]
  exact this

variable {d : ℕ}

/-- Three permutations of `ZMod d × V`. In the bipartite graph that they define, the first two form a cycle for each
vertex of `V`, and the third carries the edges of `π`. -/
def cubicFamily (π : ZMod d → Perm V) (j : Fin 3) : Perm (ZMod d × V) :=
  prodShear (Equiv.addRight (j.val : ZMod d)) fun i => if j = 2 then π i else 1

theorem isSimple_cubicFamily (hd : 3 ≤ d) (π : ZMod d → Perm V) : (bipartiteOfPerms (cubicFamily π)).IsSimple := by
  refine ⟨fun _ => Sum.inl_ne_inr, fun ⟨j, p⟩ ⟨k, q⟩ h => ?_⟩
  obtain ⟨rfl, h⟩ : p = q ∧ cubicFamily π j p = cubicFamily π k q := by simpa [ends, bipartiteOfPerms] using h
  have := congrArg ZMod.val (add_left_cancel (show p.1 + j.val = p.1 + k.val from congrArg Prod.fst h))
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [Fin.ext this]

theorem hasSpectralGap_cubicFamily [Fintype V] [NeZero d] {π : ZMod d → Perm V} (h : IsExpandingFamily π (1 / 2)) :
    (bipartiteOfPerms (cubicFamily π)).HasSpectralGap (100 * d * 10 ^ d)⁻¹ := fun x hx => by
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  -- `N` is the squared distance between functions on `V`, and `a i` and `b i` are the layers of `x`.
  obtain ⟨N, hN⟩ : ∃ N : (V → ℝ) → (V → ℝ) → ℝ, ∀ f g, N f g = ∑ v, (f v - g v) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have comm (f g) : N f g = N g f := by rw [hN, hN]; exact sum_congr rfl fun _ _ => by ring
  have triangle (f g k) : N f k ≤ 2 * N f g + 2 * N g k := by
    simp only [hN, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun v _ => by linarith [sq_nonneg (f v + k v - 2 * g v)]
  let a (i : ZMod d) (v : V) := x (.inl (i, v))
  let b (i : ZMod d) (v : V) := x (.inr (i, v))
  generalize hD : ∑ e, (x ((bipartiteOfPerms (cubicFamily π)).tail e) - x ((bipartiteOfPerms (cubicFamily π)).head e)) ^ 2 = D
  have D₀ : 0 ≤ D := hD ▸ sum_nonneg fun _ _ => sq_nonneg _
  have layer (j i) : N (a i) (fun v => x (.inr (cubicFamily π j (i, v)))) ≤ D := by
    rw [← hD, hN]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ.map ⟨fun v : V => (j, i, v), fun _ _ => by simp⟩)) fun _ _ _ => sq_nonneg _)
    rw [sum_map]; rfl
  have l₀ (i) : N (a i) (b i) ≤ D := by simpa [cubicFamily, prodShear] using layer 0 i
  have l₁ (i) : N (a i) (b (i + 1)) ≤ D := by simpa [cubicFamily, prodShear] using layer 1 i
  have l₂ (i) : N (a i) (fun v => b (i + 2) (π i v)) ≤ D := by simpa [cubicFamily, prodShear] using layer 2 i
  have one_le (k : ℕ) : D ≤ 10 ^ k * D := le_mul_of_one_le_left D₀ (one_le_pow₀ (by norm_num))
  have around (k : ℕ) : N (b k) (b 0) ≤ 10 ^ k * D := by
    induction k with
    | zero => simpa [hN]
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [triangle (b (k + 1)) (b k) (b 0), triangle (b (k + 1)) (a k) (b k), l₀ k, l₁ k, comm (a k) (b (k + 1)), one_le k]
  have hb (i) : N (b i) (b 0) ≤ 10 ^ d * D := by
    simpa using (around i.val).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.val_lt.le) D₀)
  have ha (i) : N (a i) (b 0) ≤ 4 * (10 ^ d * D) := by linarith [triangle (a i) (b i) (b 0), hb i, l₀ i, one_le d]
  have edge (i) : N (b 0) (fun v => b 0 (π i v)) ≤ 22 * (10 ^ d * D) := by
    have : N (fun v => b (i + 2) (π i v)) (fun v => b 0 (π i v)) = N (b (i + 2)) (b 0) := by
      rw [hN, hN]; exact Equiv.sum_comp (π i) fun v => (b (i + 2) v - b 0 v) ^ 2
    linarith [triangle (b 0) (fun v => b (i + 2) (π i v)) (fun v => b 0 (π i v)), triangle (b 0) (a i) fun v => b (i + 2) (π i v),
      comm (b 0) (a i), ha i, hb (i + 2), l₂ i, one_le d]
  obtain ⟨m, hm⟩ := h.exists_sum_sq_sub_le (by norm_num) (b 0)
  replace hm := hm.trans (sum_le_sum fun i _ => (hN _ _).ge.trans (edge i))
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← hN (b 0) fun _ => m] at hm
  replace hm : N (b 0) (fun _ => m) ≤ 22 * (10 ^ d * D) := le_of_mul_le_mul_left (by linarith) hd
  have total : ∑ p, (x p - m) ^ 2 ≤ ∑ _i : ZMod d, 100 * (10 ^ d * D) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← hN (a i) fun _ => m, ← hN (b i) fun _ => m]
    linarith [triangle (a i) (b 0) fun _ => m, triangle (b i) (b 0) fun _ => m, ha i, hb i, one_le d]
  rw [Fintype.sum_sq_sub_const, hx, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at total
  have : 0 ≤ Fintype.card (ZMod d × V ⊕ ZMod d × V) * m ^ 2 := by positivity
  rw [inv_mul_le_iff₀ (by positivity)]
  simp only [dotProduct, ← pow_two]
  linarith

/-- There are simple cubic graphs with constant spectral gap, and hence constant edge expansion, on every multiple of some
fixed number of vertices. -/
theorem exists_cubic_expanders : ∃ c > 0, ∃ γ > 0, ∀ n : ℕ, ∃ G : Multigraph (Fin (2 * (c * n))) (Fin (3 * (c * n))),
    G.IsSimple ∧ G.IsRegularOfDegree 3 ∧ G.HasSpectralGap γ ∧ G.IsEdgeExpander (γ / 2) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) (show (2499 / 2500 : ℝ) < 1 by norm_num)
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card (Fin (k + 1) → (Fin 4 ⊕ Fin 4) ⊕ Fin 3) := ⟨_, rfl⟩
  have three : 3 ≤ d := by have := Nat.one_le_pow k 11 (by omega); simp [hd, pow_succ]; omega
  have : NeZero d := ⟨by omega⟩
  refine ⟨d, by omega, (100 * d * 10 ^ d)⁻¹, by positivity, fun n => ?_⟩
  obtain ⟨π, hπ⟩ : ∃ π : ZMod d → Perm (Fin n), IsExpandingFamily π (1 / 2) := by
    obtain _ | n := n
    · exact ⟨fun _ => 1, fun x _ => by simp⟩
    refine ⟨_, (((Margulis.isExpandingFamily_cyclicFamily (n + 1)).words (k + 1)).mono (by positivity) ?_).congr
      (Fintype.equivOfCardEq ((ZMod.card d).trans hd)) (Fintype.equivOfCardEq (by simp))⟩
    rw [pow_succ]; linarith
  let v : ZMod d × Fin n ⊕ ZMod d × Fin n ≃ Fin (2 * (d * n)) := Fintype.equivOfCardEq (by simp [two_mul])
  let e : Fin (3 * (d * n)) ≃ Fin 3 × ZMod d × Fin n := Fintype.equivOfCardEq (by simp)
  have gap := (hasSpectralGap_cubicFamily hπ).reindex v e
  exact ⟨_, (isSimple_cubicFamily three π).reindex v e, (bipartiteOfPerms_regular _).reindex v e, gap, gap.isEdgeExpander⟩

end Multigraph
