import AndGates.Background.RandomLinearMaps
import AndGates.Circuits.Counting

/-!
# The key (Lemma 4.2)

Each of the `s` bits of the key is a sum of `r` products of random linear forms. When `r s` is a little more than `n`, the
bilinear map of this quadratic key vanishes on no pair of large subspaces (`exists_nondegenerate`). This forces the key
to spread every large affine subspace thinly (`Nondegenerate.spread`).
-/

noncomputable section

namespace AndGates.Tight

open Complexity Module

variable {n s r h k R : ℕ}

/-- The map `H` spreads out every affine subspace of dimension at least `k`: two independent uniform points of the
subspace have the same value with probability at most `ε`. -/
def Spread (k : ℕ) (ε : ℝ) (H : Vec n → Vec s) : Prop :=
  ∀ (x : Vec n) (U : Submodule 𝔽₂ (Vec n)), k ≤ finrank 𝔽₂ U → ((unif (U × U)).pr fun u => H (x + u.1) = H (x + u.2)) ≤ ε

/-- The bilinear map `B` does not vanish on `T × T'` for any two subspaces of dimension `h` that meet only in zero. The
vectors `v` are a basis of `T` followed by a basis of `T'`. -/
def Nondegenerate (h : ℕ) (B : Vec n → Vec n →ₗ[𝔽₂] Vec s) : Prop :=
  ∀ v : Fin h ⊕ Fin h → Vec n, LinearIndependent 𝔽₂ v → ¬∀ a b, B (v (.inl a)) (v (.inr b)) = 0

/-! ## Random products of linear forms -/

/-- The `2 r` linear forms behind one bit of the key. -/
abbrev Forms (n r : ℕ) : Type := Vec n →ₗ[𝔽₂] (Fin r ⊕ Fin r → 𝔽₂)

/-- The key `H`: each bit multiplies its forms in pairs and adds up the products. -/
def key (A : Fin s → Forms n r) (x : Vec n) : Vec s := fun i => ∑ t, A i x (.inl t) * A i x (.inr t)

/-- The bilinear map `B` of the key. -/
def polar (A : Fin s → Forms n r) (a : Vec n) : Vec n →ₗ[𝔽₂] Vec s :=
  F2.linearMap <| .mk' (fun x i => A i a ⬝ᵥ A i x ∘ Sum.swap) fun x y => funext fun i => by
    rw [map_add]
    exact dotProduct_add ..

theorem key_add (A : Fin s → Forms n r) (x a : Vec n) : key A (x + a) = key A x + (polar A a x + key A a) := by
  funext i
  simp only [key, polar, F2.linearMap_apply, AddMonoidHom.mk'_apply, Pi.add_apply, map_add, dotProduct,
    Fintype.sum_sum_type, Function.comp, Sum.swap_inl, Sum.swap_inr, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem hasAnds_key (A : Fin s → Forms n r) : HasAnds (key A) (s * r) := by
  have form (i t) : HasAnds (A i · t) 0 := (HasAnds.linear (A i)).map (LinearMap.proj t)
  simpa using HasAnds.pi (f := key A) fun i => .sum Finset.univ fun t _ => (form i (.inl t)).mul (form i (.inr t))

/-- One bit of `B` rarely vanishes on given subspaces `T` and `T'`. If it does, then the forms send `T` into some subspace
`W`, and `T'` into the orthogonal complement of `W`. -/
theorem pr_bit_vanishes {v : Fin h ⊕ Fin h → Vec n} (hv : LinearIndependent 𝔽₂ v) :
    ((unif (Forms n r)).pr fun φ => ∀ a b, φ (v (.inl a)) ⬝ᵥ φ (v (.inr b)) ∘ Sum.swap = 0) ≤
      2 ^ (2 * r) ^ 2 / 2 ^ (2 * r * h) := by
  let Y := Fin r ⊕ Fin r → 𝔽₂
  have dim : finrank 𝔽₂ Y = 2 * r := by simp [Y, two_mul]
  let lands (W : Submodule 𝔽₂ Y) : Fin h ⊕ Fin h → Y → Prop :=
    Sum.elim (fun _ y => y ∈ W) fun _ y => y ∘ Sum.swap ∈ W.perp
  have each (W) : ((unif (Forms n r)).pr fun φ => ∀ i, lands W i (φ (v i))) = 1 / 2 ^ (2 * r * h) := by
    have swap : law (fun y : Y => y ∘ Sum.swap) = unif Y :=
      law_bijective (Function.Involutive.bijective fun y => funext fun i => by simp)
    have total : (2 : ℝ) ^ finrank 𝔽₂ W * 2 ^ finrank 𝔽₂ W.perp = 2 ^ (2 * r) := by
      rw [← pow_add, W.finrank_add_finrank_perp, Fintype.card_sum, Fintype.card_fin, two_mul]
    rw [pr_forall_linearMap hv, Fintype.prod_sum_type]
    simp only [lands, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pr_unif_comp swap (· ∈ W.perp), pr_mem_submodule, pr_mem_submodule, dim, ← mul_pow, div_mul_div_comm, total,
      div_mul_eq_div_div, div_self (by positivity), div_pow, one_pow, ← pow_mul]
  calc _ ≤ (unif (Forms n r)).pr fun φ => ∃ W, ∀ i, lands W i (φ (v i)) :=
        Law.pr_mono _ fun φ zero => ⟨.span 𝔽₂ (Set.range fun a => φ (v (.inl a))), Sum.forall.2
          ⟨fun a => Submodule.subset_span ⟨a, rfl⟩, fun b => Submodule.mem_perp_span.2 (Set.forall_mem_range.2 (zero · b))⟩⟩
    _ ≤ Nat.card (Submodule 𝔽₂ Y) * (1 / 2 ^ (2 * r * h)) := union_bound _ fun W => (each W).le
    _ ≤ _ := by
      rw [mul_one_div]
      gcongr
      exact_mod_cast dim ▸ card_subspaces_le (X := Y)

/-- A union bound over all `T` and `T'` gives forms whose bilinear map vanishes on none of them. -/
theorem exists_nondegenerate (enough : n * h + 2 * r ^ 2 * s < r * s * h) :
    ∃ A : Fin s → Forms n r, Nondegenerate h (polar A) := by
  have few : Nat.card {v : Fin h ⊕ Fin h → Vec n // LinearIndependent 𝔽₂ v} ≤ 2 ^ (n * (h + h)) :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (by simp [pow_mul])
  have rare (v : {v : Fin h ⊕ Fin h → Vec n // LinearIndependent 𝔽₂ v}) :
      ((unif (Fin s → Forms n r)).pr fun A => ∀ a b, polar A (v.1 (.inl a)) (v.1 (.inr b)) = 0) ≤
        2 ^ ((2 * r) ^ 2 * s) / 2 ^ (2 * r * h * s) := by
    rw [pow_mul _ _ s, pow_mul _ _ s, ← div_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (Law.pr_nonneg ..) (pr_bit_vanishes v.2) s)
    refine le_trans ?_ ((pr_unif_forall (ι := Fin s) _).trans (by rw [Fintype.card_fin])).le
    exact Law.pr_mono _ fun A zero i a b => congrFun (zero a b) i
  obtain ⟨A, hA⟩ := avoid_all _ (mul_two_pow_lt few (by linarith)) rare
  exact ⟨A, fun v hv => hA ⟨v, hv⟩⟩

/-! ## A nondegenerate key spreads out subspaces -/

variable {B : Vec n → Vec n →ₗ[𝔽₂] Vec s}

/-- The common kernel in `U` of `h` linear maps, each of rank at most `R` on `U`, has codimension at most `h R`. -/
private theorem exists_common_kernel (U : Submodule 𝔽₂ (Vec n)) (φ : Fin h → Vec n →ₗ[𝔽₂] Vec s)
    (low : ∀ i, finrank 𝔽₂ (U.map (φ i)) ≤ R) :
    ∃ K ≤ U, finrank 𝔽₂ U ≤ finrank 𝔽₂ K + h * R ∧ ∀ i, ∀ x ∈ K, φ i x = 0 := by
  induction h with
  | zero => exact ⟨U, le_rfl, by omega, nofun⟩
  | succ h ih =>
    obtain ⟨K, le, dim, zero⟩ := ih (φ ·.succ) (low ·.succ)
    have := K.finrank_map_add_finrank_inf_ker (φ 0)
    have := (Submodule.finrank_mono (Submodule.map_mono le)).trans (low 0)
    exact ⟨K ⊓ LinearMap.ker (φ 0), inf_le_left.trans le, by rw [Nat.succ_mul]; omega,
      Fin.cases (fun x hx => hx.2) fun i x hx => zero i x hx.1⟩

/-- Call `a` *weak* if `B(a, ·)` has rank less than `R` on `U`. The weak vectors span fewer than `h` dimensions.
Otherwise `h` of them would span a subspace `T`, and their common kernel would have room for `T'`. -/
theorem Nondegenerate.few_weak (hB : Nondegenerate h B) {U : Submodule 𝔽₂ (Vec n)} (large : 2 * h + h * R ≤ finrank 𝔽₂ U) :
    finrank 𝔽₂ (Submodule.span 𝔽₂ {a : U | finrank 𝔽₂ (U.map (B a)) < R}) < h := by
  by_contra! many
  obtain ⟨weak, independent⟩ := exists_linearIndependent_comp_of_le_finrank (K := 𝔽₂) (d := h)
    (Subtype.val : {a : U | finrank 𝔽₂ (U.map (B a)) < R} → U) (by rwa [Subtype.range_val])
  have hv : LinearIndependent 𝔽₂ fun i => ((weak i).1 : Vec n) := independent.map' U.subtype U.ker_subtype
  obtain ⟨K, -, dim, zero⟩ := exists_common_kernel U (fun i => B (weak i).1) fun i => le_of_lt (weak i).2
  let T := Submodule.span 𝔽₂ (Set.range fun i => ((weak i).1 : Vec n))
  obtain ⟨C, inside, disjoint, sum⟩ := Submodule.exists_disjoint_sup_eq (inf_le_right : T ⊓ K ≤ K)
  have room : h ≤ finrank 𝔽₂ C := by
    have total := (T ⊓ K).finrank_sup_add_finrank_inf_eq C
    have := (Submodule.finrank_mono (inf_le_left : T ⊓ K ≤ T)).trans_eq (finrank_span_eq_card hv)
    rw [sum] at total
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨T', -, le, dim'⟩ := Submodule.exists_between_finrank_eq (bot_le : ⊥ ≤ C) (by simp) room
  obtain ⟨v', hv', rfl⟩ := T'.exists_linearIndependent_span_eq dim'
  refine hB _ (hv.sum_type hv' (Submodule.disjoint_def.2 fun x hx hx' => ?_))
    fun a b => zero a _ (inside (le (Submodule.subset_span ⟨b, rfl⟩)))
  exact Submodule.disjoint_def.1 disjoint x ⟨hx, inside (le hx')⟩ (le hx')

/-- Two random points rarely have the same key. Their difference `a` is rarely weak, and if it is not, then equal keys
impose `R` independent linear equations on the first point. -/
theorem Nondegenerate.spread (hB : Nondegenerate h B) {H : Vec n → Vec s}
    (quadratic : ∀ x a, H (x + a) = H x + (B a x + H a)) (large : 2 * h + h * R ≤ k) : Spread k (2 / 2 ^ R) H := by
  intro x U dim
  have few := hB.few_weak (large.trans dim)
  set weak := Submodule.span 𝔽₂ {a : U | finrank 𝔽₂ (U.map (B a)) < R}
  have rarely_weak : (unif U).pr (· ∈ weak) ≤ 1 / 2 ^ R := by
    have : R ≤ h * R := Nat.le_mul_of_pos_left R (by omega)
    rw [pr_mem_submodule, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have otherwise (a : U) (ha : a ∉ weak) : ((unif U).pr fun u => H (x + u) = H (x + u + a)) ≤ 1 / 2 ^ R := by
    have rank : R ≤ finrank 𝔽₂ (U.map (B a)) := not_lt.1 fun lt => ha (Submodule.subset_span lt)
    refine (Law.pr_mono _ fun u same => ?_).trans ((pr_linear_eq_le (B a ∘ₗ U.subtype) (-(B a x + H a))).trans ?_)
    · rw [quadratic (x + u), left_eq_add, map_add, add_right_comm] at same
      exact eq_neg_of_add_eq_zero_right same
    · rw [card_submodule, LinearMap.range_comp, U.range_subtype, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
      exact one_le_two
  calc _ = (unif U).ex fun u => (unif U).pr fun a => H (x + u) = H (x + u + a) := by
        rw [pr_unif_prod]
        exact Law.ex_congr _ fun u => by simp [← pr_unif_comp (law_add_left u) fun u' => H (x + u) = H (x + u'), add_assoc]
    _ = (unif U).ex fun a => (unif U).pr fun u => H (x + u) = H (x + u + a) := Law.ex_comm ..
    _ ≤ 1 / 2 ^ R + (unif U).pr (· ∈ weak) := Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one ..) otherwise
    _ ≤ _ := by linear_combination rarely_weak

/-- **Lemma 4.2**, for general parameters. Some key of `s` bits takes `s r` gates and spreads out every affine subspace of
dimension `k`. -/
theorem exists_key (enough : n * h + 2 * r ^ 2 * s < r * s * h) (large : 2 * h + h * R ≤ k) :
    ∃ H : Vec n → Vec s, HasAnds H (s * r) ∧ Spread k (2 / 2 ^ R) H := by
  obtain ⟨A, hA⟩ := exists_nondegenerate enough
  exact ⟨key A, hasAnds_key A, hA.spread (key_add A) large⟩

end AndGates.Tight
