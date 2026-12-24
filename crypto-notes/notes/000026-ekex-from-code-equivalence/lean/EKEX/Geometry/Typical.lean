import EKEX.Geometry.Containment

/-! # A typical code has no short parity checks and no automorphisms

If a permutation other than the identity kept the code, then six random codewords would bring six more with them for free.
But a random code pays for each given vector, and twelve are too many even after a sum over all permutations. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {h w : ℕ} {X S : Code p I} {π : Equiv.Perm I}

/-- Any `w` coordinates are independent: the dual distance exceeds `w`. -/
def Independent (w : ℕ) (X : Code p I) : Prop := ∀ B : Finset I, #B ≤ w → Detects X (space p B)

theorem pr_not_independent (even : 2 * h ≤ Fintype.card I) (short : Fintype.card I ≤ 2 ^ 14) (large : 4 * w + 65 ≤ h) :
    ((randomCode p I h).pr fun X => ¬Independent w X) ≤ tiny := by
  have q := p_large (p := p)
  refine ((Law.pr_mono _ (E' := fun X => ∃ B ∈ powersetCard w univ, ¬Detects X (space p B)) fun X n => ?_).trans
    (Law.pr_exists_mem_le_card_mul _ _ (p := 1.05 * (p ^ w / p ^ h)) fun B m => ?_)).trans ?_
  · simp only [Independent, not_forall] at n
    obtain ⟨A, le, n⟩ := n
    obtain ⟨B, sub, -, e⟩ := exists_subsuperset_card_eq (subset_univ A) le (by rw [card_univ]; omega)
    exact ⟨B, mem_powersetCard.2 ⟨subset_univ B, e⟩, fun d => n (d.mono (space_mono sub))⟩
  · simpa only [dim_space, (mem_powersetCard.1 m).2] using pr_not_detects even (by omega) (space p B)
  have sets : #(powersetCard w (univ : Finset I)) ≤ (p ^ 3) ^ w := by
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (short.trans
      (le_trans (by norm_num) (Nat.pow_le_pow_left Modulus.large 3))) w)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 sets) (by positivity)).trans ?_
  rw [← pow_mul, Nat.cast_pow, mul_left_comm, ← mul_div_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left (p_pow_div_le (k := 65) (by omega)) (by norm_num)).trans (by unfold tiny negligible; norm_num)

/-- The map `c ↦ c ∘ π - α • c`. -/
def twist (π : Equiv.Perm I) (α : ZMod p) : (I → ZMod p) →ₗ[ZMod p] I → ZMod p := LinearMap.funLeft _ _ π - α • LinearMap.id

/-- An automorphism is far from a scalar: it moves many coordinates, and these are independent. -/
theorem le_dim_twist (o : X ≤ X.dual) (ind : Independent 60 X) (keeps : ∀ c ∈ X, c ∘ π ∈ X) (ne : π ≠ 1) (α : ZMod p) :
    13 ≤ dim (X.map (twist π α)) := by
  classical
  have word (B : Finset I) (le : #B ≤ 60) (j : I) : ∃ c ∈ X, ∀ i ∈ B, c i = if i = j then 1 else 0 :=
    (forall_exists_agree_iff X B).2 (fun x m k => detects_iff.1 (ind B le) x (mem_space.2 k) m) _
  have moved (B : Finset I) (le : #B ≤ 60) : ∃ i, i ∉ B ∧ π i ≠ i := by
    by_contra! fixed
    refine ne (Equiv.ext fun i => not_not.1 fun n : π i ≠ i => ?_)
    obtain ⟨c, m, e⟩ := word {i, π i} (card_le_two.trans (by norm_num)) i
    have := congrFun (detects_iff.1 (ind B le) (c ∘ π - c) (mem_space.2 fun j k => by simp [fixed j k]) (o (sub_mem (keeps c m) m))) i
    simp [e i (by simp), e (π i) (by simp), n] at this
  have more (k : ℕ) (le : k ≤ 13) : ∃ B : Finset I, #B ≤ 2 * k ∧ dim ((X.vanishingOn B).map (twist π α)) + k ≤ dim (X.map (twist π α)) := by
    induction k with
    | zero => exact ⟨∅, le_rfl, dim_mono (Submodule.map_mono (vanishingOn_le ..))⟩
    | succ k ih =>
      obtain ⟨B, size, d⟩ := ih (by omega)
      obtain ⟨i, out, n⟩ := moved (B ∪ B.image π.symm) ((card_union_le ..).trans (by have := card_image_le (s := B) (f := π.symm); omega))
      have bigger : #(insert i (insert (π i) B)) ≤ 2 * (k + 1) := by
        have := card_insert_le i (insert (π i) B); have := card_insert_le (π i) B; omega
      obtain ⟨c, m, e⟩ := word _ (bigger.trans (by omega)) (π i)
      have := dim_lt (x := twist π α c) (X := (X.vanishingOn (insert i (insert (π i) B) : Finset I)).map (twist π α))
        (Y := (X.vanishingOn B).map (twist π α)) (Submodule.map_mono fun x k => ⟨k.1, fun j l => k.2 j (by simp [mem_coe.1 l])⟩)
        ⟨c, ⟨m, fun j l => (e j (by simp [mem_coe.1 l])).trans
          (ite_eq_right fun t => out (mem_union_right _ (mem_image.2 ⟨j, l, by simp [t]⟩)))⟩, rfl⟩
        fun ⟨x, k, same⟩ => by
          simpa [twist, k.2 i (by simp), k.2 (π i) (by simp), e i (by simp), e (π i) (by simp), n.symm] using congrFun same i
      exact ⟨_, bigger, by omega⟩
  obtain ⟨B, -, d⟩ := more 13 le_rfl
  omega

/-- So at least half of the codewords add two dimensions to a small space, together with their images. -/
theorem le_num_two_more (s : SelfOrthogonal h X) (ind : Independent 60 X) (keeps : ∀ c ∈ X, c ∘ π ∈ X) (ne : π ≠ 1)
    (small : S.dim ≤ 10) : (p : ℝ) ^ h / 2 ≤ num fun c => c ∈ X ∧ dim (S ⊔ line c ⊔ line (c ∘ π)) = S.dim + 2 := by
  classical
  have q := p_large (p := p)
  have rank := le_dim_twist s.1 ind keeps ne
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 13 := ⟨h - 13, by
    have : dim (X.map (twist π 0)) ≤ X.dim := Submodule.finrank_map_le ..
    have := rank 0; have := s.2; omega⟩
  have few (α : ZMod p) : (num fun c => c ∈ X ⊓ S.comap (twist π α)) ≤ p ^ (k + 10) := by
    rw [num_mem]; refine p_pow_le ?_
    have split (Y : Code p I) : dim (Y.map (twist π α)) + dim (Y ⊓ LinearMap.ker (twist π α)) = Y.dim :=
      Submodule.finrank_map_add_finrank_inf_ker ..
    have := split X; have := split (X ⊓ S.comap (twist π α)); have := rank α; have := s.2
    have := dim_mono (Submodule.map_le_iff_le_comap.2 (inf_le_right : X ⊓ S.comap (twist π α) ≤ _))
    have := dim_mono (inf_le_inf_right (LinearMap.ker (twist π α)) (inf_le_left : X ⊓ S.comap (twist π α) ≤ X))
    omega
  have union : (num fun c => ∃ α, c ∈ X ⊓ S.comap (twist π α)) ≤ p * p ^ (k + 10) := by
    refine le_trans ?_ ((sum_le_sum (s := univ) fun α _ => few α).trans (by simp))
    simp only [num_eq_sum]; rw [sum_comm]
    refine sum_le_sum fun c _ => ?_
    rw [sum_boole]
    split
    · next t => exact Nat.one_le_cast.2 (card_pos.2 (t.imp fun α m => mem_filter.2 ⟨mem_univ α, m⟩))
    · exact Nat.cast_nonneg _
  have a := num_le_add (P := (· ∈ X)) (Q := (· ∈ S)) fun _ => And.intro
  have b := num_le_add (P := fun c => c ∈ X ∧ c ∉ S) (Q := fun c => ∃ α, c ∈ X ⊓ S.comap (twist π α))
    (E := fun c => c ∈ X ∧ dim (S ⊔ line c ⊔ line (c ∘ π)) = S.dim + 2) fun c m n => ⟨m.1, by
      rw [dim_sup_line (X := S ⊔ line c) (x := c ∘ π) fun t => n ((mem_sup_line.1 t).imp fun α k => ⟨m.1, k⟩), dim_sup_line m.2]⟩
  rw [num_mem, num_mem, s.2] at a
  have c := p_pow_le (p := p) (show S.dim ≤ k + 11 by omega)
  have d := (div_le_iff₀ (by positivity)).1 (p_pow_div_le (p := p) (a := k + 11) (k := 2) (b := k + 13) le_rfl)
  rw [← pow_succ'] at union
  linarith [pow_pos (p_pos (p := p)) (k + 13)]

theorem pr_automorphism_le (even : 2 * h ≤ Fintype.card I) (long : 152 ≤ Fintype.card I) (ne : π ≠ 1) (k : ℕ) (d : S.dim + 2 * k = 12) :
    ((randomCode p I h).pr fun X => (Independent 60 X ∧ ∀ c ∈ X, c ∘ π ∈ X) ∧ S ≤ X) ≤
      (1.01 * ((p : ℝ) ^ (h + 12) / p ^ Fintype.card I)) ^ 12 * (2 * (p : ℝ) ^ Fintype.card I / p ^ h) ^ k := by
  classical
  have q := p_pos (p := p)
  induction k generalizing S with
  | zero =>
    have := pr_le_randomCode (j := 12) even (by omega) S (by omega)
    rw [show S.dim = 12 by omega] at this
    rw [pow_zero, mul_one]; exact (Law.pr_mono _ fun _ k => k.2).trans this
  | succ k ih =>
    have B0 : 0 ≤ (1.01 * ((p : ℝ) ^ (h + 12) / p ^ Fintype.card I)) ^ 12 * (2 * (p : ℝ) ^ Fintype.card I / p ^ h) ^ k := by positivity
    rw [pow_succ _ k, ← mul_assoc]
    generalize (1.01 * ((p : ℝ) ^ (h + 12) / p ^ Fintype.card I)) ^ 12 * (2 * (p : ℝ) ^ Fintype.card I / p ^ h) ^ k = B at *
    refine le_of_mul_le_mul_right (a := (p : ℝ) ^ h / 2) ?_ (by positivity)
    calc _ ≤ ∑ c : I → ZMod p, (randomCode p I h).pr fun X => dim (S ⊔ line c ⊔ line (c ∘ π)) = S.dim + 2 ∧
            (Independent 60 X ∧ ∀ c ∈ X, c ∘ π ∈ X) ∧ S ⊔ line c ⊔ line (c ∘ π) ≤ X := by
          simp only [Law.pr_eq, ← Law.ex_sum, ← Law.ex_mul_const, ← num_eq_sum]
          refine Law.ex_mono_support _ fun X m => ?_
          split
          case isFalse => rw [zero_mul]; exact num_nonneg _
          next t =>
          rw [one_mul]
          exact (le_num_two_more (S := S) ((mem_support_randomCode even).1 m) t.1.1 t.1.2 ne (by omega)).trans
            (num_mono fun c k => ⟨k.2, t.1, sup_le (sup_le t.2 (line_le.2 k.1)) (line_le.2 (t.1.2 c k.1))⟩)
      _ ≤ ∑ _c : I → ZMod p, B := sum_le_sum fun c _ => by
          by_cases two : dim (S ⊔ line c ⊔ line (c ∘ π)) = S.dim + 2
          · exact (Law.pr_mono _ fun _ k => k.2).trans (ih (by omega))
          · exact (Law.pr_eq_zero _ fun _ k => two k.1).trans_le B0
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, Nat.cast_pow]; field_simp

/-- **A random code has no automorphism,** so an instance of code equivalence has only one solution. -/
theorem pr_automorphism (even : 2 * h ≤ Fintype.card I) (long : 1000 ≤ Fintype.card I) (short : Fintype.card I ≤ 2 ^ 14)
    (large : 305 ≤ h) : ((randomCode p I h).pr fun X => ∃ π : Equiv.Perm I, π ≠ 1 ∧ X.restrict π = X) ≤ negligible := by
  classical
  have q := p_large (p := p)
  have each (π : Equiv.Perm I) : ((randomCode p I h).pr fun X => π ≠ 1 ∧ Independent 60 X ∧ ∀ c ∈ X, c ∘ π ∈ X) ≤
      p ^ (146 + 6 * h) / p ^ (6 * Fintype.card I) := by
    by_cases ne : π = 1
    · exact (Law.pr_eq_zero _ fun _ k => k.1 ne).trans_le (by positivity)
    refine ((Law.pr_mono _ fun X k => ⟨k.2, bot_le⟩).trans (pr_automorphism_le (S := ⊥) even (by omega) ne 6 (by rw [dim_bot]))).trans ?_
    calc _ = 1.01 ^ 12 * 64 * (((p : ℝ) ^ 12) ^ 12 * (p ^ h) ^ 6 / (p ^ Fintype.card I) ^ 6) := by
          rw [pow_add, mul_pow]; generalize (1.01 : ℝ) ^ 12 = r; field_simp; ring
      _ ≤ p ^ 2 * (((p : ℝ) ^ 12) ^ 12 * (p ^ h) ^ 6 / (p ^ Fintype.card I) ^ 6) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) q 2)) (by positivity)
      _ = _ := by ring
  have perms : Fintype.card (Equiv.Perm I) * p ^ 250 ≤ p ^ (3 * Fintype.card I) :=
    calc _ ≤ (2 ^ 14) ^ Fintype.card I * 3 ^ Fintype.card I := by
          rw [Fintype.card_perm]
          refine Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left short _)) ?_
          exact (Nat.pow_le_pow_left (show p ≤ 3 ^ 4 by have := Modulus.small (p := p); omega) 250).trans
            ((pow_mul 3 4 250).ge.trans (Nat.pow_le_pow_right (i := 4 * 250) (by norm_num) (by omega)))
      _ ≤ _ := by
          rw [← mul_pow, pow_mul]; exact Nat.pow_le_pow_left (le_trans (by norm_num) (Nat.pow_le_pow_left Modulus.large 3)) _
  have all := (Law.pr_exists_le_card_mul_const _ each).trans (show _ ≤ tiny by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := (p : ℝ) ^ 250) ?_ (by positivity)
    rw [mul_right_comm, mul_assoc tiny, ← pow_add]
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast perms : _ ≤ (p : ℝ) ^ (3 * Fintype.card I)) (by positivity)).trans ?_
    rw [← pow_add]; exact p_pow_le_tiny (by omega))
  refine ((Law.pr_le_add _ fun X ⟨π, ne, e⟩ => ?_).trans (add_le_add (pr_not_independent (w := 60) even short large) all)).trans
    (by have := negligible_pos; unfold tiny; linarith)
  exact (em' _).imp_right fun ind => ⟨π, ne, ind, fun c m => e.le (mem_restrict.2 ⟨c, m, rfl⟩)⟩

end EKEX.Geometry
