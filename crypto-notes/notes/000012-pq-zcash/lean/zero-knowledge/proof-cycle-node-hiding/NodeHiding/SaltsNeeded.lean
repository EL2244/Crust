import NodeHiding.NodeProverStops
/-! Counter-theorems: without salts (e = 0) fold_point_close and the node bounds fail; an operation with an inner step. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law NodeHiding

/-- without s° a hash shows the pad, and the point is 0 -/
theorem pad_salt_needed {K : Type} [Field K] [CharP K 2] : ∃ R : Reg K K Unit Unit Unit Unit (Fin 4 → K) 0,
    R.slots () ≠ [] ∧ R.n () = 1 ∧ ∀ inp d, R.pt ((), ()) inp d 0 = 0 := by
  refine ⟨⟨0, fun _ => [Set.univ], fun _ => True, 1, 0, 0, 0, 0, 0, fun _ _ _ _ => True, fun _ _ _ _ => True,
    fun _ π _ => π 0, Prod.fst, fun _ _ _ k d _ => (d - k) 0, by simp, by simp, fun _ p => p, pos_first _⟩, by simp, rfl, fun inp d => ?_⟩
  simp [Reg.pt, Reg.fold, Reg.foldG, foldP, hankel, Matrix.mulVec, dotProduct, CharTwo.add_self_eq_zero]

variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F)
/-- all columns together fix each row -/
theorem columns_fix_rows {g g' : ℕ → K} (h : ∀ t < n0, hatK S g t = hatK S g' t) : ∀ p < k0, g p = g' p := by
  have dg : ∀ (a : ℕ → K) n, (∑ p ∈ range n, C (a p) * S.X p).degree < n := fun a n =>
    (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun p hp => by
      rw [← smul_eq_C_mul]
      exact (degree_smul_le _ _).trans_lt (by rw [S.X_deg]; exact WithBot.coe_lt_coe.mpr (mem_range.mp hp)))
  have tri : ∀ (a : ℕ → K) n, ∑ p ∈ range n, C (a p) * S.X p = 0 → ∀ p < n, a p = 0 := fun a n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z p hp
      rw [sum_range_succ] at z
      have c := congrArg (coeff · n) z
      simp only [coeff_add, coeff_eq_zero_of_degree_lt (dg a n), zero_add, coeff_C_mul, coeff_zero] at c
      have an := (mul_eq_zero.mp c).resolve_right (coeff_ne_zero_of_eq_degree (S.X_deg n))
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with l | rfl
      · exact ih (by simpa [an] using z) p l
      · exact an
  have lt : k0 < n0 := by norm_num
  intro p hp
  refine sub_eq_zero.mp (tri (fun p => g p - g' p) k0 (eq_zero_of_degree_lt_of_eval_index_eq_zero (v := S.ω) (range n0)
    (fun s a t b => S.ω_inj s (mem_range.mp a) t (mem_range.mp b))
    ((dg _ _).trans (by rw [card_range]; exact_mod_cast lt)) fun t ht => ?_) p hp)
  simp only [eval_finset_sum, eval_mul, eval_C, sub_mul, sum_sub_distrib]
  exact sub_eq_zero.mpr (h t (mem_range.mp ht))

variable [Finite K] [Finite F] [CharP F 2] (b : Module.Basis (Fin 3) K F)
/-- without salts, digests that copy the columns tell two valid inputs for one id and root apart -/
theorem column_salt_needed (R₀ : Reg K F Bool K F (K × K) (Fin 55 → K) 0) (hn Γ) :
    let N := Toy.node b R₀ hn fun _ => ⟨fun _ _ u => u, Γ⟩
    N.ZSC S ∧ N.R.Valid (false, 0) ([], 0, 1) ∧ N.R.Valid (false, 0) ([], 1, 0) ∧ ∀ d₁ d₂ d₁' d₂',
      (N.node S).two.att (false, 0) ([], 0, 1) d₁ d₂ ≠ (N.node S).two.att (false, 0) ([], 1, 0) d₁' d₂' := by
  intro N
  obtain ⟨a, v, -⟩ := toy_family S b R₀ hn fun _ => ⟨fun _ _ u => u, Γ⟩
  refine ⟨a, (v 0).1, (v 0).2, fun d₁ d₂ d₁' d₂' q => ?_⟩
  have c : ∀ t : Fin n0, S.col (colU S (put d₂.1.1 (N.P.table (false, 0) ([], 0, 1) d₁)) (nat d₂.1.2) t) + hankel d₂.2.1 (d₂.2.2 t)
      = S.col (colU S (put d₂'.1.1 (N.P.table (false, 0) ([], 1, 0) d₁')) (nat d₂'.1.2) t) + hankel d₂'.2.1 (d₂'.2.2 t) :=
    congrFun (congrArg (·.2.2.1) q)
  simp only [Subsingleton.elim (d₂.2.2 _) 0, Subsingleton.elim (d₂'.2.2 _) 0, map_zero, add_zero, S.col.apply_eq_iff_eq] at c
  simp only [colU, Prod.mk.injEq, funext_iff] at c
  have r := columns_fix_rows S fun t ht => (c ⟨t, ht⟩).1 0
  refine zero_ne_one (α := F) (b.repr.injective (Finsupp.ext fun j => ?_))
  have := r (260 + j) (by have := j.2; simp only [k0]; omega)
  have e1 : (260 + (j : ℕ)) / 4 = 65 := by have := j.2; omega
  have e2 : (260 + (j : ℕ)) % 4 = j := by have := j.2; omega
  simpa [row, put, e1, e2, N, Toy.node, Toy.table, Toy.vals, nat] using this

/-- an operation of the toy family: a step without slot, k re-masks, a last re-mask -/
theorem toy_operation {Z : Type} {e : ℕ} (R₀ : Reg K F Bool K F (K × K) Z e) (hn h r dt) (k : ℕ) :
    let N := Toy.node b R₀ hn h
    let step := fun i inp => ((N.node S).two.step 8 (i, r) inp).map fun o => o.2.join
    (chain step dt (step false ([], r, 1)) (List.replicate k (true, dt))).Ok (N.R.Valid (true, r)) ∧
      ∀ i inp, (step i inp).w none = 0 := by
  intro N step
  obtain ⟨-, -, c, v, -⟩ := toy_family S b R₀ hn h
  refine ⟨?_, fun i inp => by_contra fun n => ?_⟩
  · generalize false = i
    generalize (([], r, 1) : Inp Bool K F F (K × K)) = inp
    induction k generalizing i inp with
    | zero =>
      intro o e
      obtain ⟨⟨l, p⟩, a, b⟩ := supp_map e
      obtain rfl := Option.join_eq_some_iff.mp b
      obtain ⟨k, e'⟩ := sim_output_checks 8 (N.node S) _ _ _ _ a
      have := v o dt k
      rwa [show o.root = r from congrArg Prod.snd e'] at this
    | succ k ih => exact fun o _ => ih _ _
  · obtain ⟨o, a, e⟩ := supp_map n
    rw [Two.step, retry] at a
    obtain ⟨rc, a, a'⟩ := supp_bind a
    obtain ⟨d₁, -, a⟩ := supp_bind a
    obtain ⟨d₂, -, rfl⟩ := supp_map a
    obtain ⟨x, y, -⟩ := c (i, r) inp d₁ d₂
    rw [y, if_neg (Option.some_ne_none _)] at a'
    rw [← supp_ret a'] at e
    cases e
end NodeHiding.HidingResults
