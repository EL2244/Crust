import DecodingToLWE.Tools.Enlarging

/-! # Solutions of a fixed weight (Lemma 7.1 (b) and (c))

A uniform permutation turns any vector with `n` ones into a uniform one. So a subset sum can be given a uniform solution of a
fixed weight, and that weight can be raised by adding new columns to the target. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
variable {M N Z : Type} [Fintype M] [Fintype N] [Fintype Z] {n w q : ℕ} {v : M → ℤ}

/-! ## Vectors with `n` ones -/

/-- The vector `v` consists of `n` ones and otherwise of zeros. -/
def HasOnes (n : ℕ) (v : M → ℤ) : Prop := (∀ i, v i = 0 ∨ v i = 1) ∧ hammingNorm v = n

theorem HasOnes.comp (h : HasOnes n v) (s : N ≃ M) : HasOnes n fun i => v (s i) :=
  ⟨fun _ => h.1 _, (hammingNorm_reindex v s).trans h.2⟩

theorem HasOnes.elim {u : N → ℤ} (h : HasOnes n v) (h' : HasOnes w u) : HasOnes (n + w) (Sum.elim v u) :=
  ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], by rw [hammingNorm_sumElim, h.2, h'.2]⟩

theorem exists_hasOnes (fits : n ≤ #M) : ∃ v : M → ℤ, HasOnes n v := by
  obtain ⟨S, -, rfl⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset M)) fits
  exact ⟨fun i => if i ∈ S then 1 else 0, fun i => by by_cases h : i ∈ S <;> simp [h],
    congrArg Finset.card (by ext i; by_cases h : i ∈ S <;> simp [h])⟩

theorem hasOnes_regularVector {I J : Type} [Fintype I] [Fintype J] (b : I → J) : HasOnes #I (regularVector b) := by
  refine ⟨fun p => by unfold regularVector; split <;> simp, ?_⟩
  rw [hammingNorm_eq_sum, Fintype.sum_prod_type, Finset.sum_congr rfl (g := fun _ => 1) fun i _ => ?_]
  · simp
  · rw [Finset.sum_eq_single (b i)] <;> simp +contextual [regularVector]

/-! ## Shuffling them -/

/-- A uniform permutation of a binary vector is uniform among the vectors of its weight. -/
theorem shuffle_bits (v : M → ZMod 2) :
    (fun (π : Equiv.Perm M) i => v (π i)) <$> unif _ = exactWeight (ZMod 2) M (hammingNorm v) := by
  refine map_eq_unif_cond (fun π _ => hammingNorm_reindex v π) fun x y (hx : hammingNorm x = _) (hy : hammingNorm y = _) => ?_
  obtain ⟨ρ, support⟩ := exists_perm_of_weight_eq (hy.trans hx.symm)
  refine ⟨(· * ρ), law_mul_right ρ, fun π h => funext fun i => ?_⟩
  subst h
  exact (by decide : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b) _ _ (support i)

theorem HasOnes.weight_mod_two (h : HasOnes n v) : hammingNorm (fun i => (v i : ZMod 2)) = n := by
  rw [← h.2, hammingNorm_eq_sum, hammingNorm_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rcases h.1 i with e | e <;> simp [e]

/-- A uniform permutation of a vector with `n` ones is uniform among such vectors. -/
theorem HasOnes.ex (h : HasOnes n v) (F : (M → ℤ) → ℝ) :
    ((unif (Equiv.Perm M)).ex fun π => F fun i => v (π i)) = (ones M n).ex F := by
  rw [ones, ← h.weight_mod_two, ← shuffle_bits, ex_map, ex_map]
  refine ex_congr fun π => congrArg F (funext fun i => ?_)
  beta_reduce
  rcases h.1 (π i) with e | e <;> rw [e] <;> rfl

variable (q) in
/-- The entries of `v` in a uniformly random order, modulo `q`. -/
def arranged (v : M → ℤ) : Law (M → ZMod q) := (fun (π : Equiv.Perm M) i => (v (π i) : ZMod q)) <$> unif _

theorem HasOnes.arranged_eq (h : HasOnes n v) : arranged q v = modulo q (ones M n) :=
  ext_ex fun F => h.ex fun v => F fun i => (v i : ZMod q)

theorem always_hasOnes (fits : n ≤ #M) : Always (ones M n) (HasOnes n) := by
  obtain ⟨v, h⟩ := exists_hasOnes fits
  rw [show ones M n = (fun (π : Equiv.Perm M) i => v (π i)) <$> unif _ from ext_ex fun F => by rw [ex_map, h.ex]]
  exact Always.map fun π _ => h.comp π

/-- The positions may be renamed. -/
theorem ex_ones_equiv (fits : n ≤ #M) (s : N ≃ M) (F : (N → ℤ) → ℝ) :
    ((ones M n).ex fun f => F fun i => f (s i)) = (ones N n).ex F := by
  obtain ⟨v, h⟩ := exists_hasOnes fits
  rw [← h.ex, ← (h.comp s).ex, ← ex_unif_equiv s.permCongr]
  exact ex_congr fun π => congrArg F (funext fun i => by simp)

/-- Given one part of the vector, the other part is uniform with the remaining weight. -/
theorem ex_ones_split (fits : n ≤ #(Z ⊕ N)) (F : (Z ⊕ N → ℤ) → ℝ) :
    (ones (Z ⊕ N) n).ex F =
      (ones (Z ⊕ N) n).ex fun f => (ones N (hammingNorm (f ∘ Sum.inr))).ex fun g => F (Sum.elim (f ∘ Sum.inl) g) := by
  rw [← (unif (Equiv.Perm N)).ex_const ((ones _ n).ex F),
    ← ex_congr fun ρ : Equiv.Perm N => ex_ones_equiv fits ((Equiv.refl Z).sumCongr ρ) F, ex_comm]
  refine ex_congr_supp fun f possible => ?_
  rw [← HasOnes.ex (v := f ∘ Sum.inr) ⟨fun i => (always_hasOnes fits f possible).1 _, rfl⟩]
  exact ex_congr fun ρ => congrArg F (funext fun i => by cases i <;> rfl)

/-! ## More columns and more summands -/

/-- Uniform columns may be drawn in two parts, which `s` puts in their places. -/
theorem ex_unif_parts {V : Type} [Finite V] [Nonempty V] (s : M ≃ Z ⊕ N) (F : (M → V) → ℝ) :
    (unif (M → V)).ex F = (unif (Z → V)).ex fun x => (unif (N → V)).ex fun y => F (Sum.elim x y ∘ s) :=
  (ex_unif_equiv (s.symm.arrowCongr (.refl V)) F).symm.trans (ex_unif_elim _)

variable [Subroutines] [NeZero q] {r u : Type} [Fintype r] [Fintype u] {D : Law (N → ℤ)} {L L' K a : ℕ}

/-- Rows of a subset sum may be deleted. -/
theorem ProgramHard.fewer_rows (h : ProgramHard (knapsack (u → ZMod q) D).adv L) (rows : #r ≤ #u) (pos : 0 < L')
    (big : L' + (#N + 1) * (#r + 1) ≤ L) : ProgramHard (knapsack (r → ZMod q) D).adv L' := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le rows
  have delete := knapsack_relabel (B := gates L) (keepRows q f) f.injective.surjective_comp_right (Fn.reindex (r := f) Fn.id)
    (.refl N) D
  rw [show (· ∘ Equiv.refl N) <$> D = D from id_map D] at delete
  exact h.tight delete pos (le_trans (by cost) big)

/-- **Lemma 7.1 (b) and (c).** If a subset sum with `n` summands is hard, then so is one with a uniform solution of weight
`n + w`, provided that it has at least `w` more columns and no more rows. -/
theorem ProgramHard.more_summands (h : ProgramHard (knapsack (u → ZMod q) D).adv (K ^ (a + 12))) (weight : Always D (HasOnes n))
    (rows : #r ≤ #u) (room : #N + w ≤ #M) (two : 2 ≤ K) (hq : q ≤ K) (hr : #r ≤ K ^ 2) (hM : #M ≤ K) :
    ProgramHard (knapsack (r → ZMod q) (ones M (n + w))).adv (K ^ a) := by
  have hN : #N ≤ K := by omega
  have := Gates.arith (L := K ^ (a + 11)) q (by poly) (by poly)
  -- Append columns `U`, add those in `new` to the target, and permute all columns.
  obtain ⟨U, _, size⟩ : ∃ (U : Type) (_ : Fintype U), #M = #N + #U := ⟨Fin (#M - #N), inferInstance, by simp; omega⟩
  have s : M ≃ N ⊕ U := Fintype.equivOfCardEq (by rwa [Fintype.card_sum])
  obtain ⟨new, hnew⟩ := exists_hasOnes (M := U) (n := w) (by omega)
  refine (h.fewer_rows (L' := K ^ (a + 11)) rows (Nat.pow_pos (by omega)) (by poly)).of_advice (c := 3 * (#M + 1) * (#r + 1))
    (unif (Equiv.Perm M × (U → r → ZMod q))) (fun ω x => (Sum.elim x.1 ω.2 ∘ ω.1.trans s, x.2 + ∑ i, new i • ω.2 i))
    (fun ω => by wire; rw [size]; cost) (fun F => ?real) (fun F => ?uniform) (Nat.pow_pos (by omega)) (by poly)
  all_goals
    simp only [knapsack, vsUniform, ex_bind, ex_pure, ex_unif_pair]
  case real =>
    simp only [ex_comm _ D]
    refine (ex_congr_supp fun e possible => ?_).trans (ex_const _ _)
    rw [ex_comm _ (ones M _), ← (((weight e possible).elim hnew).comp s).ex]
    refine ex_congr fun π => ?_
    rw [ex_unif_parts (π.trans s), ex_comm]
    refine ex_congr fun old => ex_congr fun added => congrArg (fun y => F (_, y)) ?_
    exact ((Equiv.sum_comp (π.trans s) fun j => Sum.elim e new j • Sum.elim old added j).trans (Fintype.sum_sum_type _)).symm
  case uniform =>
    refine (ex_congr fun π => ?_).trans (ex_const _ _)
    rw [ex_unif_parts (π.trans s), ex_comm]
    exact ex_congr fun old => ex_congr fun added => ex_unif_add _ fun y => F (_, y)

end DecodingToLWE
