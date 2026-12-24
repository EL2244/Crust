import OneHardCode.ToBits.LowRate
import OneHardCode.ToBits.Samples
import Shared.Probability.Concentration.Chernoff

/-!
# Independent noise (Stage 3)

Random combinations of the equations in a set make its noise uniform or zero. Erasing further sets and permuting gives a uniform
choice of the noisy sets, in any larger number. That needs conditioning on their hidden number. The paper goes through the search
problem for this, and here the two halves of each set serve as two samples with one secret.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {J R R' N : Type} [Fintype J] [Fintype R] [Fintype R'] [Fintype N] {w g : ℕ} {p ε : ℝ} {ρ : Law ((N → F2) × (J → Bool))}

/-- Equations in the unknowns `N`, in sets of rows `R` that are indexed by `J`. -/
abbrev Equations (J R N : Type) : Type := (J → Matrix R N F2) × (J → R → F2)

/-- The sets that `b` marks. -/
def marked (b : J → Bool) : Finset J := Finset.univ.filter (b · = true)

/-- Uniform equations for `s`, with uniform noise in the sets that `b` marks. -/
def erased (R : Type) [Fintype R] (s : N → F2) (b : J → Bool) : Law (Equations J R N) :=
  law fun x : Equations J R N => (x.1, fun j => x.1 j *ᵥ s + if b j then x.2 j else 0)

/-- Random combinations of the entries of a noise vector are uniform, unless the vector is zero. -/
theorem law_combined_noise [DecidableEq (R → F2)] (s : N → F2) (e : J → R → F2) :
    (law fun c : (J → Matrix R' R F2) × (J → Matrix R' N F2) => (c.2, fun j => c.2 j *ᵥ s + c.1 j *ᵥ e j)) =
      erased R' s fun j => e j ≠ 0 := by
  classical
  have reach (j) (y : R' → F2) : ∃ C : Matrix R' R F2, C *ᵥ e j = if decide (e j ≠ 0) then y else 0 := by
    by_cases zero : e j = 0
    · simp [zero]
    obtain ⟨r, hr⟩ := ne_iff.1 zero
    exact ⟨.of fun a b => if b = r then y a else 0, by ext; simp [zero, mulVec, dotProduct, F2.eq_one_of_ne_zero hr]⟩
  choose C hC using reach
  refine law_eq_of_same_range (by affine) (by affine) (fun c => ⟨(c.2, fun j => c.1 j *ᵥ e j), Prod.ext rfl (funext fun j => ?_)⟩)
    fun y => ⟨(fun j => C j (y.2 j), y.1), by simp only [hC]⟩
  by_cases zero : e j = 0 <;> simp [zero]

/-- With slightly fewer rows in each set, the noise can be made uniform wherever it is not zero. -/
theorem FewNoisySets.erased (h : FewNoisySets J R N w ε) (room : card R' + g ≤ card R) :
    ∃ ρ : Law ((N → F2) × (J → Bool)), (∀ x ∈ ρ.support, (marked x.2).card ≤ w) ∧
      (ρ.bind fun x => erased R' x.1 x.2) ∼[ε + card J * (1 / 2 ^ g)] unif _ := by
  classical
  obtain ⟨ρ, sparse, h⟩ := h
  refine ⟨ρ.map fun x => (x.1, fun j => x.2 j ≠ 0), fun _ hx => ?_, ?_⟩
  · rw [Law.mem_support_map] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨S, few, zero⟩ := sparse x hx
    exact (Finset.card_le_card fun j hj => not_imp_comm.1 (zero j) (by simpa [marked] using hj)).trans few
  have rare : ((unif (J → Matrix R' R F2)).pr fun C => ¬∀ j, OneToOne (C j)ᵀ) ≤ card J * (1 / 2 ^ g) := by
    simp only [not_forall]
    rw [unif_fun]
    exact Law.pr_exists_le_card_mul_const _ fun j =>
      (Law.pr_pi_apply (fun _ : J => unif (Matrix R' R F2)) j fun C => ¬OneToOne Cᵀ).trans_le (pr_not_onto room)
  have combined (C : J → Matrix R' R F2) (onto : ∀ j, OneToOne (C j)ᵀ) :
      (ρ.bind fun x => law fun A : J → Matrix R' N F2 => (A, fun j => A j *ᵥ x.1 + C j *ᵥ x.2 j)) ∼[ε] unif _ := by
    choose L inverse using fun j => (onto j).onto_left (1 : Matrix R' R' F2)
    simp only at inverse
    have uniform := law_onto (f := fun (A : J → Matrix R N F2) j => C j * A j)
      fun y => ⟨fun j => L j * y j, by simp [← Matrix.mul_assoc, inverse]⟩
    refine (Near.image h (fun x => (fun j => C j * x.1 j, fun j => C j *ᵥ x.2 j)) fun y =>
      ⟨(fun j => L j * y.1 j, fun j => L j *ᵥ y.2 j), by simp [← Matrix.mul_assoc, mulVec_mulVec, inverse]⟩).congr
      (each% ρ fun x _ => ?_) rfl
    exact Eq.trans (law_congr fun A => by simp only [mulVec_add, mulVec_mulVec]) (law_comp uniform _)
  refine (Near.bind_unless _ rare (Near.nonneg h) fun C _ => combined C).congr (each% ρ fun x _ => ?_) (Law.bind_const _ _)
  rw [← law_combined_noise, law_prod]

/-- The two halves of each set are two instances with one secret and the same noisy sets. -/
theorem erased_twice (h : (ρ.bind fun x => erased (R ⊕ R) x.1 x.2) ∼[ε] unif _) :
    (ρ.bind fun x => (erased R x.1 x.2).prod (erased R x.1 x.2)) ∼[ε] (unif _).prod (unif _) := by
  let halves (x : Equations J (R ⊕ R) N) : Equations J R N × Equations J R N :=
    ((fun j => (x.1 j).submatrix .inl id, fun j r => x.2 j (.inl r)), (fun j => (x.1 j).submatrix .inr id, fun j r => x.2 j (.inr r)))
  have linear : Affine halves := (AffineIn.refl _).additive _ fun _ _ => rfl
  have uniform : law halves = unif _ :=
    law_onto (fun y => ⟨(fun j => .of (Sum.elim (y.1.1 j) (y.2.1 j)), fun j => Sum.elim (y.1.2 j) (y.2.2 j)), rfl⟩) linear
  refine (h.map halves linear).congr (each% ρ fun x _ => ?_) (uniform.trans unif_prod_unif.symm)
  simp only [erased, law_map]
  refine Eq.trans (law_congr fun y => ?_) ((law_comp uniform _).trans (law_pair _ _))
  refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) (Prod.ext rfl (funext fun j => ?_)) <;> simp only [halves] <;> split_ifs <;> rfl

/-- A chain of sets passes through every size, whatever set is added to all of them. -/
theorem exists_chain_of_sets (J : Type) [Fintype J] [DecidableEq J] : ∃ P : ℕ → Finset J,
    ∀ (S : Finset J) t, S.card ≤ t → t ≤ card J → ∃ i ≤ card J, (S ∪ P i).card = t := by
  obtain ⟨e⟩ : Nonempty (J ≃ Fin (card J)) := card_eq.1 (by simp)
  obtain ⟨P, mem⟩ : ∃ P : ℕ → Finset J, ∀ i j, j ∈ P i ↔ (e j).1 < i := ⟨fun i => Finset.univ.filter fun j => (e j).1 < i, by simp⟩
  refine ⟨P, fun S t lower upper => ?_⟩
  suffices ∀ n ≤ card J, t ≤ (S ∪ P n).card → ∃ i ≤ card J, (S ∪ P i).card = t from
    this _ le_rfl (upper.trans (Finset.card_le_card fun j _ => by simp [mem]))
  intro n
  induction n with
  | zero => exact fun h le => ⟨0, h, le_antisymm ((Finset.card_le_card fun j => by simp [mem]).trans lower) le⟩
  | succ n ih =>
    intro h le
    have one_more : S ∪ P (n + 1) ⊆ insert (e.symm ⟨n, h⟩) (S ∪ P n) := fun j => by
      simp only [Finset.mem_insert, Finset.mem_union, mem, e.eq_symm_apply, Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq]
      rintro (h | h | h) <;> simp [h]
    have := (Finset.card_le_card one_more).trans (Finset.card_insert_le _ _)
    by_cases earlier : t ≤ (S ∪ P n).card
    exacts [ih (by omega) earlier, ⟨n + 1, h, by omega⟩]

/-- Equations for a uniform secret, with noise in a uniform choice of as many sets as `b` marks. -/
def shuffled (R N : Type) [Fintype R] [Fintype N] (b : J → Bool) : Law (Equations J R N) :=
  (unif (Equiv.Perm J)).bind fun π => (unif (N → F2)).bind fun s => erased R s fun j => b (π j)

/-- The reduction: permute the sets, add `s` to the secret, and add the noise `U` to the sets in `P`. -/
def shuffle [DecidableEq J] (P : Finset J) (π : Equiv.Perm J) (s : N → F2) (x : Equations J R N) (U : J → R → F2) : Equations J R N :=
  (fun j => x.1 (π j), fun j => x.1 (π j) *ᵥ s + x.2 (π j) + if π j ∈ P then U j else 0)

theorem erased_shuffle [DecidableEq J] (P : Finset J) (π : Equiv.Perm J) (s s₀ : N → F2) {b₀ b : J → Bool}
    (same : ∀ j, b j ↔ b₀ (π j) ∨ π j ∈ P) : ((erased R s₀ b₀).bind fun x => law (shuffle P π s x)) = erased R (s + s₀) b := by
  have uniform := law_onto (f := fun c : Equations J R N × (J → R → F2) =>
    (fun j => c.1.1 (π j), fun j => if π j ∈ P then (if b₀ (π j) then c.1.2 (π j) else 0) + c.2 j else c.1.2 (π j)))
    fun y => ⟨((y.1 ∘ π.symm, y.2 ∘ π.symm), fun j => y.2 j - if b₀ (π j) then y.2 j else 0), by simp⟩
  unfold erased
  rw [← law_comp uniform fun y => (y.1, fun j => y.1 j *ᵥ (s + s₀) + if b j then y.2 j else 0), law_bind, law_prod (Ω := J → R → F2)]
  refine Law.bind_congr _ fun x => law_congr fun U => Prod.ext rfl (funext fun j => ?_)
  by_cases inside : π j ∈ P <;> simp [shuffle, inside, same, mulVec_add, add_assoc]

/-- If erasing the sets in `P` always leaves the right number of noisy sets, then shuffling makes their choice uniform. -/
theorem shuffled_near [DecidableEq J] (h : (ρ.bind fun x => erased R x.1 x.2) ∼[ε] unif _) {P : Finset J} {b : J → Bool}
    (count : ∀ x ∈ ρ.support, (marked x.2 ∪ P).card = (marked b).card) : shuffled R N b ∼[ε] unif _ := by
  have reduction (π s) := h.onto (shuffle P π s)
    (fun y => ⟨(fun j => y.1 (π.symm j), fun j => y.2 (π.symm j) - y.1 (π.symm j) *ᵥ s), 0, by simp [shuffle]⟩)
    (by unfold shuffle; affine)
  refine (Near.bind (unif (Equiv.Perm J)) fun π _ => Near.bind (unif (N → F2)) fun s _ => reduction π s).congr
    (Eq.trans (each% ρ fun x hx => ?_) (ρ.bind_const _)) (by simp only [Law.bind_const])
  obtain ⟨π₀, moves⟩ := Equiv.Perm.exists_map_finset_eq _ _ (count x hx)
  have same (j) : b (π₀ j) ↔ x.2 j ∨ j ∈ P := by simpa [marked] using Finset.ext_iff.1 moves.symm (π₀ j)
  unfold shuffled
  conv_rhs => rw [← law_mul_left π₀, ← law_add_right x.1]
  simp only [law_bind]
  exact Law.bind_congr _ fun π => Law.bind_congr _ fun s => erased_shuffle P π s x.1 fun j => same (π j)

/-- Independent noise is the same as shuffled noise in a random number of sets. -/
theorem coins_bind_shuffled : ((coin p).iid J).bind (shuffled R N) =
    ((unif (N → F2)).prod ((noisy p (.pure 0)).iid J)).bind fun c => law fun A => (A, fun j => A j *ᵥ c.1 + c.2 j) := by
  have block : noisy p (.pure 0) = (coin p).bind fun b => (unif (R → F2)).map fun U => if b then U else 0 :=
    Law.bind_congr _ fun b => by cases b <;> simp
  unfold shuffled
  rw [Law.bind_comm]
  refine (Law.bind_congr _ fun π => ?_).trans (Law.bind_const _ _)
  simp only [block, Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi, erased]
  conv_rhs => rw [← Law.pi_map_comp (fun _ => coin p) π.injective]
  reorder

/-- Chernoff's bound for the number of noisy sets. -/
theorem pr_few_marked (p0 : 0 ≤ p) (p1 : p ≤ 1) (mean : (2 * w + 8 * g : ℕ) ≤ card J * p) :
    (((coin p).iid J).pr fun b => ¬w ≤ (marked b).card) ≤ 1 / 2 ^ g := by
  refine le_trans (Law.pr_mono _ fun b few => ?_) (((Law.subPoisson_count_iid (coin p) (Finset.univ : Finset J) (· = true)).half
    (M := (2 * w + 8 * g : ℕ)) (by rwa [pr_coin p0 p1]) (by positivity)).trans ?_)
  · rw [le_div_iff₀ two_pos]
    exact_mod_cast (by omega : (marked b).card * 2 ≤ 2 * w + 8 * g)
  · rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1) g).trans ?_)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith [w.cast_nonneg (α := ℝ)])

/-- Uniform equations look uniform if each set of rows is noisy with probability `p`, independently. -/
def IndependentNoise (J R N : Type) [Fintype J] [Fintype R] [Fintype N] (p ε : ℝ) : Prop :=
  Fresh ε ((unif (N → F2)).prod ((noisy p (.pure 0)).iid J)) fun c (A : J → Matrix R N F2) j => A j *ᵥ c.1 + c.2 j

/-- **Stage 3.** Any noise in at most `w` sets reduces to independent noise in about `2w` sets. -/
theorem FewNoisySets.independent (h : FewNoisySets J R N w ε) (room : 2 * card R' + g ≤ card R) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (mean : (2 * w + 8 * g : ℕ) ≤ card J * p) (small : 1 / 2 ^ g ≤ ε) :
    IndependentNoise J R' N p (2 * (card J + 1) * √((card J + 1) * ε) + ε) := by
  classical
  obtain ⟨ρ, sparse, once⟩ := h.erased (R' := R' ⊕ R') (g := g) (by simp; omega)
  have twice := (erased_twice once).mono (ε' := (card J + 1) * ε)
    (by linarith [mul_le_mul_of_nonneg_left small (card J).cast_nonneg])
  obtain ⟨P, chain⟩ := exists_chain_of_sets J
  have enough (b : J → Bool) (many : w ≤ (marked b).card) : shuffled R' N b ∼[2 * (card J + 1) * √((card J + 1) * ε)] unif _ := by
    -- Condition on the likeliest number of sets that must be erased to reach the count of `b`.
    choose! index bounded count using fun x hx => chain _ _ ((sparse x hx).trans many) (Finset.card_le_univ _)
    obtain ⟨i, -, likely⟩ := exists_likely_value index (fun x hx _ => bounded x hx) ρ.pr_true.ge
    refine (shuffled_near (twice.given (by positivity) likely) (P := P i) fun x hx => ?_).mono (by rw [div_div_eq_mul_div]; linarith)
    rw [Law.mem_support_cond (lt_of_lt_of_le (by positivity) likely)] at hx
    exact hx.2.2 ▸ count x hx.1
  exact (Near.bind_unless _ ((pr_few_marked p0 p1 mean).trans small) (by positivity) fun b _ => enough b).congr
    coins_bind_shuffled (Law.bind_const _ _)

end OneHardCode
