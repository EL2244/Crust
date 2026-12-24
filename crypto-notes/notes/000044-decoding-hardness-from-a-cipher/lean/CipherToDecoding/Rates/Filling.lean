import CipherToDecoding.Rates.Noise

/-!
# A sparse matrix that fills up a matrix of low rank

Give each row a key and each column an input, and let `Ξ` be the sparse matrix of their noise bits. With the features of
the inputs as the columns of `F`, a row of `A F + Ξ` looks uniform. This is the form in which Lemma 14.1 is used.

It stays true when `Ξ e` is revealed for a sparse vector `e`, since that is one bit about each key (Lemma 10.1). The
paper's part (c) reveals more, namely all the entries of `Ξ` on the support of `e`, but only their sum is needed.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

variable {C D I T : ℕ → Type} [∀ s, Fintype (C s)] [∀ s, Fintype (D s)] [∀ s, Fintype (I s)] [∀ s, Fintype (T s)]

/-- Along with `Ξ` one can draw a matrix `F` with the rows `J` such that, on any set of rows, `A F + Ξ` looks like `Ξ`
plus a uniform matrix, even given `F` and `Ξ e`. -/
def Fills (J : ℕ → Type) [∀ s, Fintype (J s)] (Ξ : ∀ s, Law (Matrix (I s) (C s) F2)) (e : ∀ s, C s → F2) : Prop :=
  ∃ γ : ∀ s, Law (Matrix (J s) (C s) F2 × Matrix (I s) (C s) F2), (∀ s, Ξ s = (γ s).map Prod.snd) ∧
    ∀ S : ∀ s, I s → Prop,
      (fun s => (γ s).bind fun c => law fun A : Matrix (I s) (J s) F2 =>
        (c.1, c.2 *ᵥ e s, keep (S s) * (A * c.1) + c.2)) ≋
        fun s => (γ s).bind fun c => law fun U : Matrix (I s) (C s) F2 => (c.1, c.2 *ᵥ e s, keep (S s) * U + c.2)

/-- Noise of rate `λ ^ (-n)` fills up a matrix of rank `λ ^ (n + K)`, even if it leaves `λ ^ n` added columns empty. -/
def NoiseFills (K : ℕ) : Prop :=
  ∀ n, ∃ (J : ℕ → Type) (_ : ∀ s, Fintype (J s)) (_ : Few J), (UpTo (n + K) fun s => card (J s)) ∧
    ∀ (I C : ℕ → Type) [∀ s, Fintype (I s)] [∀ s, Fintype (C s)] [Few I] [Few C] (added : ∀ s, Finset (C s)),
      (UpTo n fun s => (added s).card) → ∃ Ξ : ∀ s, Law (Matrix (I s) (C s) F2),
        (∀ᶠ s in atTop, ∀ i j, ((Ξ s).pr fun N => N i j ≠ 0) ≤ 1 / 2 ^ (n * s)) ∧
        (∀ s, ∀ N ∈ (Ξ s).support, ∀ i, ∀ j ∈ added s, N i j = 0) ∧
        ∀ e : ∀ s, C s → F2, (UpTo n fun s => hammingNorm (e s)) → Fills J Ξ e

theorem ex_sumElim {I J A : Type} [Finite I] [Finite J] [Finite A] [Nonempty A] (φ : (I ⊕ J → A) → ℝ) :
    (unif _).ex φ = (unif (I → A)).ex fun x => (unif (J → A)).ex fun y => φ (Sum.elim x y) :=
  (ex_unif_equiv (Equiv.sumArrowEquivProdArrow I J A).symm φ).symm.trans (ex_unif_pair _)

namespace SparseNoise
variable {n : ℕ} (N : SparseNoise D n) [Few C]

/-- One bit about the key may be revealed. -/
theorem hidden_leak (b : ∀ s, N.Key s → F2) :
    Hidden fun s => ((N.key s).prod (unif (D s → F2))).bind fun k =>
      law fun x : C s → N.Input s => ((x, b s k.1), fun j => N.features s (x j) ⬝ᵥ k.2 + N.err s k.1 (x j)) := by
  let sample (s) (k : N.Key s × (D s → F2)) :=
    law fun x : C s → N.Input s => (x, fun j => N.features s (x j) ⬝ᵥ k.2 + N.err s k.1 (x j))
  suffices two : Hidden fun s => ((N.key s).prod (unif (D s → F2))).bind fun k =>
      ((sample s k).prod (sample s k)).map fun y => ((), y) by
    have leaky := (hidden_assoc (two.of_two_samples (P := fun _ => F2) (.refl _) (fun s k => b s k.1)
      fun _ bit => bit)).map_side (Easy.id.snd.prodMk Easy.id.fst.snd)
    exact leaky.congr (by unfold sample; same_draws)
  unfold sample
  refine .of_alike_prod (π := fun _ => .pure ()) ((Alike.map (N.hidden fun s => C s ⊕ C s)
    (f := fun _ p => ((), (fun j => p.1 (.inl j), fun j => p.2 (.inl j)), fun j => p.1 (.inr j), fun j => p.2 (.inr j)))
    (.proj fun _ => by fun_prop)).congr (fun s => ?_) fun s => ?_)
  · same_law φ
    simp only [ex_sumElim, Sum.elim_inl, Sum.elim_inr]
  · same_law φ
    simp only [Law.ex_const, Law.ex_pure, ex_unif_pair, ex_sumElim, Sum.elim_inl, Sum.elim_inr]
    exact Law.ex_congr _ fun x => Law.ex_comm _ _ _

variable [∀ s, DecidableEq (C s)] (added special : ∀ s, Finset (C s)) (name : ∀ s, C s → T s)

/-- The row of `Ξ` that belongs to the key `k`. -/
def row (s : ℕ) (k : N.Key s) (x : C s → N.Input s) : C s → F2 := fun j => if j ∈ added s then 0 else N.err s k (x j)

open Classical in
/-- The matrix `F`. Each of the few special columns, where the noise is absent or is revealed, has a row to itself. -/
def columns (s : ℕ) (x : C s → N.Input s) : Matrix (D s ⊕ T s) (C s) F2 := of fun d j =>
  if j ∈ special s then (if d = .inr (name s j) then 1 else 0) else Sum.elim (N.features s (x j)) 0 d

/-- The inputs, of which those in the special columns have been fixed to `x₀`. -/
abbrev merge (s : ℕ) (x₀ x : C s → N.Input s) (j : C s) : N.Input s := if j ∉ special s then x j else x₀ j

omit [Few C] in
theorem vecMul_columns (s : ℕ) (a : D s → F2) (t : T s → F2) (x : C s → N.Input s) (j : C s) :
    (Sum.elim a t ᵥ* N.columns special name s x) j =
      if j ∈ special s then t (name s j) else N.features s (x j) ⬝ᵥ a := by
  by_cases h : j ∈ special s <;> simp [columns, vecMul, dotProduct, Fintype.sum_sum_type, h, mul_comm]

theorem easy_row (x₀ : ∀ s, C s → N.Input s) (k : ∀ s, N.Key s) :
    Easy fun s x => N.row added s (k s) (N.merge special s (x₀ s) x) :=
  .pi fun j => .cases (fun s => j s ∈ added s) (.const _)
    ((N.easy_err k).comp (.cases (fun s => j s ∉ special s) (Easy.id.apply j) (.const _)))

theorem easy_columns [Few D] [Few T] : Easy (N.columns special name) :=
  .matrix fun d j => .cases (fun s => j s ∈ special s) (.const _)
    (((Easy.proj fun s => IsProj.id.sumElim (.const (0 : T s → F2))).comp
      (N.easy_features.comp (Easy.id.apply j))).apply d)

variable {added special name} (subset : ∀ s, added s ⊆ special s)
  (names : ∀ᶠ s in atTop, ∀ c : C s → F2, ∃ t : T s → F2, ∀ j ∈ special s, t (name s j) = c j)
include subset names

/-- One row of `A F + Ξ`. -/
theorem hidden_row (x₀ : ∀ s, C s → N.Input s) (b : ∀ s, N.Key s → F2) :
    Hidden fun s => ((N.key s).prod (unif (D s ⊕ T s → F2))).bind fun k => law fun x : C s → N.Input s =>
      ((x, b s k.1), k.2 ᵥ* N.columns special name s x + N.row added s k.1 (N.merge special s (x₀ s) x)) := by
  let mix (s) (t : T s → F2) (y : C s → F2) (j : C s) := if j ∈ special s then t (name s j) else y j
  refine (hidden_mix (N.hidden_leak (C := C) b) (fun s => unif (T s → F2)) mix
    (fun t => .pi fun j => .cases (fun s => j s ∈ special s) (.const _) (Easy.id.apply j))
    (names.mono fun s names => ex_of_onto (mix s) (fun _ _ _ _ => funext fun j => ?_) fun c => ?_)).of_alike
    (.of_eventually_eq (names.mono fun s names => ?_))
  · by_cases h : j ∈ special s <;> simp [mix, h]
  · obtain ⟨t, ht⟩ := names c
    exact ⟨t, c, funext fun j => ite_eq_right_iff.2 (ht j)⟩
  · same_law φ
    draw k from N.key s
    obtain ⟨t₀, ht⟩ := names (N.row added s k (x₀ s))
    rw [ex_sumElim, Law.ex_comm]
    refine (ex_shift t₀ _).trans <| Law.ex_congr _ fun t => Law.ex_congr _ fun a => Law.ex_congr _ fun x =>
      congrArg (fun y => φ ((x, b s k), y)) (funext fun j => ?_)
    rw [Pi.add_apply, vecMul_columns]
    by_cases h : j ∈ special s
    · simp only [mix, h, ite_true, Pi.add_apply, ht j h, row, merge, not_true, ite_false, LinearBits.add_add_cancel_right]
    · simp [mix, row, merge, h, mt (@subset s j) h]

variable [Few D] [Few T] [Few I]

/-- The whole matrix `A F + Ξ`, if the support of `e` is among the special columns. -/
theorem fills {e : ∀ s, C s → F2} (inside : ∀ s, ∀ j ∉ special s, e s j = 0) :
    Fills (fun s => D s ⊕ T s)
      (fun s => ((N.key s).iid (I s)).bind fun k =>
        law fun x : C s → N.Input s => of fun i => N.row added s (k i) x) e := by
  classical
  refine ⟨fun s => (unif _).bind fun x₀ => ((N.key s).iid (I s)).bind fun k => law fun x : C s → N.Input s =>
    (N.columns special name s x, of fun i => N.row added s (k i) (N.merge special s x₀ x)), fun s => ?_, fun S => ?_⟩
  · same_law φ
    exact (Law.ex_congr _ fun k => ex_unif_split (· ∉ special s) _).trans (Law.ex_comm _ _ _)
  -- once the special inputs are fixed, an entry of `Ξ e` is one bit about the key of its row
  simp only [Law.bind_bind]
  refine Alike.bind _ fun x₀ _ => ?_
  let noise (s) (k : N.Key s) (x : C s → N.Input s) := N.row added s k (N.merge special s (x₀ s) x)
  let leak (s) (k : N.Key s) := N.row added s k (x₀ s) ⬝ᵥ e s
  have leak_eq (s) (k : I s → N.Key s) (x) : (of fun i => noise s (k i) x) *ᵥ e s = fun i => leak s (k i) :=
    funext fun i => Finset.sum_congr rfl fun j _ => by
      by_cases h : j ∈ special s
      · simp [noise, row, merge, h]
      · simp [inside s j h]
  have easy_noise (k : ∀ s, N.Key s) : Easy fun s => noise s (k s) := N.easy_row added special x₀ k
  have easy_columns := N.easy_columns special name
  -- the rows have independent keys, so those in `S` can be replaced one at a time
  have all := Alike.shared (J := I) (fun s => unif (C s → N.Input s))
    (key := fun s _ => (N.key s).prod (unif (D s ⊕ T s → F2))) (key' := fun s _ => (N.key s).prod (unif (C s → F2)))
    (F := fun s i k x => (leak s k.1, (if S s i then k.2 ᵥ* N.columns special name s x else 0) + noise s k.1 x))
    (F' := fun s i k x => (leak s k.1, (if S s i then k.2 else 0) + noise s k.1 x))
    (fun i k => (Easy.const _).prodMk
      ((Easy.cases (fun s => S s (i s)) (easy_vecMul (.const _) easy_columns) (.const _)).add (easy_noise _)))
    (fun i k => (Easy.const _).prodMk ((Easy.const _).add (easy_noise _))) fun i test easy => by
      refine (Alike.map (N.hidden_row subset names x₀ leak)
        (Easy.id.fst.fst.prodMk (Easy.id.fst.snd.prodMk Easy.id.snd)) test easy).mono fun s => ?_
      by_cases h : S s (i s)
      · simp only [h, ite_true]
        refine (congrArg (fun π : Law _ => |_ - π.pr (test s · = 1)|) ?_).le
        same_law φ
        simp only [Law.ex_const]
        exact Law.ex_congr _ fun k => (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun x =>
          (ex_shift (noise s k x) fun y => φ (x, leak s k, y)).symm
      · refine le_trans (le_of_eq ?_) (abs_nonneg _)
        simp only [h, ite_false, Law.prod_bind, Law.bind_const, sub_self, abs_zero]
  -- it remains to put the rows together
  refine (all.map (f := fun s p => (N.columns special name s p.1, fun i => (p.2 i).1, of fun i => (p.2 i).2))
    ((easy_columns.comp Easy.id.fst).prodMk ((Easy.pi fun i => (Easy.id.snd.apply i).fst).prodMk
      (.matrix fun i j => (Easy.id.snd.apply i).snd.apply j)))).congr (fun s => ?_) fun s => ?_
  all_goals
    rw [Law.pi_prod, ← unif_pi]
    same_law φ
    refine Law.ex_congr _ fun k => (Law.ex_comm _ _ _).trans <| Law.ex_congr _ fun A => Law.ex_congr _ fun x =>
      congrArg φ (Prod.ext rfl (Prod.ext (leak_eq s k x) (Matrix.ext fun i j => ?_)))
    refine congrArg (· + noise s (k i) x j) ((keep_mul _ _ _ _).trans ?_)
    split_ifs <;> rfl

end SparseNoise

/-- **Lemma 14.1,** for matrices. -/
theorem exists_noiseFills {E : Secure} (M : Masks E) (few : FewChecks) : ∃ K, NoiseFills K := by
  classical
  obtain ⟨K, size⟩ : ∃ K, UpTo K fun s => card (few.Col s × Errors.Mon M s) := Few.card _
  refine ⟨K + 3, fun n => ?_⟩
  obtain ⟨N⟩ := exists_sparseNoise M few n
  refine ⟨fun s => (Fin (2 ^ ((n + 1) * s)) ⊕ few.Col s × Errors.Mon M s) ⊕ Fin (2 ^ ((n + 1) * s)), inferInstance,
    inferInstance, ?_, fun I C _ _ _ _ added few_added => ⟨fun s => ((N.key s).iid (I s)).bind fun k =>
      law fun x : C s → N.Input s => of fun i => N.row added s (k i) x, N.rare.mono fun s rare i j => ?_,
      fun s Ξ hΞ i j hj => ?_, fun e sparse => ?_⟩⟩
  · simp only [Fintype.card_sum]
    exact (((UpTo.fin (n + 1)).add size).add (.fin (n + 1))).weaken
  · rw [Law.pr_bind]
    refine Law.ex_le_const_support _ fun k hk => le_trans ?_ (rare (k i) (Law.mem_support_pi.1 hk i))
    rw [pr_law, ← pr_unif_comp (law_apply (K := fun _ => N.Input s) j)]
    exact Law.pr_mono _ fun x h zero => h (ite_eq_left_iff.2 fun _ => zero)
  · obtain ⟨k, -, hΞ⟩ := Law.mem_support_bind.1 hΞ
    obtain ⟨x, rfl⟩ := mem_support_law.1 hΞ
    exact ite_eq_left hj
  · let special (s) : Finset (C s) := added s ∪ Finset.univ.filter (e s · ≠ 0)
    obtain ⟨name, inj⟩ := exists_injective (A := fun s => special s) (B := fun s => Fin (2 ^ ((n + 1) * s))) (by
      simp only [Fintype.card_coe, Fintype.card_fin]
      exact ((few_added.add sparse).of_le fun s => Finset.card_union_le _ _).weaken)
    refine N.fills (special := special) (name := fun s j => if h : j ∈ special s then name s ⟨j, h⟩ else 0)
      (fun _ => Finset.subset_union_left) (inj.mono fun s inj c => ⟨extend (name s) (c ·) 0, fun j hj => ?_⟩)
      fun s j hj => by_contra fun h => hj (Finset.mem_union_right _ (by simpa using h))
    simp only [dite_eq_left hj, inj.extend_apply]

end CipherToDecoding.Rates
