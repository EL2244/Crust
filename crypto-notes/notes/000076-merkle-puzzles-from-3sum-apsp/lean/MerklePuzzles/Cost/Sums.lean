import MerklePuzzles.Cost.Fast

/-! # Sums and quantifiers over `n ^ o(1)` terms, and linear algebra in such dimensions, are local -/

noncomputable section
namespace MerklePuzzles.Local

variable [Scale] [Model] {I J X Y Z : ℕ → Type} [∀ N, Stored (X N)]
  [∀ N, Stored (I N)] [∀ N, Numbered (I N)] [Index I] [Few I] [∀ N, Stored (J N)] [∀ N, Numbered (J N)] [Index J]

@[locality] theorem sum {_ : ∀ N, Fintype (I N)} {u : ∀ N, X N → I N → ℕ} (h : Local u) :
    Local fun N x => ∑ i, u N x i :=
  (Fast.total (I := I)).toLocal.comp h

section
variable {p : ∀ N, X N → I N → Prop}

@[locality] theorem card {_ : ∀ N, Fintype (I N)} {_ : ∀ N x, DecidablePred (p N x)} (h : Local p) :
    Local fun N x => (Finset.univ.filter (p N x)).card :=
  formula (fun N x => ∑ i, if p N x i then 1 else 0) fun _ _ => (Finset.card_filter ..).symm

@[locality] protected theorem «forall» (h : Local p) : Local fun N x => ∀ i, p N x i := by
  classical
  have (N : ℕ) : Fintype (I N) := Fintype.ofEquiv _ number.symm
  exact formula (fun N x => (Finset.univ.filter fun i => ¬ p N x i).card = 0) fun _ _ => by
    simp [Finset.filter_eq_empty_iff]

@[locality] protected theorem «exists» (h : Local p) : Local fun N x => ∃ i, p N x i :=
  formula (fun N x => ¬ ∀ i, ¬ p N x i) fun _ _ => by simp

end

@[locality] theorem pi_eq {f g : ∀ N, X N → I N → Y N} (h : Local fun N x i => f N x i = g N x i) :
    Local fun N x => f N x = g N x := h.forall.of_iff fun _ _ => funext_iff.symm

@[locality] theorem prod_eq {f g : ∀ N, X N → Y N × Z N}
    (h : Local fun N x => (f N x).1 = (g N x).1 ∧ (f N x).2 = (g N x).2) :
    Local fun N x => f N x = g N x := h.of_iff fun _ _ => Prod.ext_iff.symm

@[locality] theorem pi_sum {A : ℕ → Type} {_ : ∀ N, Fintype (A N)} [∀ N, Stored (Y N)] [∀ N, AddCommMonoid (Y N)]
    {f : ∀ N, X N → A N → J N → Y N} (h : Local fun N x j => ∑ i, f N x i j) : Local fun N x => ∑ i, f N x i :=
  h.of_eq fun _ _ => funext fun _ => (Finset.sum_apply ..).symm

variable {q : ℕ → ℕ} [Param q] [∀ N, NeZero (q N)]

@[locality] theorem zmod_sum {_ : ∀ N, Fintype (I N)} {z : ∀ N, X N → I N → ZMod (q N)} (h : Local z) :
    Local fun N x => ∑ i, z N x i :=
  formula (fun N x => ((∑ i, (z N x i).val : ℕ) : ZMod (q N))) fun _ _ => by
    simp only [Nat.cast_sum, ZMod.natCast_zmod_val]

@[locality] protected theorem dotProduct {_ : ∀ N, Fintype (I N)} {y z : ∀ N, X N → I N → ZMod (q N)} (hy : Local y)
    (hz : Local z) : Local fun N x => dotProduct (y N x) (z N x) :=
  formula (fun N x => ∑ i, y N x i * z N x i) fun _ _ => rfl

@[locality] theorem mulVec {_ : ∀ N, Fintype (I N)} {A : ∀ N, X N → Matrix (J N) (I N) (ZMod (q N))}
    {z : ∀ N, X N → I N → ZMod (q N)} (hA : Local A) (hz : Local z) : Local fun N x => (A N x).mulVec (z N x) :=
  formula (fun N x j => ∑ i, A N x j i * z N x i) fun _ _ => rfl

@[locality] theorem vecMul {_ : ∀ N, Fintype (I N)} {A : ∀ N, X N → Matrix (I N) (J N) (ZMod (q N))}
    {z : ∀ N, X N → I N → ZMod (q N)} (hz : Local z) (hA : Local A) : Local fun N x => Matrix.vecMul (z N x) (A N x) :=
  formula (fun N x j => ∑ i, z N x i * A N x i j) fun _ _ => rfl

end MerklePuzzles.Local
