import SecretSBoxes.Basic

/-!
# Samples as equations (Lemma 8.3)

Start from the tag `y` of a message and run the chain backwards as far as the second word. The sample then reads

    x₂ = S x₁ + Q u,    where u = (y, xᵣ, …, x₃)

and `Q` is the MAC under the inverse S-box. The *point* `(x₁, u)` determines the message, so it is uniform.

Messages have `n + 2` words here, and are numbered from 0.
-/

noncomputable section
namespace SecretSBoxes.Mac
variable {n w : ℕ}

/-- The state that the words `z` lead to from the state `t`. -/
def chain (S : Table w) (t : Word w) (z : Message n w) : Word w := Fin.foldl n (fun state i => S (state + z i)) t

theorem tag_eq_chain (S : Table w) (x : Message n w) : tag S x = chain S 0 x := rfl

@[simp] theorem chain_nil (S : Table w) (t : Word w) (z : Message 0 w) : chain S t z = t := by simp [chain]

theorem chain_first (S : Table w) (t : Word w) (z : Message (n + 1) w) :
    chain S t z = chain S (S (t + z 0)) fun i : Fin n => z i.succ := by simp only [chain, Fin.foldl_succ]

theorem chain_last (S : Table w) (t : Word w) (z : Message (n + 1) w) :
    chain S t z = S (chain S t (fun i : Fin n => z i.castSucc) + z (Fin.last n)) := by
  simp only [chain, Fin.foldl_succ_last]

/-- A chain, run backwards, is a chain under the inverse S-box. -/
theorem chain_backwards (S : SBox w) (a y : Word w) (z : Message n w) :
    chain S (S a) z = y ↔ a = chain S.symm (S.symm y) fun i => z i.rev := by
  induction n generalizing a with
  | zero => simp [Equiv.eq_symm_apply]
  | succ n ih =>
    rw [chain_first, ih, chain_last, Equiv.eq_symm_apply, add_comm, Word.add_eq_iff, add_comm]
    simp only [Fin.rev_castSucc, Fin.rev_last]

/-- The point `(x₁, (y, xᵣ, …, x₃))` of a message `x` with the tag `y`. -/
def point (x : Message (n + 2) w) (y : Word w) : Word w × Message (n + 1) w :=
  (x 0, Fin.cons y fun i : Fin n => x i.rev.succ.succ)

/-- A tag is an equation for one entry of the table. -/
theorem tag_eq_iff (S : SBox w) (x : Message (n + 2) w) (y : Word w) :
    tag S x = y ↔ x 1 = S (point x y).1 + tag S.symm (point x y).2 := by
  rw [tag_eq_chain, chain_first, chain_first, chain_backwards, Word.add_eq_iff, tag_eq_chain, chain_first]
  simp only [point, zero_add, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem point_injective (S : SBox w) : Function.Injective fun x : Message (n + 2) w => point x (tag S x) := by
  intro x x' (same : point x _ = point x' _)
  funext i
  refine Fin.cases (congrArg Prod.fst same) (Fin.cases ?_ fun j => ?_) i
  · show x 1 = x' 1
    rw [(tag_eq_iff S x _).1 rfl, (tag_eq_iff S x' _).1 rfl, same]
  · simpa [point] using congrArg (fun p => p.2 j.rev.succ) same

/-- The point of a sample is uniform. -/
theorem point_uniform (S : SBox w) :
    (law fun x : Message (n + 2) w => point x (tag S x)) = unif (Word w × Message (n + 1) w) :=
  law_bijective <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨point_injective S, by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ' _ (n + 1)]⟩

/-- The points of samples. -/
abbrev Point (n w : ℕ) : Type := Word w × Message (n + 1) w

/-- The secret function `S x₁ + Q u`: one lookup plus a chain. -/
def secondWord (S : SBox w) (p : Point n w) : Word w := S p.1 + tag S.symm p.2

/-- A sample, rearranged as its point and its second word. -/
def asExample (sample : Message (n + 2) w × Word w) : Point n w × Word w := (point sample.1 sample.2, sample.1 1)

/-- Samples of the MAC are random examples of the secret function. -/
theorem samples_as_examples (S : SBox w) (M : ℕ) :
    ((samples (tag S) M).map fun (data : Data (n + 2) w M) i => asExample (data i)) = samples (secondWord S) M := by
  rw [samples_eq_iid, samples_eq_iid, ← Law.pi_map _ fun _ => asExample, law_map, ← law_comp (point_uniform S)]
  congr 2
  exact funext fun _ => law_congr fun x => Prod.ext rfl ((tag_eq_iff S x _).1 rfl)

end SecretSBoxes.Mac
