import DecodingToLWE.ShortLists.Disguises

/-! # Selectors (Definition 10.4 and Lemma 10.5)

A selector turns any list of vectors `τ z` into a matrix that looks uniform. For each `z` it has a few columns that add up to
`τ z`, apart from a fixed shift and a combination of the columns of the low-rank noise.

The entry `τ z` is hidden once for each bit of `z`, by column `z` of a disguise. There are two disguises for each bit, one for
each of its values. Uncovering one entry gives away one disguise of each pair. Any other entry differs in some bit, so it is still
hidden by the other disguise of that pair.

The type `V` indexes the entries of the list, and `Λ` the bits of an index. -/

noncomputable section
namespace DecodingToLWE.MoreRows
open Classical
local prefix:max "#" => Fintype.card
variable {G R u ρ V Λ I J : Type} [Fintype Λ] (bits : V ↪ (Λ → Bool))

/-- The columns of a selector matrix: one for each entry, and those of the matrices in the lists of the disguises. -/
abbrev Column (V Λ I J : Type) := V ⊕ (Λ × I) × J × V

/-- **The selector matrix**, from the shift `σ` and the visible parts `d l β` of the disguises. The disguise `(l, β)` serves the
entries whose bit `l` is `β`. -/
def assemble [AddCommGroup G] (τ : V → G) (σ : G) (d : Λ → Bool → (I × J → V → G) × (V → G)) : Column V Λ I J → G :=
  Sum.elim (fun z => σ + τ z - ∑ l, (d l (bits z l)).2 z) fun c => (d c.1.1 (bits c.2.2 c.1.1)).1 (c.1.2, c.2.1) c.2.2

/-- The column of the entry `z`, and column `z` of each summand that hides it. These lie in different blocks of the matrix. -/
def selection (z : V) (choice : Λ → I → J) : Option (Λ × I) → Column V Λ I J
  | none => .inl z
  | some b => .inr (b, choice b.1 b.2, z)

/-- What is drawn for a selector. -/
structure Selector (R u ρ V Λ I J : Type) where
  shift : u → R
  disguise : Λ → Bool → Disguise R u ρ V I J

namespace Selector
variable [CommRing R] [Fintype ρ] [Fintype I] (s : Selector R u ρ V Λ I J)

/-- The paper's M. -/
def matrix (τ : V → u → R) : Column V Λ I J → u → R := assemble bits τ s.shift fun l β => (s.disguise l β).visible

/-- The paper's sel(z). -/
def select (z : V) : Option (Λ × I) → Column V Λ I J := selection z fun l => (s.disguise l (bits z l)).choice

/-- The shift, and the columns of all matrices L. -/
def leftovers : Option (Λ × Bool × I × ρ) → u → R
  | none => s.shift
  | some (l, β, i, k) => (((s.disguise l β).noise i).left · k)

/-- **Lemma 10.5 (a).** The summands of the disguises cancel, so the selected columns add up to `τ z` and a combination of the
leftovers. -/
theorem sum_selected (τ : V → u → R) (z : V) {W : Submodule R (u → R)} (contains : ∀ k, s.leftovers k ∈ W) :
    ∑ b, s.matrix bits τ (s.select bits z b) - τ z ∈ W := by
  have cancel : ∑ b, s.matrix bits τ (s.select bits z b) - τ z = s.leftovers none -
      ∑ l, ∑ i, ∑ k, ((s.disguise l (bits z l)).noise i).right k z • s.leftovers (some (l, bits z l, i, k)) := by
    funext a
    simp only [Fintype.sum_option, Fintype.sum_prod_type, matrix, assemble, select, selection, leftovers, Disguise.visible,
      Factors.column, Matrix.mul_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, mul_comm (Factors.right _ _ _)]
    abel
  rw [cancel]
  exact W.sub_mem (contains _) (W.sum_mem fun _ _ => W.sum_mem fun _ _ => W.sum_mem fun _ _ => W.smul_mem _ (contains _))

end Selector

/-! ## The matrix looks uniform -/

section
variable [AddCommGroup G] [Finite G] [Fintype V] [Fintype I] [Fintype J] (z : V)

/-- The shift `σ` randomizes the entry `z`, and any other entry is randomized by `Y l` for a bit `l` in which it differs from
`z`. -/
theorem entries_uniform (f : (V → G) → ℝ) : ((unif (Λ → V → G)).ex fun Y => (unif G).ex fun σ =>
    f fun v => σ - ∑ l, if bits v l = bits z l then 0 else Y l v) = (unif _).ex f := by
  refine (ex_unif_pair _).symm.trans (ex_unif_onto
    (fun (x : (Λ → V → G) × G) v => x.2 - ∑ l, if bits v l = bits z l then 0 else x.1 l v)
    (fun x y => ?additive) (fun w => ?onto) f)
  case additive =>
    funext v
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← add_sub_add_comm, ← Finset.sum_add_distrib, ite_add_ite, add_zero]
  case onto =>
    have reach (v : V) : ∃ y : Λ → G, (∑ l, if bits v l = bits z l then 0 else y l) = w z - w v := by
      by_cases same : v = z
      · exact ⟨0, by simp [same]⟩
      obtain ⟨l, differs⟩ := Function.ne_iff.1 (bits.injective.ne same)
      refine ⟨Pi.single l (w z - w v), (Fintype.sum_eq_single l ?_).trans ?_⟩ <;> simp +contextual [differs]
    choose y reach using reach
    exact ⟨(fun l v => y v l, w z), funext fun v => by simp only [reach, sub_sub_cancel]⟩

/-- Suppose that of each pair of disguises, the one that does not serve `z` is uniform. Then so is the selector matrix, whatever
the sums `known F` of the others may be. -/
theorem assemble_uniform (τ : V → G) (known : (Λ → I × J → V → G) → Λ → V → G) (f : (Column V Λ I J → G) → ℝ) :
    ((unif (Λ → I × J → V → G)).ex fun F => (unif (Λ → I × J → V → G)).ex fun F' => (unif (Λ → V → G)).ex fun Y =>
      (unif G).ex fun σ => f (assemble bits τ σ fun l β => if β = bits z l then (F l, known F l) else (F' l, Y l))) =
      (unif _).ex f := by
  -- The columns outside the first block are distinct columns of `F` and `F'`.
  let others (F : (Λ → I × J → V → G) × (Λ → I × J → V → G)) (c : (Λ × I) × J × V) :=
    (if bits c.2.2 c.1.1 = bits z c.1.1 then F.1 else F.2) c.1.1 (c.1.2, c.2.1) c.2.2
  have blocks F F' (Y : Λ → V → G) σ : (assemble bits τ σ fun l β => if β = bits z l then (F l, known F l) else (F' l, Y l)) =
      Sum.elim ((fun v => τ v - ∑ l, if bits v l = bits z l then known F l v else 0) +
        fun v => σ - ∑ l, if bits v l = bits z l then 0 else Y l v) (others (F, F')) := by
    ext (v | c) <;> simp only [assemble, others, Sum.elim_inl, Sum.elim_inr]
    · rw [Pi.add_apply, ← add_sub_add_comm, ← Finset.sum_add_distrib, add_comm σ]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by split <;> simp)
    · split <;> rfl
  have onto : Function.Surjective others := fun y =>
    ⟨(fun l p v => y ((l, p.1), p.2, v), fun l p v => y ((l, p.1), p.2, v)), by simp only [others, ite_self]⟩
  rw [ex_unif_elim f, ex_comm (unif (V → G)),
    ← ex_unif_onto others (fun _ _ => funext fun c => by simp only [others, Pi.add_apply]; split <;> rfl) onto, ex_unif_pair]
  simp only [blocks]
  exact ex_congr fun F => ex_congr fun F' =>
    (entries_uniform bits z fun x => f (Sum.elim (_ + x) _)).trans (ex_add_unif _ fun x => f (Sum.elim x _))

end

/-- Of two independent samples, either may be drawn first. -/
theorem iid_bool {α : Type} (ν : Law α) (b : Bool) :
    iid ν Bool = ν >>= fun x => ν >>= fun y => pure fun β => if β = b then x else y := ext_ex fun f => by
  refine (ex_pi_again _ b f).trans (ex_congr fun x => (ex_pi_again _ (!b) _).trans (ex_congr fun y => ?_))
  exact (ex_congr fun _ => congrArg f (funext fun β => by cases b <;> cases β <;> simp)).trans
    (ex_const _ (f fun β => if β = b then x else y))

namespace Selector
variable [CommRing R] [Finite R] [Fintype u] [Fintype ρ] [Fintype V] [Fintype I] [Fintype J] [Nonempty J] {K a : ℕ}

variable (Λ I J) in
/-- The disguises and the shift are independent. -/
def law (𝓛 : Law (Factors R u ρ V)) : Law (Selector R u ρ V Λ I J) := do
  let disguise ← iid (iid (Disguise.law I J 𝓛) Bool) Λ
  let shift ← unif (u → R)
  pure ⟨shift, disguise⟩

/-- **Lemma 10.5 (b).** The selector matrix is pseudorandom, even given the columns that are selected for one entry `z`. -/
theorem pseudorandom [Subroutines] [Arith (gates (K ^ 4)) R] {𝓛 : Law (Factors R u ρ V)}
    (disguises : (Disguise.visible <$> Disguise.law I J 𝓛) ≈[K ^ (a + 300)] unif _) (τ : V → u → R) (z : V) (two : 2 ≤ K)
    (hu : #u ≤ K) (hV : #V ≤ K) (hΛ : #Λ ≤ K) (hI : #I ≤ K) (hJ : #J ≤ K) :
    (law Λ I J 𝓛 >>= fun s => pure (s.matrix bits τ, s.select bits z)) ≈[K ^ a]
      (law Λ I J 𝓛 >>= fun s => unif _ >>= fun U => pure (U, s.select bits z)) := by
  -- The reduction knows the disguises that serve `z`, and takes the others from its challenge.
  have others := Alike.pi (a := a + 100) (fun _ : Λ => disguises) (by poly) (by sized)
  refine (Alike.mixture (iid (Disguise.law I J 𝓛) Λ) fun known => others.bind (fun d => unif (u → R) >>= fun σ =>
      pure (assemble bits τ σ fun l β => if β = bits z l then (known l).visible else d l, selection z fun l => (known l).choice))
    (by unfold assemble; wire; sized)).hard (fun f => ?_) fun f => ?_
  all_goals
    rw [law, show iid (iid (Disguise.law I J 𝓛) Bool) Λ = _ from congrArg pi (funext fun l => iid_bool _ (bits z l))]
    simp only [matrix, select, ← joint_unif, joint, iid, pi_bind, pi_map, pi_pure, pi_unif, ex_bind, ex_map, ex_pure, ite_true,
      apply_ite Disguise.visible, ex_const]
  simp only [Disguise.law, pi_bind, pi_pure, pi_unif, ex_bind, ex_pure, ex_const (unif _)]
  exact ex_congr fun choice => ex_congr fun noise =>
    assemble_uniform bits z τ (fun F l => (Disguise.visible ⟨F l, choice l, noise l⟩).2) fun U => f (U, selection z choice)

end Selector
end DecodingToLWE.MoreRows
