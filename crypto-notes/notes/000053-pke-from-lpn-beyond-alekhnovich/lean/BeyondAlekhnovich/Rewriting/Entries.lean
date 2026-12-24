import BeyondAlekhnovich.Conventions.Sums
import BeyondAlekhnovich.Conventions.Rules
import BeyondAlekhnovich.Conventions.Hybrid
import BeyondAlekhnovich.Conventions.RareErrors

/-!
# An array of LPN samples with cross terms

The hybrid argument and the count of errors behind the rewriting rule (Steps 2 and 4 of the proof of Lemma 11.1).
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- Let each entry `p` of an array be a different sample `place p = (j, z)`: sample number `z` of the LPN instance `j`.
The instances share their public vectors. The array stays pseudorandom if each entry also receives cross terms that
depend only on the errors of instances of higher levels. -/
theorem Hides.entries {κ Z J P : ℕ → Type} [∀ n, Fintype (κ n)] [∀ n, Fintype (Z n)] [∀ n, Fintype (J n)] [∀ n, Fintype (P n)]
    [PolyCard κ] [PolyCard Z] [PolyCard J] [PolyCard P] {η : ℕ → ℝ}
    (lpn : Hides (fun n => unif (κ n → Z n → F2)) fun n => bernoulliBits (Z n) (η n)) (place : ∀ n, P n → J n × Z n)
    (different : ∀ n, (place n).Injective) (level : ∀ n, J n → ℕ) (cross : ∀ n, (P n → F2) → P n → F2)
    (higher : ∀ n e e' p, (∀ q, level n (place n p).1 < level n (place n q).1 → e q = e' q) → cross n e p = cross n e' p)
    {Usual : ∀ n, (P n → F2) → Prop} {ε : ℕ → ℝ} (hε : Negligible ε)
    (rare : ∀ᶠ n in atTop, ((bernoulliBits (P n) (η n)).pr fun e => ¬Usual n e) ≤ ε n) :
    CanLookUniform fun n (g : κ n → Z n → F2) (T : P n → F2) => ∃ (s : J n → κ n → F2) (e : P n → F2), Usual n e ∧
      ∀ p, T p = combine g (s (place n p).1) (place n p).2 + e p + cross n e p := by
  let errors (n : ℕ) (a : J n → (κ n → F2) × (Z n → F2)) (p : P n) := (a (place n p).1).2 (place n p).2
  have one : LooksUniformGiven fun n => (unif (κ n → Z n → F2)).bind fun g =>
    ((unif (κ n → F2)).prod (bernoulliBits (Z n) (η n))).map fun a => (g, combine g a.1 + a.2) := lpn
  have all := LooksUniformGiven.triangular_shared (ι := J) one (d := 1)
    (fun n a => degLE_of_affine (.add (.sum _ fun i => .const_smul _ (.apply i)) (.const _))) level
    (fun n a j z => (place n).extend (cross n (errors n a)) 0 (j, z)) fun n a b j same => funext fun z => by
      by_cases used : ∃ p, place n p = (j, z)
      · obtain ⟨p, hp⟩ := used
        rw [← hp, (different n).extend_apply, (different n).extend_apply]
        exact higher n _ _ p fun q hq => congrArg (fun x => x.2 (place n q).2) (same _ (by rwa [hp] at hq))
      · rw [Function.extend_apply' _ _ _ used, Function.extend_apply' _ _ _ used]
  let select (n : ℕ) : (J n → Z n → F2) →ₗ[F2] P n → F2 :=
    F2.linearMap (.mk' (fun Y p => Y (place n p).1 (place n p).2) fun _ _ => rfl)
  have onto (n : ℕ) : Function.Surjective (select n) := fun T =>
    ⟨fun j z => (place n).extend T 0 (j, z), funext fun p => (different n).extend_apply T 0 p⟩
  refine .of_negligible (all.transform (d := 1) (fun _ g => g) (fun _ _ => 0) select (fun _ => degLE_of_affine .id)
    (fun _ => .const 0) (.of_forall onto)) hε (rare.mono fun n rare => le_trans ?_ rare)
  have independent : (((unif (κ n → F2)).prod (bernoulliBits (Z n) (η n))).iid (J n)).map (errors n) =
      bernoulliBits (P n) (η n) := by
    have noise := Law.pi_map (fun _ : J n => (unif (κ n → F2)).prod (bernoulliBits (Z n) (η n))) fun _ => Prod.snd
    simp only [Law.prod_map_snd] at noise
    refine Eq.trans ?_ (Law.pi_map_comp (fun _ => bernoulliBit (η n)) (different n))
    rw [Law.pi_uncurry]
    exact (congrArg (Law.map · fun x p => x (place n p).1 (place n p).2) noise).symm
  rw [← independent, Law.pr_map, Law.pr_bind]
  refine Law.ex_le_const _ fun g => ?_
  rw [Law.pr_map, Law.pr_map]
  exact Law.pr_mono _ fun a => mt fun usual => ⟨fun j => (a j).1, errors n a, usual, fun p =>
    (add_zero _).trans (congrArg (_ + ·) ((different n).extend_apply (cross n (errors n a)) 0 p))⟩

/-! ## Small blocks have few errors -/

section
open Finset
variable {α β α' β' γ : Type} [Fintype α] [Fintype α'] [DecidableEq β] [DecidableEq β'] [DecidableEq γ] {m m' : ℕ}

/-- The map `block` divides `α` into blocks of at most `m` elements. -/
def SmallBlocks (block : α → β) (m : ℕ) : Prop := ∀ b, #{x | block x = b} ≤ m

theorem SmallBlocks.of_card_le [Fintype β] (h : Fintype.card α ≤ Fintype.card β * m) :
    ∃ block : α → β, SmallBlocks block m := by
  obtain ⟨e⟩ : Nonempty (α ↪ β × Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨fun x => (e x).1, fun b => le_of_le_of_eq (card_le_card_of_injOn (t := univ) (fun x => (e x).2)
    (fun _ _ => by simp) fun x hx y hy same => e.injective (Prod.ext ?_ same)) (by simp)⟩
  exact (mem_filter.1 (mem_coe.1 hx)).2.trans (mem_filter.1 (mem_coe.1 hy)).2.symm

theorem SmallBlocks.prod {f : α → β} {g : α' → β'} (hf : SmallBlocks f m) (hg : SmallBlocks g m') (block : α × α' → γ)
    (left : γ → β) (right : γ → β') (h : ∀ x, f x.1 = left (block x) ∧ g x.2 = right (block x)) : SmallBlocks block (m * m') :=
  fun b => (card_le_card fun x hx => by
    obtain rfl := (mem_filter.1 hx).2
    simpa using h x).trans ((card_product _ _).trans_le (Nat.mul_le_mul (hf (left b)) (hg (right b))))

/-- If half an error is expected in a block, then hardly ever does a block have more than `ℓ`, in any of the copies
`i`. -/
theorem SmallBlocks.pr_crowded_le [Fintype β] {block : α → β} (h : SmallBlocks block m) {η : ℝ} (hη : 0 ≤ η)
    (rare : m * η ≤ 1 / 2) (ι : Type) [Fintype ι] (ℓ : ℕ) :
    ((bernoulliBits (ι × α) η).pr fun e => ¬∀ i b, #{x ∈ ({x | block x = b} : Finset α) | e (i, x) ≠ 0} ≤ ℓ) ≤
      Fintype.card (ι × β) * (1 / 2 ^ ℓ) := by
  refine (Law.pr_mono _ fun e crowded => ?_).trans (Law.pr_exists_le_card_mul_const _
    (E := fun (p : ι × β) (e : ι × α → F2) => ℓ ≤ #{x ∈ ({x | block x = p.2} : Finset α) | e (p.1, x) ≠ 0}) fun p => ?_)
  · simp only [not_forall, not_le] at crowded
    obtain ⟨i, b, many⟩ := crowded
    exact ⟨(i, b), many.le⟩
  · have one := pr_many_le (pr_error_le hη) {x | block x = p.2}
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h p.2)) hη).trans rare) ℓ
    rwa [Law.iid, ← Law.pi_map_comp (fun _ : ι × α => bernoulliBit η) (e := fun x => (p.1, x))
      fun _ _ h => congrArg Prod.snd h] at one

end

/-- An index of at most `h + a` digits falls into blocks of `a` digits, which are labelled by the points of a box. -/
theorem Index.exists_blocks {r h a : ℕ} (R : Index r) (le : r ≤ h + a) :
    ∃ block : ∀ n, R n → Fin h → Fin (n + 1), ∀ᶠ n in atTop, SmallBlocks (block n) (n ^ a) := by
  refine (Filter.skolem (P := fun n (block : R n → Fin h → Fin (n + 1)) => SmallBlocks block (n ^ a))).1
    ((eventually_gt_atTop 0).mono fun n pos => SmallBlocks.of_card_le ?_)
  simp only [Index.card, Fintype.card_fun, Fintype.card_fin]
  exact (Nat.pow_le_pow_right pos le).trans ((pow_add ..).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.le_succ h)))

end BeyondAlekhnovich
