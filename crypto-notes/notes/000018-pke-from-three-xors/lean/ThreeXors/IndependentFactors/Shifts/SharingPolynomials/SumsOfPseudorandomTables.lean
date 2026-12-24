import ThreeXors.IndependentFactors.Share.HidingInOneStep
import ThreeXors.IndependentFactors.Shifts.SharingPolynomials.ClassesAndUniformSums

/-! # Sums of tables that look uniform

The general hybrids behind (Share hiding) in Theorem 23.35. A sum of independent tables that look uniform in their
spaces looks uniform in the sum of these spaces, and hides any member of it (`indist_fiberSum`, `indist_add_sum`). In a
pair of split masks with opposite sides, one always looks uniform and hides the other (`indist_two_masks`). -/

noncomputable section

set_option synthInstance.maxSize 512

namespace Pke.IndependentFactors

open Pke.Keys Classical

variable {X A L : Type} [Finite X] [Fintype A] [Finite L] {s : ℕ} {W : A → Keys.Sub X}

/-- Independent uniform tables, summed over the fibers of a map, give independent tables that are uniform in the sums of
the spaces. -/
theorem law_fiberSum (g : A → L) (W : A → Keys.Sub X) :
    (law fun (t : ∀ i, W i) l => ∑ i with g i = l, (t i : Table X)) =
      law fun (u : ∀ l, (⨆ (i) (_ : g i = l), W i : Keys.Sub X)) l => (u l : Table X) := by
  rw [unifOn_pi]
  refine law_eq_unifOn (AddMonoidHom.mk' (fun (t : ∀ i, W i) l => ∑ i with g i = l, (t i : Table X))
    fun _ _ => funext fun c => Finset.sum_add_distrib) fun y => ⟨fun hy => ?_, ?_⟩
  · have split (l) : ∃ t : ∀ i, W i, ∑ i with g i = l, (t i : Table X) = y l := by
      simpa using (Submodule.mem_iSup_finset_iff_exists_sum (s := {i | g i = l}) _ (y l)).1
        (by simpa using hy l trivial)
    choose t ht using split
    refine ⟨fun i => t (g i) i, funext fun l => .trans (Finset.sum_congr rfl fun i hi => ?_) (ht l)⟩
    simp only [(Finset.mem_filter.1 hi).2]
  · rintro ⟨t, rfl⟩ l -
    exact sum_mem fun i hi => Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hi).2 (t i).2)

variable {K K' B : A → Type} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] [∀ i, Finite (K' i)] [∀ i, Nonempty (K' i)]
  [∀ i, Bits (B i)] {v : ∀ i, K i → Table X} {e : A → ℝ}

/-- The same for tables `v i` that only look uniform, each given a string `w i` from its own experiment. The sums look
uniform given all the strings. -/
theorem indist_fiberSum (g : A → L) {V : L → Keys.Sub X} (hV : ∀ l, V l = ⨆ (i) (_ : g i = l), W i)
    {w : ∀ i, K i → B i} {w' : ∀ i, K' i → B i}
    (h : ∀ i, (law fun k => (v i k, w i k)) ≈[s, e i] law fun p : W i × K' i => ((p.1 : Table X), w' i p.2)) :
    (law fun k : ∀ i, K i => (fun l => ∑ i with g i = l, v i (k i), fun i => w i (k i))) ≈[s, ∑ i, e i]
      law fun p : (∀ l, V l) × ∀ i, K' i => (fun l => (p.1 l : Table X), fun i => w' i (p.2 i)) := by
  obtain rfl := funext hV
  -- replace the experiments one at a time, since the view is 1-local in each
  have main := Indist.pi_shift h (Φ := fun y => (fun l => ∑ i with g i = l, (y i).1, fun i => (y i).2)) fun y i => by
    have split (a : Table X × B i) : (fun j => (Function.update y i a j).1) = Function.update (fun j => (y j).1) i a.1 ∧
        (fun j => (Function.update y i a j).2) = Function.update (fun j => (y j).2) i a.2 := by
      constructor <;> funext j <;> by_cases hj : j = i <;> first | (subst hj; simp) | simp [hj]
    simp only [split]
    refine .prodMk (.pi fun l => ?_) (IsProj.isShift (by fun_prop))
    by_cases h : g i = l
    · simp only [Finset.sum_update_of_mem (show i ∈ ({i | g i = l} : Finset A) by simpa)]
      fun_prop
    · simp only [Finset.sum_update_of_notMem (show i ∉ ({i | g i = l} : Finset A) by simpa)]
      fun_prop
  -- the sums of the uniform tables are uniform
  convert main using 1
  rw [← law_equiv (Equiv.arrowProdEquivProdArrow _ (fun i => W i) K').symm, law_prod', law_prod']
  refine Law.bind_congr _ fun k => ?_
  simpa using law_comp_congr (law_fiberSum g W).symm fun u => (u, fun i => w' i (k i))

/-- A sum of independent tables that look uniform hides any table `d` in the sum of their spaces. -/
theorem indist_add_sum (h : ∀ i, law (v i) ≈[s, e i] law fun t : W i => (t : Table X)) {d : Table X}
    (hd : d ∈ ⨆ i, W i) : (law fun k : ∀ i, K i => d + ∑ i, v i (k i)) ≈[s, ∑ i, e i]
      law fun u : (⨆ i, W i : Keys.Sub X) => (u : Table X) := by
  have := Fintype.ofFinite X
  rw [← law_comp (law_add_left (⟨d, hd⟩ : (⨆ i, W i : Keys.Sub X)))]
  simp only [Submodule.coe_add]
  rw [← law_comp_congr (law_sum_iSup W) (d + ·)]
  refine Indist.pi_shift h (Φ := fun y => d + ∑ i, y i) fun y i => ?_
  simp only [Finset.sum_update_of_mem (Finset.mem_univ i)]
  fun_prop

/-- Two masks with the same space, whose views are taken at the sides `β + i`. The one that is seen at the side 1 looks
uniform, and hides both the other mask and any table `d` in that space. -/
theorem indist_two_masks {W : F2 → Keys.Sub X} {V : Keys.Sub X} (hW : ∀ i, W i = V) {K K' : F2 → Type} {B : Type}
    [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] [∀ i, Finite (K' i)] [∀ i, Nonempty (K' i)] [Bits B]
    {m : ∀ i, K i → Table X} {w : ∀ i, K i → B} {w' : ∀ i, K' i → B} (hm : ∀ i k, m i k ∈ W i) {β : F2} {ε : ℝ}
    (h : ∀ i, (law fun k => ((β + i) • m i k, w i k)) ≈[s, ε]
      law fun q : W i × K' i => ((β + i) • (q.1 : Table X), w' i q.2)) {d : Table X} (hd : d ∈ V) :
    (law fun k : ∀ i, K i => (d + ∑ i, m i (k i), fun i => w i (k i))) ≈[s, 2 * ε]
      law fun q : V × ∀ i, K' i => ((q.1 : Table X), fun i => w' i (q.2 i)) := by
  obtain rfl : W = fun _ => V := funext hW
  have sum (φ : F2 → Table X) : ∑ t, φ t = φ β + φ (β + 1) := by
    rcases F2.eq_zero_or_one β with rfl | rfl
    exacts [F2.sum_univ φ, (F2.sum_univ φ).trans (add_comm _ _)]
  let Φ (y z : B) (i : F2) : B := if i = β then y else z
  have pair (φ : F2 → B) : φ = Φ (φ β) (φ (β + 1)) := funext fun i => by
    rcases F2.eq_zero_or_one β with rfl | rfl <;> rcases F2.eq_zero_or_one i with rfl | rfl <;> rfl
  -- replace the view of the mask `β + 1`, whose uniform table absorbs `d` and the other mask
  have second : (law fun k : K β × K (β + 1) => (d + (m β k.1 + m (β + 1) k.2), Φ (w β k.1) (w (β + 1) k.2))) ≈[s, ε]
      law fun p : K β × V × K' (β + 1) => ((p.2.1 : Table X), Φ (w β p.1) (w' (β + 1) p.2.2)) :=
    Indist.law_prod fun k => by
      have live := h (β + 1)
      simp only [← add_assoc, ZModModule.add_self, zero_add, one_smul] at live ⊢
      rw [← law_comp_fst fun _ => law_add_left (⟨d + m β k, add_mem hd (hm β k)⟩ : V)]
      exact live.map_shift (f := fun y => (d + m β k + y.1, Φ (w β k) y.2)) (by unfold Φ; fun_prop)
  -- only the string of the mask `β` is left, and is replaced too
  have first : (law fun p : K β × V × K' (β + 1) => ((p.2.1 : Table X), Φ (w β p.1) (w' (β + 1) p.2.2))) ≈[s, ε]
      law fun p : K' β × V × K' (β + 1) => ((p.2.1 : Table X), Φ (w' β p.1) (w' (β + 1) p.2.2)) :=
    Indist.law_prod' fun q => by
      have dead := (h β).map_proj (f := fun y => ((q.1 : Table X), Φ y.2 (w' (β + 1) q.2))) (by unfold Φ; fun_prop)
      rwa [law_map, law_map, law_snd fun k => ((q.1 : Table X), Φ (w' β k) (w' (β + 1) q.2))] at dead
  have both := second.trans first
  rw [law, ← law_pair_bit (C := K) β, law_map, law_left_comm, ← law_comp_snd fun _ => law_pair_bit (C := K') β] at both
  rw [two_mul]
  convert both using 4 with k q
  exacts [congrArg _ (sum _), pair _, pair _]

end Pke.IndependentFactors
