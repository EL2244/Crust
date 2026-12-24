import DecodingToLWE.Preliminaries.Reductions.SeveralProblems

/-! # Making a secret regular (Lemma 7.2)

Suppose that the columns of a subset sum can be sorted into lists so that the solution uses at most one column of each list.
Fill up the lists with uniform columns. In a list that the solution might miss, take one of the new columns as a *spare*, and
add it to the other columns of the list and to the target. Now the target is a sum of exactly one column from each list: the
column of the solution if there is one, and the spare otherwise. A random rotation of each list makes its position uniform.

The paper permutes each list. A rotation does as well, so the positions in a list form a group `J`. The columns may also be
passed through a surjective homomorphism `π`, such as the deletion of rows. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card

namespace MakeRegular
variable {G H N I J : Type} [AddCommGroup G] [Finite G] [AddCommGroup H] [Finite H] [Fintype N] [Fintype I]
  [AddCommGroup J] [Fintype J] (π : G →+ H) (slot : N → I × J) (sp : I → Option J)

/-! ## The map -/

/-- Put the given column `n` in the place `slot n`, and take the other columns from a second matrix. -/
def fill (x : (N → G) × (I × J → H)) : I × J → H := Function.extend slot (π ∘ x.1) x.2

/-- The spare column of list `i`, which is at the position `sp i`. It is zero if the list has none. -/
def spare (b : I × J → H) (i : I) : H := (sp i).elim 0 fun j => b (i, j)

/-- Add each spare column to the other columns of its list. -/
def shear (b : I × J → H) : I × J → H := fun p => if sp p.1 = some p.2 then b p else b p + spare sp b p.1

/-- Rotate list `i` by `s i`. -/
def rotate (s : I → J) (b : I × J → H) : I × J → H := fun p => b (p.1, p.2 + s p.1)

/-- The reduction, which cuts an instance into lists. -/
def cut (x : (N → G) × G) : Law ((I × J → H) × H) := do
  let w ← unif (I × J → H)
  let b ← pure (fill π slot (x.1, w))
  let s ← unif (I → J)
  pure (rotate s (shear sp b), π x.2 + ∑ i, spare sp b i)

/-! ## Its effect on the two cases -/

variable {π slot}

theorem fill_slot (inj : Function.Injective slot) (x : (N → G) × (I × J → H)) (n : N) : fill π slot x (slot n) = π (x.1 n) :=
  inj.extend_apply ..

/-- Uniform columns, filled up with uniform columns, are uniform. -/
theorem fill_law (onto : Function.Surjective π) (F : (I × J → H) → ℝ) :
    ((unif (N → G)).ex fun h => (unif (I × J → H)).ex fun w => F (fill π slot (h, w))) = (unif _).ex F := by
  refine (ex_unif_pair fun x => F (fill π slot x)).symm.trans (ex_unif_onto _ (fun x y => ?_) (fun b => ?_) F)
  · simp only [fill, Prod.fst_add, Prod.snd_add, map_comp_add, Function.extend_add]
  · obtain ⟨a, (ha : π ∘ a = _)⟩ := onto.comp_left (b ∘ slot)
    refine ⟨(a, b), funext fun p => ?_⟩
    rw [fill, ha, Function.extend_def]
    exact dite_eq_right_iff.2 fun h => congrArg b h.choose_spec

theorem shear_bij : Function.Bijective (shear (H := H) sp) := Finite.injective_iff_bijective.1 fun a b h => by
  have kept (b : I × J → H) (i) : spare sp (shear sp b) i = spare sp b i := by cases e : sp i <;> simp [spare, shear, e]
  funext p
  have := congrFun h p
  have sameSpare : spare sp a p.1 = spare sp b p.1 := by rw [← kept a, h, kept]
  simp only [shear, sameSpare] at this
  split at this
  exacts [this, add_right_cancel this]

theorem rotate_bij (s : I → J) : Function.Bijective (rotate (H := H) s) :=
  (Equiv.prodShear (.refl I) fun i => .addRight (s i)).bijective.comp_right

/-- The uniform case stays uniform. -/
theorem cut_random (onto : Function.Surjective π) : unif _ >>= cut π slot sp = unif _ := ext_ex fun F => by
  simp only [cut, ex_bind, ex_pure, ex_unif_pair]
  refine Eq.trans ?_ ((fill_law (slot := slot) onto fun b => (unif (I → J)).ex fun s =>
    (unif H).ex fun y => F (rotate s (shear sp b), y)).trans ?_)
  · refine ex_congr fun h => ?_
    rw [ex_comm]; refine ex_congr fun w => ?_
    rw [ex_comm]; refine ex_congr fun s => ?_
    exact (ex_unif_onto π (map_add π) onto fun y => F (_, y + _)).trans (ex_unif_add _ fun y => F (_, y))
  · rw [ex_comm]
    exact (ex_congr fun s => ex_unif_bijective ((rotate_bij s).comp (shear_bij sp)) fun a => (unif H).ex fun y => F (a, y)).trans
      (ex_const _ _)

/-- The new target is the sum of one column from each list, at positions `pos` that depend only on the solution `e`. -/
theorem exists_positions {e : N → ℤ} (bits : ∀ j, e j = 0 ∨ e j = 1)
    (one : ∀ j k, e j = 1 → e k = 1 → (slot j).1 = (slot k).1 → j = k) (free : ∀ n, sp (slot n).1 ≠ some (slot n).2)
    (hit : ∀ i, sp i = none → ∃ j, e j = 1 ∧ (slot j).1 = i) :
    ∃ pos : I → J, ∀ b : I × J → H, ∑ n, e n • b (slot n) + ∑ i, spare sp b i = ∑ i, shear sp b (i, pos i) := by
  have inList (i : I) : ∃ j, ∀ b : I × J → H,
      (∑ n, if (slot n).1 = i then e n • b (slot n) else 0) + spare sp b i = shear sp b (i, j) := by
    by_cases used : ∃ n, e n = 1 ∧ (slot n).1 = i
    · obtain ⟨n, hn, rfl⟩ := used
      refine ⟨(slot n).2, fun b => ?_⟩
      rw [shear, ite_eq_right (free n), Finset.sum_eq_single n (fun m _ hm => ?_) (by simp), ite_eq_left rfl, hn, one_smul]
      rcases bits m with z | z
      · simp [z]
      · exact ite_eq_right fun q => hm (one m n z hn q)
    · cases hs : sp i with
      | none => exact absurd (hit i hs) used
      | some j =>
        refine ⟨j, fun b => ?_⟩
        rw [Finset.sum_eq_zero fun m _ => ?_]
        · simp [shear, spare, hs]
        · rcases bits m with z | z
          · simp [z]
          · exact ite_eq_right fun q => used ⟨m, z, q⟩
  choose pos h using inList
  refine ⟨pos, fun b => ?_⟩
  simp only [← h, Finset.sum_add_distrib]
  rw [Finset.sum_comm]; simp

/-- So for every solution `e` and error `f`, the new matrix and the new positions are uniform. -/
theorem cut_real (onto : Function.Surjective π) (inj : Function.Injective slot) {e : N → ℤ} {pos : I → J}
    (h : ∀ b : I × J → H, ∑ n, e n • b (slot n) + ∑ i, spare sp b i = ∑ i, shear sp b (i, pos i)) (f : G)
    (F : (I × J → H) × H → ℝ) :
    ((unif (N → G)).ex fun a => (cut π slot sp (a, ∑ n, e n • a n + f)).ex F) =
      (unif (I × J → H)).ex fun a => (unif (I → J)).ex fun b => F (a, ∑ i, a (i, b i) + π f) := by
  simp only [cut, ex_bind, ex_pure]
  refine Eq.trans ?_ ((fill_law (slot := slot) onto fun b => (unif (I → J)).ex fun s =>
    F (rotate s (shear sp b), ∑ i, rotate s (shear sp b) (i, pos i - s i) + π f)).trans ?_)
  · refine ex_congr fun a => ex_congr fun w => ex_congr fun s => congrArg F (Prod.ext rfl ?_)
    simp only [rotate, sub_add_cancel, ← h, fill_slot inj, map_add, map_sum, map_zsmul]
    exact add_right_comm ..
  · rw [ex_comm]
    refine (ex_congr fun s => ex_unif_bijective ((rotate_bij s).comp (shear_bij sp))
      fun a => F (a, ∑ i, a (i, pos i - s i) + π f)).trans ?_
    rw [ex_comm]
    exact ex_congr fun a => ex_unif_equiv (Equiv.subLeft pos) fun b => F (a, ∑ i, a (i, b i) + π f)

theorem cut_prog {B : Prims} [Layout G] [Layout H] {c : ℕ} (hπ : Fn B (fun x => π x) c) (hH : Adds H B c) (hJ : Adds J B c) :
    Prog B (cut π slot sp) (20 * (#I + 1) * (#J + 1) ^ 2 * (c + 1)) := by
  have size := Nat.mul_le_mul_left #J hH.size
  have filling : Fn B (fun x => fill π slot x) (#(I × J) * (c + 1)) := Fn.array fun p => by
    by_cases h : ∃ n, slot n = p
    · exact ((Prog.call hπ (Fn.id.fst.get (i := h.choose))).le (by omega)).congr fun x => by simp [fill, Function.extend_def, h]
    · exact ((Fn.id.snd.get (i := p)).le c.zero_le).congr fun x => congrArg pure (Function.extend_apply' _ _ _ h)
  have oneSpare (i) : Fn B (fun b : I × J → H => spare sp b i) c := by
    unfold spare
    cases sp i
    exacts [hH.fnConst 0, Fn.id.get.le c.zero_le]
  have spares : Fn B (fun b : I × J → H => spare sp b) _ := Fn.array oneSpare
  have shearing : Fn B (fun b : I × J → H => shear sp b) (#(I × J) * (2 * c + 1)) := Fn.array fun p =>
    (Fn.iteStatic (Fn.id.get (i := p)) (hH.fnAdd (Fn.id.get (i := p)) (oneSpare p.1))).le (by omega)
  have rotating : Fn B (fun x : (I → J) × (I × J → H) => rotate x.1 x.2) (#(I × J) * (#J * c + #J + 2 * c + 2 + 1)) :=
    Fn.array fun p => (Fn.lookupWide (f := fun (x : (I → J) × (I × J → H)) j => x.2 (p.1, j)) (g := fun x => p.2 + x.1 p.1)
      (Fn.array (c := 0) fun _ => Fn.id.snd.get) (hJ.fnAdd (hJ.fnConst _) Fn.id.fst.get)).le (by simp only [cells_atom]; omega)
  have columns := Nat.mul_le_mul_left (#I * #J) hH.size
  unfold cut
  wire [filling, shearing, rotating, spares, hπ, hH.add, hH.total I]; clear * - columns; cost

end MakeRegular

section
open MakeRegular
variable (B : Prims) (G H N I J : Type) [AddCommGroup G] [Finite G] [Layout G] [AddCommGroup H] [Finite H] [Layout H]
  [Fintype N] [Fintype I] [AddCommGroup J] [Fintype J] (π : G →+ H) (slot : N → I × J) (D : Law (N → ℤ)) (c : ℕ)
  (onto : Function.Surjective π) (inj : Function.Injective slot) (hπ : Fn B (fun x => π x) c) (hH : Adds H B c) (hJ : Adds J B c)
  (hD : Always D fun e => (∀ j, e j = 0 ∨ e j = 1) ∧ ∀ j k, e j = 1 → e k = 1 → (slot j).1 = (slot k).1 → j = k)
  (room : ∀ i, (∃ j, (i, j) ∉ Set.range slot) ∨ Always D fun e => ∃ j, e j = 1 ∧ (slot j).1 = i)
include onto inj hπ hH hJ hD room

/-- **Lemma 7.2.** Suppose that `slot` sorts the columns into lists so that the solution has at most one non-zero entry in each
(`hD`), and that each list has a free place unless the solution always uses it (`room`). Then the subset sum reduces to one with a
uniform regular solution and the same errors. -/
theorem make_regular_noisy {Ω : Type} (ζ : Law Ω) (error : Ω → G) :
    Tight B (noisyKnapsack (G := G) do let x ← D; let ω ← ζ; pure (x, error ω)).adv
      (noisyKnapsack (G := H) do let x ← oneFromEach I J; let ω ← ζ; pure (x, π (error ω))).adv
      (20 * (#I + 1) * (#J + 1) ^ 2 * (c + 1)) := by
  have spares (i) : ∃ o : Option J, (∀ j, o = some j → (i, j) ∉ Set.range slot) ∧
      (o = none → Always D fun e => ∃ j, e j = 1 ∧ (slot j).1 = i) := by
    rcases room i with ⟨j, h⟩ | h
    · exact ⟨some j, fun _ e => Option.some.inj e ▸ h, fun e => by simp at e⟩
    · exact ⟨none, fun _ e => by simp at e, fun _ => h⟩
  choose sp free hit using spares
  refine .of_maps (cut_prog (slot := slot) sp hπ hH hJ) (ext_ex fun F => ?_) (cut_random sp onto)
  simp only [noisyKnapsack, vsUniform, planted, oneFromEach, ex_bind, ex_map, ex_pure, sum_pick_smul]
  rw [ex_comm]
  refine (ex_congr_supp fun e possible => ?_).trans (ex_const _ _)
  obtain ⟨pos, sums⟩ := exists_positions (H := H) sp (hD e possible).1 (hD e possible).2 (fun n taken => free _ _ taken ⟨n, rfl⟩)
    fun i full => hit i full e possible
  rw [ex_comm]
  simp only [cut_real sp onto inj sums]
  exact (ex_comm _ _ _).trans (ex_congr fun a => ex_comm _ _ _)

/-- The case without errors. -/
theorem make_regular : Tight B (knapsack G D).adv (subsetSumIn H I J).adv (20 * (#I + 1) * (#J + 1) ^ 2 * (c + 1)) := by
  simpa only [map_pure, map_zero, bind_pure_comp, subsetSumIn, knapsack_eq_noisyKnapsack] using
    make_regular_noisy B G H N I J π slot D c onto inj hπ hH hJ hD room (pure ()) fun _ => 0

end
end DecodingToLWE
