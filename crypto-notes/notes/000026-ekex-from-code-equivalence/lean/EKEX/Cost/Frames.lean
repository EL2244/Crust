import EKEX.Cost.Choices
import EKEX.Geometry.Witt

/-! # Drawing orthogonal vectors

They are drawn one at a time, by rejection. By Witt's theorem the number of ways to go on never depends on the vectors drawn so
far, so the result is uniform. -/

noncomputable section
namespace EKEX
open Complexity Matrix LinearCode Geometry
open Fintype (card)
variable {p : ℕ} [Modulus p] {I κ : Type} [Coordinates I] [Fintype κ] [DecidableEq κ] {W : Code p I} {c : ZMod p} {T : Finset κ}
  {a : κ} {b b' : κ → I → ZMod p} {v : I → ZMod p} {e n : ℕ}

/-- `v` is orthogonal to `W` and has norm `c`. -/
def OnSphere (W : Code p I) (c : ZMod p) (v : I → ZMod p) : Prop := v ∈ W.dual ∧ v ⬝ᵥ v = c

/-- The vectors `b i`, for `i` in `T`, have norm `c` and are orthogonal to `W` and to each other. The other `b i` are zero. -/
def Perpendicular (W : Code p I) (c : ZMod p) (T : Finset κ) (b : κ → I → ZMod p) : Prop :=
  ∀ i, b i ∈ W.dual ∧ (i ∉ T → b i = 0) ∧ (i ∈ T → b i ⬝ᵥ b i = c) ∧ ∀ j, i ≠ j → b i ⬝ᵥ b j = 0

omit [DecidableEq κ] in
theorem mem_dual_with : v ∈ dual (W ⊔ ofGenerator (of b)) ↔ v ∈ W.dual ∧ ∀ i, b i ⬝ᵥ v = 0 := by
  rw [dual_sup, Submodule.mem_inf, Circuit.mem_dual_rows, funext_iff]; rfl

omit [DecidableEq κ] in
theorem sphere_moved {g : Isom p I} (fixes : Fixes W g) (maps : ∀ i, g • b i = b' i) (h : OnSphere (W ⊔ ofGenerator (of b)) c v) :
    OnSphere (W ⊔ ofGenerator (of b')) c (g • v) := by
  obtain ⟨mem, orth⟩ := mem_dual_with.1 h.1
  exact ⟨mem_dual_with.2 ⟨fun w hw => by rw [← fixes w hw, dot_smul, mem w hw], fun i => by rw [← maps, dot_smul, orth]⟩,
    (dot_smul g v v).trans h.2⟩

namespace Perpendicular

theorem extend (h : Perpendicular W c T b) (hv : OnSphere (W ⊔ ofGenerator (of b)) c v) (a : κ) :
    Perpendicular W c (insert a T) (Function.update b a v) := fun i => by
  obtain ⟨mem, orth⟩ := mem_dual_with.1 hv.1
  rcases eq_or_ne i a with rfl | ne
  · simp +contextual [mem, hv.2, Function.update_apply, eq_comm (a := i), dotProduct_comm v (b _), orth]
  · simp only [Function.update_of_ne ne, Finset.mem_insert, ne, false_or]
    refine ⟨(h i).1, (h i).2.1, (h i).2.2.1, fun j ij => ?_⟩
    rw [Function.update_apply]; split_ifs; exacts [orth i, (h i).2.2.2 j ij]

theorem split (h : Perpendicular W c (insert a T) b) (new : a ∉ T) :
    ∃ b₀ v, Perpendicular W c T b₀ ∧ OnSphere (W ⊔ ofGenerator (of b₀)) c v ∧ Function.update b₀ a v = b := by
  refine ⟨Function.update b a 0, b a, fun i => ?_, ⟨mem_dual_with.2 ⟨(h a).1, fun i => ?_⟩, (h a).2.2.1 (by simp)⟩, by simp⟩
  · rcases eq_or_ne i a with rfl | ne
    · simp [new]
    · rw [Function.update_of_ne ne]
      refine ⟨(h i).1, fun out => (h i).2.1 (by simp [ne, out]), fun mem => (h i).2.2.1 (by simp [mem]), fun j ij => ?_⟩
      rw [Function.update_apply]; split_ifs; exacts [dotProduct_zero _, (h i).2.2.2 j ij]
  · rw [Function.update_apply]; split_ifs with e; exacts [zero_dotProduct _, (h i).2.2.2 a e]

omit [Fintype κ] [DecidableEq κ] in
theorem empty_iff : Perpendicular W c ∅ b ↔ b = 0 :=
  ⟨fun h => funext fun i => (h i).2.1 (by simp), by rintro rfl i; simp⟩

/-- Witt's theorem for such tuples. -/
theorem witt (nonzero : c ≠ 0) (h : Perpendicular W c T b) (h' : Perpendicular W c T b') : ∃ g, Fixes W g ∧ ∀ i, g • b i = b' i := by
  induction T using Finset.induction_on generalizing b b' with
  | empty => exact ⟨1, fixes_one, by simp [empty_iff.1 h, empty_iff.1 h']⟩
  | insert a T new ih =>
    obtain ⟨b, v, start, hv, rfl⟩ := h.split new
    obtain ⟨b', v', start', hv', rfl⟩ := h'.split new
    obtain ⟨g, fixes, maps⟩ := ih start start'
    have moved := sphere_moved fixes maps hv
    have outside {V : Code p I} {v} (h : OnSphere V c v) : v ∉ V := fun mem => nonzero (h.2.symm.trans (h.1 v mem))
    obtain ⟨k, fixes', last⟩ := witt_vector (Submodule.sub_mem _ moved.1 hv'.1) (moved.2.trans hv'.2.symm) (outside moved) (outside hv')
    refine ⟨k * g, (fixes'.mono le_sup_left).mul fixes, fun i => ?_⟩
    rw [mul_smul, Function.update_apply, Function.update_apply]
    split_ifs
    exacts [last, maps i ▸ fixes' _ (maps i ▸ Submodule.mem_sup_right (row_mem_ofGenerator (of b') i))]

theorem draw_one_more (nonzero : c ≠ 0) (new : a ∉ T) (possible : ∃ b, Perpendicular W c (insert a T) b) :
    ((uniformOn (Perpendicular W c T)).bind fun b => (uniformOn (OnSphere (W ⊔ ofGenerator (of b)) c)).map (Function.update b a)) =
      uniformOn (Perpendicular W c (insert a T)) := by
  refine Samples.two_stages _ possible (fun _ _ h hv => h.extend hv a) (fun b v b' v' h _ h' _ e => ?_) (fun _ h => h.split new)
    fun b b' h h' => ?_
  · refine ⟨funext fun i => ?_, by simpa using congrFun e a⟩
    rcases eq_or_ne i a with rfl | ne
    exacts [((h i).2.1 new).trans ((h' i).2.1 new).symm, by simpa [ne] using congrFun e i]
  · obtain ⟨g, fixes, maps⟩ := h.witt nonzero h'
    exact num_le_of_inj (g • ·) (fun _ => sphere_moved fixes maps) fun _ _ _ _ e => g.bijective.1 e

end Perpendicular

/-- In a plane, many vectors have a given norm. -/
theorem many_on_sphere {u : I → ZMod p} (nonzero : c ≠ 0) (hu : u ⬝ᵥ u = c) (v : I → ZMod p) :
    32 ≤ (Finset.univ.filter fun x : ZMod p × ZMod p => x.2 • (v + x.1 • u) ⬝ᵥ x.2 • (v + x.1 • u) = c).card := by
  obtain ⟨d, a, square⟩ : ∃ d a : ZMod p, ∀ t s : ZMod p, s • (v + t • u) ⬝ᵥ s • (v + t • u) = c * (s ^ 2 * ((t + d) ^ 2 + a)) :=
    ⟨v ⬝ᵥ u / c, v ⬝ᵥ v / c - (v ⬝ᵥ u / c) ^ 2, fun t s => by
      simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul, hu, dotProduct_comm u v]
      field_simp; ring⟩
  obtain ⟨r, roots⟩ : ∃ r : ZMod p, ∀ z, z ^ 2 + a = 0 → z = r ∨ z = -r := by
    by_cases h : ∃ r, r ^ 2 + a = 0
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun z hz => mul_self_eq_mul_self_iff.1 (by linear_combination hz - hr)⟩
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ h⟩
  simp only [square]
  have cover : Finset.univ ⊆ insert 0 (insert r (insert (-r) ((Finset.univ.filter fun x : ZMod p × ZMod p =>
      c * (x.2 ^ 2 * ((x.1 + d) ^ 2 + a)) = c).image fun x => x.1 + d + x.2⁻¹))) := fun z _ => by
    by_cases z0 : z = 0
    · simp [z0]
    by_cases root : z ^ 2 + a = 0
    · rcases roots z root with e | e <;> simp [e]
    have two := two_ne_zero (α := ZMod p)
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact .inr <| .inr <| .inr ⟨((z ^ 2 - a) / (2 * z) - d, 2 * z / (z ^ 2 + a)), by dsimp only; field_simp; ring, by dsimp only; field_simp; ring⟩
  have := (Finset.card_le_card cover).trans <| (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <| (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ Finset.card_image_le
  rw [Finset.card_univ, ZMod.card] at this
  have := Modulus.large (p := p)
  omega

/-- If a subspace has a vector of norm `c`, then one vector in 128 has that norm. -/
theorem sphere_likely {V : Code p I} {u : I → ZMod p} (nonzero : c ≠ 0) (mem : u ∈ V) (hu : u ⬝ᵥ u = c) :
    1 ≤ 128 * (uniformOn (· ∈ V)).pr fun v => v ⬝ᵥ v = c := by
  have each (x : ZMod p × ZMod p) : ((uniformOn (· ∈ V)).pr fun v => x.2 • (v + x.1 • u) ⬝ᵥ x.2 • (v + x.1 • u) = c) ≤
      (uniformOn (· ∈ V)).pr fun v => v ⬝ᵥ v = c := by
    by_cases zero : x.2 = 0
    · exact (Law.pr_eq_zero _ (by simp [zero, nonzero.symm])).trans_le (Law.pr_nonneg _ _)
    have : (uniformOn (· ∈ V)).map (fun v => x.2 • (v + x.1 • u)) = uniformOn (· ∈ V) :=
      map_uniformOn ⟨u, mem⟩ (fun v hv => V.smul_mem _ (V.add_mem hv (V.smul_mem _ mem)))
        (fun v w _ _ e => by simpa [smul_smul, zero] using congrArg (x.2⁻¹ • ·) e)
        fun w hw => ⟨x.2⁻¹ • w - x.1 • u, V.sub_mem (V.smul_mem _ hw) (V.smul_mem _ mem), by simp [smul_smul, zero]⟩
    exact (congrArg (Law.pr · fun v => v ⬝ᵥ v = c) this).le
  have upper := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => each x
  have lower : 32 ≤ ∑ x : ZMod p × ZMod p, (uniformOn (· ∈ V)).pr fun v => x.2 • (v + x.1 • u) ⬝ᵥ x.2 • (v + x.1 • u) = c := by
    simp only [Law.pr_eq, ← Law.ex_sum, Finset.sum_boole]
    exact Law.const_le_ex _ fun v => by exact_mod_cast many_on_sphere nonzero hu v
  have size : (card (ZMod p × ZMod p) : ℝ) ≤ 4096 := by exact_mod_cast (by circuit : card (ZMod p × ZMod p) ≤ 4096)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at upper
  nlinarith [(uniformOn (· ∈ V)).pr_nonneg fun v => v ⬝ᵥ v = c]

namespace Samples

theorem sphere (nonzero : c ≠ 0) (size : card I ≤ n) (positive : 1 ≤ n) :
    Samples (fun W : Code p I => uniformOn (OnSphere W c)) (2 ^ 17 * (n * (n * n)) + 81 * 10 ^ 8 * (n * n) + 2 ^ 37 * n) := by
  have draw : Samples (fun V : Code p I => uniformOn (· ∈ V)) (31536 * (n * n) + 2 ^ 18 * n) := by circuit <;> nlinarith
  have test : HasCirc (fun y : Code p I × (I → ZMod p) => y.2 ⬝ᵥ y.2 = c) (2 ^ 15 * n) := by circuit
  have dual : HasCirc (fun W : Code p I => W.dual) (2 ^ 17 * (n * (n * n)) + 2 ^ 14 * (n * n)) := by circuit <;> nlinarith
  refine (((reject (n := 128) (E := fun _ v => v ⬝ᵥ v = c) 0 draw test (by circuit : len (I → ZMod p) ≤ n * 6)
    fun V h => ?_).after _ dual).mono (by omega)).congr fun W => ?_
  · obtain ⟨u, mem, hu⟩ := Law.pr_pos_iff.1 ((Law.pr_nonneg _ _).lt_of_ne' h)
    exact_mod_cast sphere_likely nonzero ((mem_support_uniformOn ⟨0, V.zero_mem⟩).1 mem) hu
  have support {v} := mem_support_uniformOn (P := (· ∈ W.dual)) (a := v) ⟨0, Submodule.zero_mem _⟩
  split_ifs with h <;> simp only [Law.pr_eq_zero_iff, support] at h
  · exact uniformOn_of_not fun ⟨v, hv⟩ => h v hv.1 hv.2
  · exact (cond_uniformOn (by simpa using h)).symm

/-- A circuit that draws one more vector gives a circuit that draws them all. -/
theorem one_by_one {s t l : ℕ} (nonzero : c ≠ 0) (count : card κ ≤ e)
    (step : ∀ a, Samples (fun y : (Code p I × Finset κ) × (κ → I → ZMod p) => if a ∈ y.1.2 then
      (uniformOn (OnSphere (y.1.1 ⊔ ofGenerator (of y.2)) c)).map (Function.update y.2 a) else .pure y.2) s)
    (test : HasCirc (fun y : (Code p I × Finset κ) × (κ → I → ZMod p) => Perpendicular y.1.1 c y.1.2 y.2) t)
    (length : len (κ → I → ZMod p) ≤ l) :
    Samples (fun x : Code p I × Finset κ => uniformOn (Perpendicular x.1 c x.2)) (e * s + t + 3 * l) := by
  have loop (U : Finset κ) : ∃ K : Code p I × Finset κ → Law (κ → I → ZMod p), Samples K (U.card * s) ∧
      ∀ x : Code p I × Finset κ, (∃ b, Perpendicular x.1 c (U ∩ x.2) b) → K x = uniformOn (Perpendicular x.1 c (U ∩ x.2)) := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨_, (pure (Circuit.const 0)).mono (by omega), fun x _ => eq_uniformOn ?_ ?_⟩ <;>
        simp +contextual [Law.support_pure, Perpendicular.empty_iff]
    | insert a U new ih =>
      obtain ⟨K, draws, right⟩ := ih
      refine ⟨_, (draws.bind (L := fun x b => if a ∈ x.2 then (uniformOn (OnSphere (x.1 ⊔ ofGenerator (of b)) c)).map
        (Function.update b a) else .pure b) (step a)).mono (by rw [Finset.card_insert_of_notMem new, Nat.add_one_mul]), fun x => ?_⟩
      by_cases h : a ∈ x.2
      · rw [Finset.insert_inter_of_mem h]
        rintro ⟨b, hb⟩
        obtain ⟨b₀, -, h₀, -⟩ := hb.split (by simp [new])
        simpa only [ite_eq_left h, right x ⟨b₀, h₀⟩] using Perpendicular.draw_one_more nonzero (by simp [new]) ⟨b, hb⟩
      · rw [Finset.insert_inter_of_notMem h]
        simpa only [ite_eq_right h, Law.bind_pure] using right x
  obtain ⟨K, draws, right⟩ := loop .univ
  exact when_possible (P := fun x : Code p I × Finset κ => Perpendicular x.1 c x.2) (draws.mono (Nat.mul_le_mul_right _ count)) test length
    (by simpa only [Finset.univ_inter] using right)

theorem perpendicular (nonzero : c ≠ 0) (size : card I ≤ n) (count : card κ ≤ e) (few : e < n) :
    Samples (fun x : Code p I × Finset κ => uniformOn (Perpendicular x.1 c x.2))
      ((e + 1) * (2 ^ 19 * (n * (n * n)) + 2 ^ 33 * (n * n) + 2 ^ 37 * n)) := by
  have next := sphere (I := I) nonzero size (by omega)
  have rows : card κ ≤ n := by omega
  have positive : 1 ≤ n := by omega
  generalize total : 2 ^ 19 * (n * (n * n)) + 2 ^ 33 * (n * n) + 2 ^ 37 * n = s
  obtain ⟨t, rest⟩ : ∃ t, t + 18 * (n * n) = s := ⟨s - 18 * (n * n), by omega⟩
  refine (one_by_one (s := s) (t := t) (l := 6 * (n * n)) nonzero count (fun a => ?_) ?_ ?_).mono (by linarith)
  all_goals
    clear count few
    circuit [Perpendicular] <;> linarith [Nat.zero_le (n * n), Nat.zero_le (n * (n * n))]

end Samples
end EKEX
