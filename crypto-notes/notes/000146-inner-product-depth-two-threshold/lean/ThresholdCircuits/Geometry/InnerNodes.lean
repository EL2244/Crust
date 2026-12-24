import ThresholdCircuits.Geometry.Copies
import ThresholdCircuits.Geometry.Curvature
import ThresholdCircuits.Geometry.Kirszbraun
import ThresholdCircuits.Geometry.Statements

/-!
# Inner nodes can be removed

By duality, the least length per copy that can be reached on the terminals is the value `T` of a copy in some
obstruction that is no longer than Euclidean distance on the terminals. This obstruction has nonpositive curvature. So
by Kirszbraun's theorem a whole copy can be drawn in it with hardly more than its Euclidean length, and that bounds `T`.
-/

noncomputable section

namespace ThresholdCircuits

open Geometry

namespace Geometry

/-- A copy is worth `T`, and a wire is worth its length. -/
def worth (T : ℝ) (ρ : Plane → Plane → ℝ) : ℕ × Load Plane →+ ℝ :=
  ⟨⟨fun x => x.1 * T + len ρ x.2, by simp⟩, fun x x' => by
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, len_add]; ring⟩

@[simp] theorem worth_apply (T : ℝ) (ρ : Plane → Plane → ℝ) (x : ℕ × Load Plane) :
    worth T ρ x = x.1 * T + len ρ x.2 := rfl

theorem exists_eq_worth (φ : ℕ × Load Plane →+ ℝ) : ∃ T ρ, φ = worth T ρ := by
  obtain ⟨ρ, wires⟩ := exists_eq_lenHom (φ.comp (.inr ℕ _))
  refine ⟨φ (1, 0), ρ, AddMonoidHom.ext fun x => ?_⟩
  have : φ (0, x.2) = len ρ x.2 := DFunLike.congr_fun wires x.2
  rw [worth_apply, ← this, ← nsmul_eq_mul, ← map_nsmul, ← map_add]
  exact congrArg φ (Prod.ext (by simp) (by simp))

variable {S : System} {P : Finset Plane} {y : Load Plane} {T : ℝ} {ρ : Plane → Plane → ℝ}

theorem isObstruction_of_resists (h : (copiesGame S P y).Resists (worth T ρ)) : S.IsObstruction ρ := by
  intro σ B red
  obtain ⟨_, ⟨β, hβ, rfl⟩, le⟩ := h _ _ (copiesGame_wires red)
  exact ⟨β, hβ, by simpa using le⟩

/-- An unused point can be put between two others, and a copy keeps its worth. -/
theorem exists_resists_between (h : (copiesGame S P y).Resists (worth T ρ)) {new a b : Plane} (inner : new ∉ P)
    (ha : a ≠ new) (hb : b ≠ new) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ ρ', (copiesGame S P y).Resists (worth T ρ') ∧ (∀ u v, u ≠ new → v ≠ new → ρ' u v = ρ u v) ∧
      ρ' a new ≤ t * ρ a b ∧ ρ' new b ≤ (1 - t) * ρ a b := by
  classical
  have metric := (isObstruction_of_resists h).metric
  let π (z p : Plane) : Plane := if p = new then z else p
  let ρ₁ (u v : Plane) : ℝ := (1 - t) * ρ (π a u) (π a v) + t * ρ (π b u) (π b v)
  have old {u v : Plane} (hu : u ≠ new) (hv : v ≠ new) : ρ₁ u v = ρ u v := by
    simp only [ρ₁, π, ite_eq_right hu, ite_eq_right hv]
    ring
  have retract (x : ℕ × Load Plane) : ∃ z, worth T ρ (x.1, push (π z) x.2) ≤ worth T ρ₁ x := by
    have mix : len ρ₁ x.2 = (1 - t) * len ρ (push (π a) x.2) + t * len ρ (push (π b) x.2) := by
      simp only [ρ₁, len_fun_add, len_const_mul, len_push]
    simp only [worth_apply]
    rcases le_total (len ρ (push (π a) x.2)) (len ρ (push (π b) x.2)) with le | le
    · exact ⟨a, by linarith [mul_le_mul_of_nonneg_left le ht.1]⟩
    · exact ⟨b, by linarith [mul_le_mul_of_nonneg_left le (sub_nonneg.2 ht.2)]⟩
  let avoiding : AddSubmonoid (ℕ × Load Plane) :=
    { carrier := {x | ∀ e ∈ x.2, e.1 ≠ new ∧ e.2 ≠ new}
      zero_mem' := by simp
      add_mem' hx hx' e he := (Multiset.mem_add.1 he).elim (hx e) (hx' e) }
  obtain ⟨φ, resists, le, eq⟩ := (copiesGame S P y).extension (worth T ρ₁)
    (fun x => let ⟨z, le⟩ := retract x; le_trans (by simpa only [map_zero, zero_add] using h.le_add 0 _) le)
    avoiding fun x unused s red => by
      obtain ⟨c, below, le⟩ := h x {c | worth T ρ c ≤ s}
        (copiesGame_retract inner unused red fun b hb => (retract b).imp fun _ le => le.trans hb)
      refine le_trans (add_le_add le_rfl (len_le_len fun e he => (old (unused e he).1 (unused e he).2).le))
        (le.trans below)
  obtain ⟨T', ρ', rfl⟩ := exists_eq_worth φ
  obtain rfl : T' = T := by simpa using eq (1, 0) (by simp [avoiding])
  exact ⟨ρ', resists, fun u v hu hv => by simpa [old hu hv] using eq (0, {(u, v)}) (by simp [avoiding, hu, hv]),
    by simpa [ρ₁, π, ha, metric.self] using le (0, {(a, new)}),
    by simpa [ρ₁, π, hb, metric.self] using le (0, {(new, b)})⟩

/-- The placements of the plane in such obstructions are a setting for Kirszbraun's theorem. -/
theorem movable (S : System) (P : Finset Plane) (y : Load Plane) (T : ℝ) :
    Movable P {d | ∃ (ρ : Plane → Plane → ℝ) (f : Plane → Plane), (copiesGame S P y).Resists (worth T ρ) ∧
      (∀ p ∈ P, f p = p) ∧ d = fun p q => ρ (f p) (f q)} := by
  classical
  constructor
  · rintro _ ⟨ρ, f, h, -, rfl⟩
    exact ((isObstruction_of_resists h).comp f).metric
  rintro _ ⟨ρ, f, h, fixes, rfl⟩ F sub x hx z hz t ht
  obtain ⟨new, fresh⟩ := Infinite.exists_notMem_finset ((insert x F).image f)
  have usedX : f x ≠ new := fun eq => fresh (Finset.mem_image.2 ⟨x, Finset.mem_insert_self .., eq⟩)
  have used {p} (hp : p ∈ F) : f p ≠ new := fun eq => fresh (Finset.mem_image.2 ⟨p, Finset.mem_insert_of_mem hp, eq⟩)
  have kept {p} (hp : p ∈ F) : Function.update f x new p = f p := Function.update_of_ne (ne_of_mem_of_not_mem hp hx) ..
  obtain ⟨ρ', h', same, left, right⟩ := exists_resists_between h (fun mem => used (sub mem) (fixes _ mem)) usedX
    (used hz) ht
  have obstruction := isObstruction_of_resists h'
  refine ⟨_, ⟨ρ', Function.update f x new, h', fun p hp => (kept (sub hp)).trans (fixes p hp), rfl⟩,
    fun p hp q hq => by simp only [kept hp, kept hq, same _ _ (used hp) (used hq)], fun q hq => ?_⟩
  have triangle := obstruction.metric.triangle (f x) new (f z)
  rw [← same _ _ usedX (used hz)] at left right
  simpa only [kept hq, Function.update_self, same _ _ usedX (used hz), same _ _ (used hq) usedX,
    same _ _ (used hq) (used hz)]
    using obstruction.curvature (x := f x) (m := new) (y := f z) (t := t) (by linarith) (by linarith) (f q)

end Geometry

/-- **Inner nodes can be removed,** in every system of reductions. -/
theorem System.removesInnerNodes (S : System) : S.RemovesInnerNodes := by
  classical
  rintro P y ⟨p₀, hp₀⟩ ε ε0
  obtain ⟨π, fixes, into⟩ : ∃ π : Plane → Plane, (∀ p ∈ P, π p = p) ∧ ∀ v, π v ∈ P :=
    ⟨fun v => if v ∈ P then v else p₀, fun p hp => ite_eq_left hp, fun v => by dsimp only; split_ifs <;> assumption⟩
  have cost : (copiesGame S P y).IsCost fun t => {x | x.1 = 0 ∧ len dist (ThresholdCircuits.push π x.2) ≤ t} := by
    refine ⟨⟨rfl, le_rfl⟩, fun s t le x hx => ⟨hx.1, hx.2.trans le⟩, fun s t x hx x' hx' =>
      ⟨by simp [hx.1, hx'.1], by simpa using add_le_add hx.2 hx'.2⟩, ?_⟩
    rintro ⟨n, σ⟩
    induction n generalizing σ with
    | zero => exact ⟨_, Game.of_mem _ ⟨rfl, le_rfl⟩⟩
    | succ n ih =>
      obtain ⟨t, red⟩ := ih (y + σ)
      have drawn := Game.add _ (n, σ) (copiesGame_draw (S := S) (P := P) (y := y) id fun _ _ => rfl)
      simp only [Set.image_singleton, Prod.mk_add_mk, zero_add, push_id, add_comm 1] at drawn
      exact ⟨t, Game.trans _ drawn (by rintro _ rfl; exact red)⟩
  obtain ⟨r, r1, B, sub, -, red⟩ := cost.duality (σ := (1, 0)) (t := len dist y + ε) fun φ h le => by
    obtain ⟨T, ρ, rfl⟩ := exists_eq_worth φ
    obtain ⟨η, η0, small⟩ := exists_pos_mul_lt ε0 (y.card : ℝ)
    obtain ⟨_, ⟨ρ', f, h', fixed, rfl⟩, short⟩ := (movable S P y T).extend (d₀ := ρ) ⟨ρ, id, h, fun _ _ => rfl, rfl⟩
      (fun p hp q hq => by
        rw [add_zero]
        refine pow_le_pow_left₀ ((isObstruction_of_resists h).metric.nonneg p q) ?_ 2
        simpa using le (dist p q) dist_nonneg (0, {(p, q)}) ⟨rfl, by simp [fixes p hp, fixes q hq]⟩)
      (y.toFinset.image Prod.fst ∪ y.toFinset.image Prod.snd) (pow_pos η0 2)
    obtain ⟨_, rfl, drawn⟩ := h' _ _ (copiesGame_draw f fixed)
    have : len (fun p q => ρ' (f p) (f q)) y ≤ len (fun p q => dist p q + η) y := len_le_len fun e he => by
      have mem := Multiset.mem_toFinset.2 he
      have := short e.1 (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem)))
        e.2 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)))
      exact le_of_sq_le_sq (by linarith [mul_nonneg (dist_nonneg (x := e.1) (y := e.2)) η0.le])
        (add_nonneg dist_nonneg η0.le)
    rw [len_fun_add, len_const] at this
    simp only [worth_apply, len_push, len_zero, Nat.cast_zero, Nat.cast_one] at drawn ⊢
    linarith
  obtain ⟨X, ι, copy, glued, collapses⟩ := red Plane id (r * (len dist y + ε)) 0 0 fun b hb =>
    ⟨Plane, id, fun _ => id, fun _ _ _ => rfl, S.of_mem ⟨π, fixes, into, by simpa [(sub hb).1] using (sub hb).2⟩⟩
  refine ⟨r, r1, X, ι, fun i => copy i, fun i => glued i, ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun i => ThresholdCircuits.push (copy i) y]
  simpa [Collapses] using collapses

end ThresholdCircuits
