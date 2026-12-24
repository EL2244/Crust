import EKEM.FourCodes.Flag.Chain

/-! # Two steps of the chain

Modulo `X`, the next code of the chain is a point and the one after it is a line through that point. The point is a
uniform one of the line's 38, and any two of these are almost independent. So the point explains only about a 38th of
the variance of a function of the line. -/

noncomputable section
namespace EKEM.Flag
open Module Submodule QuadraticSpace

variable {V : Type} [AddCommGroup V] [Module F V] {X : Submodule F V}

def line (X : Submodule F V) (p : V × V) : Submodule F V := X ⊔ span F {p.1} ⊔ span F {p.2}

def point (l : F × F) (p : V × V) : V := l.1 • p.1 + l.2 • p.2

theorem line_point_le (l m : F × F) (p : V × V) : line X (point l p, point m p) ≤ line X p := by
  have mem (l : F × F) : span F {point l p} ≤ line X p := (span_singleton_le_iff_mem ..).2 <|
    add_mem (smul_mem _ _ (mem_sup_left (mem_sup_right (mem_span_singleton_self _))))
      (smul_mem _ _ (mem_sup_right (mem_span_singleton_self _)))
  exact sup_le (sup_le (le_sup_left.trans le_sup_left) (mem l)) (mem m)

theorem exists_point_inverse {l m : F × F} (det : l.1 * m.2 - l.2 * m.1 ≠ 0) :
    ∃ l' m', ∀ p : V × V, (point l' (point l p, point m p), point m' (point l p, point m p)) = p := by
  have comp (k : F × F) (p : V × V) :
      point k (point l p, point m p) = point (k.1 * l.1 + k.2 * m.1, k.1 * l.2 + k.2 * m.2) p := by
    simp only [point, smul_add, smul_smul, add_smul]
    abel
  obtain ⟨c, hc⟩ : ∃ c, (l.1 * m.2 - l.2 * m.1) * c = 1 := ⟨_, mul_inv_cancel₀ det⟩
  refine ⟨(c * m.2, -c * l.2), (-c * m.1, c * l.1), fun p => Eq.trans (b := (point (1, 0) p, point (0, 1) p)) ?_
    (by simp [point])⟩
  rw [comp, comp]
  congr 3 <;> dsimp only <;> first | ring1 | linear_combination hc

variable [QuadraticSpace F V] [Finite V]

def IsPair (X : Submodule F V) (p : V × V) : Prop := Extends X p.1 ∧ Extends (X ⊔ span F {p.1}) p.2

def pickPair (X : Submodule F V) : Law (V × V) := (pick X).bind fun v => (pick (X ⊔ span F {v})).map (v, ·)

theorem isPair_iff (hX : X ≤ X.ortho) {p : V × V} :
    IsPair X p ↔ line X p ≤ (line X p).ortho ∧ finrank F (line X p) = finrank F X + 2 := by
  classical
  have dim (Y : Submodule F V) (v : V) : finrank F ↥(Y ⊔ span F {v}) = finrank F Y + if v ∈ Y then 0 else 1 := by
    split_ifs with h
    exacts [by rw [sup_eq_left.2 ((span_singleton_le_iff_mem ..).2 h), add_zero], finrank_sup_span_singleton h]
  have split {Y : Submodule F V} {v : V} :
      Y ⊔ span F {v} ≤ (Y ⊔ span F {v}).ortho ↔ Y ≤ Y.ortho ∧ v ∈ Y.ortho ∧ form v v = 0 := by
    refine ⟨fun h => ?_, fun h => sup_span_le_ortho h.1 h.2.1 h.2.2⟩
    have hv : v ∈ Y ⊔ span F {v} := mem_sup_right (mem_span_singleton_self v)
    exact ⟨le_sup_left.trans (h.trans (ortho_anti le_sup_left)), ortho_anti le_sup_left (h hv), h hv v hv⟩
  rw [line, dim, dim, split, split, IsPair, Extends, Extends]
  split_ifs <;> simp [*]

/-- The two vectors are a uniform pair. -/
theorem ex_pickPair [DecidablePred (IsPair X)] (room : 2 * finrank F X + 6 ≤ finrank F V) :
    ∃ s : ℝ, 1 / 37 ^ (finrank F X + 1) / 39 ≤ s ∧ ∀ φ : V × V → ℝ,
      (pickPair X).ex φ = ((unif (V × V)).ex fun p => if IsPair X p then φ p else 0) / s / (unif V).pr (Extends X) := by
  classical
  have pos := pr_extends_pos (X := X) (by omega)
  obtain ⟨u, hu⟩ := Law.exists_of_pr_pos _ pos
  have dim := finrank_sup_span_singleton hu.2
  refine ⟨_, dim ▸ le_pr_extends (X := X ⊔ span F {u}) (by omega), fun φ => ?_⟩
  rw [pickPair, Law.ex_bind, pick, Law.ex_cond pos, ex_unif_pair, ← Law.ex_div_const _ _ (Law.pr _ (Extends (_ ⊔ _)))]
  refine congrArg (· / _) (Law.ex_congr _ fun v => ?_)
  by_cases hv : Extends X v
  · obtain ⟨g, fixed, rfl⟩ := exists_isometry_fixing hu.2 hv.2 (hu.1.2.trans hv.1.2.symm) fun z hz =>
      (mem_ortho'.1 hu.1.1 z hz).trans (mem_ortho'.1 hv.1.1 z hz).symm
    have stays : g • X = X := (eq_of_le_of_finrank_eq (fun z hz => by rw [← fixed z hz]; simpa) (by simp)).symm
    have same : (unif V).pr (Extends (X ⊔ span F {g u})) = (unif V).pr (Extends (X ⊔ span F {u})) := by
      rw [← invariant_unif.pr g]
      exact Law.pr_congr _ fun z => by rw [← extends_smul g _ z, g.smul_sup, stays, g.smul_span_singleton]
    rw [ite_eq_left hv, Law.ex_map, pick, Law.ex_cond (same ▸ pr_extends_pos (by omega)), same]
    simp [IsPair, hv]
  · simp [IsPair, hv]

/-- Any other basis of the line is as likely. -/
theorem ex_pickPair_point (hX : X ≤ X.ortho) (room : 2 * finrank F X + 6 ≤ finrank F V) {l m : F × F}
    (det : l.1 * m.2 - l.2 * m.1 ≠ 0) (φ : Submodule F V → V → V → ℝ) :
    ((pickPair X).ex fun p => φ (line X p) (point l p) (point m p)) =
      (pickPair X).ex fun p => φ (line X p) p.1 p.2 := by
  classical
  obtain ⟨s, -, formula⟩ := ex_pickPair room
  obtain ⟨l', m', inverse⟩ := exists_point_inverse (V := V) det
  have same (p : V × V) : line X (point l p, point m p) = line X p :=
    le_antisymm (line_point_le l m p)
      (by simpa only [inverse] using line_point_le (X := X) l' m' (point l p, point m p))
  have bij : Function.Bijective fun p : V × V => (point l p, point m p) := Finite.injective_iff_bijective.1
    (Function.LeftInverse.injective (g := fun p => (point l' p, point m' p)) inverse)
  rw [formula, formula]
  conv_rhs => rw [← ex_unif_comp (law_bijective bij)]
  exact congrArg (· / _ / _) (Law.ex_congr _ fun p =>
    if_congr (by rw [isPair_iff hX, isPair_iff hX, same]) (by rw [same]) rfl)

/-- The two vectors are almost independent. -/
theorem ex_pickPair_mul_le (room : 2 * finrank F X + 20 ≤ finrank F V) {h : V → ℝ} (mean : (pick X).ex h = 0) :
    ((pickPair X).ex fun p => h p.1 * h p.2) ≤ ((pick X).ex fun v => h v ^ 2) / 100000 := by
  classical
  obtain ⟨s, large, formula⟩ := ex_pickPair (X := X) (by omega)
  have pos := pr_extends_pos (X := X) (by omega)
  let H (v : V) : ℝ := if Extends X v then h v else 0
  let dependent (u v : V) : ℝ := if v ∈ X ⊔ span F {u} ∧ v ∉ X then 1 else 0
  have centred : (unif V).ex H = 0 := by simpa [pick, Law.ex_cond pos, pos.ne'] using mean
  have split (u v : V) : (if IsPair X (u, v) then h u * h v else 0) =
      H u * H v * excess (form u v) - H u * H v * dependent u v + H u / 37 * H v := by
    by_cases hu : Extends X u
    · have inside (mem : v ∈ X ⊔ span F {u}) : form u v = 0 := mem_ortho'.1 (by simpa [ortho_sup] using hu.1) v mem
      have : IsPair X (u, v) ↔ Extends X v ∧ form u v = 0 ∧ v ∉ X ⊔ span F {u} := by
        have := @mem_sup_left _ _ _ _ _ X (span F {u}) v
        rw [IsPair, and_iff_right hu]
        simp only [Extends, ortho_sup, mem_inf, mem_ortho_span_singleton]
        tauto
      by_cases hv : Extends X v
      · by_cases mem : v ∈ X ⊔ span F {u} <;> by_cases zero : form u v = 0 <;>
          first | exact absurd (inside mem) zero | (simp [H, dependent, excess, this, hu, hv, hv.2, mem, zero]; ring)
      · simp [H, this, hv]
    · simp [IsPair, H, hu]
  have orthogonal := abs_ex_excess_le H (m := finrank F X + 1 + 8) (by omega)
  have parallel := abs_ex_sparse_le (unif V) H (C := dependent) (near := fun u v => v ∈ X ⊔ span F {u})
    (δ := 1 / 37 ^ (finrank F X + 1 + 8)) (fun u v => by unfold dependent; split_ifs <;> simp)
    (fun u v ne => by
      obtain ⟨mem, new⟩ : v ∈ X ⊔ span F {u} ∧ v ∉ X := by_contra fun h => ne (ite_eq_right h)
      obtain ⟨x, hx, y, hy, sum⟩ := mem_sup.1 mem
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
      have hc : c ≠ 0 := fun zero => new (by simpa [← sum, zero] using hx)
      refine ⟨mem, (smul_mem_iff _ hc).1 ?_⟩
      rw [eq_sub_of_add_eq' sum]
      exact sub_mem (mem_sup_right (mem_span_singleton_self v)) (mem_sup_left hx))
    fun u => pr_mem_subspace_le (by
      have : finrank F (span F {u}) ≤ 1 := by simpa using finrank_span_le_card (R := F) {u}
      have := finrank_add_le_finrank_add_finrank X (span F {u})
      omega)
  have square : ((unif V).ex fun v => if Extends X v then h v ^ 2 else 0) = (unif V).ex fun v => H v ^ 2 :=
    Law.ex_congr _ fun v => by unfold H; split_ifs <;> simp
  have nonneg : 0 ≤ (unif V).ex fun v => H v ^ 2 := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  rw [formula, pick, Law.ex_cond pos, square, div_right_comm _ _ (100000 : ℝ), div_le_div_iff_of_pos_right pos,
    div_le_iff₀ (lt_of_lt_of_le (by positivity) large), ex_unif_pair]
  simp only [split, Law.ex_add, Law.ex_sub, Law.ex_const_mul (unif V) _ H, centred, mul_zero, add_zero]
  rw [pow_add _ _ 8, ← div_div, abs_le] at orthogonal parallel
  have x : (0 : ℝ) ≤ 1 / 37 ^ (finrank F X + 1) := by positivity
  generalize (1 : ℝ) / 37 ^ (finrank F X + 1) = y at *
  nlinarith [mul_le_mul_of_nonneg_left large nonneg, mul_nonneg x nonneg]

/-- The factor by which one missing dimension reduces the variance. -/
def decay : ℝ := 1.002 / 37

/-- The variance that the first step adds is at most `decay` times the variance that the second adds. -/
theorem two_steps (hX : X ≤ X.ortho) (room : 2 * finrank F X + 20 ≤ finrank F V) (f : Submodule F V → ℝ) :
    up (fun Y => up f Y ^ 2) X - up (up f) X ^ 2 ≤
      decay * (up (up fun Y => f Y ^ 2) X - up (fun Y => up f Y ^ 2) X) := by
  let h (v : V) := up f (X ⊔ span F {v}) - up (up f) X
  let g (Y : Submodule F V) := f Y - up (up f) X
  let A := (pick X).ex fun v => h v ^ 2
  have small : A = up (fun Y => up f Y ^ 2) X - up (up f) X ^ 2 := (pick X).variance_eq _
  have large : ((pickPair X).ex fun p => g (line X p) ^ 2) = up (up fun Y => f Y ^ 2) X - up (up f) X ^ 2 :=
    (pickPair X).variance_eq fun p => f (line X p)
  -- We compare `g` with the sum of `h` over the 38 points of the line.
  let name (i : Option F) : F × F := i.elim (0, 1) (1, ·)
  have symmetric {i j : Option F} (ne : i ≠ j) := ex_pickPair_point hX (by omega) (l := name i) (m := name j)
    (by cases i <;> cases j <;> simp_all [name, sub_eq_zero, eq_comm])
  have cross (i : Option F) : ((pickPair X).ex fun p => g (line X p) * h (point (name i) p)) = A := by
    obtain ⟨j, ne⟩ := exists_ne i
    refine (symmetric ne.symm fun Y u _ => g Y * h u).trans (Law.ex_congr (pick X) fun v => ?_)
    simp only [Law.ex_map, Law.ex_mul_const, g, Law.ex_sub, Law.ex_const, sq]
    rfl
  have product (i j : Option F) : ((pickPair X).ex fun p => h (point (name i) p) * h (point (name j) p)) ≤
      A / 100000 + if i = j then A - A / 100000 else 0 := by
    split_ifs with eq
    · obtain ⟨j', ne⟩ := exists_ne i
      rw [← eq, symmetric ne.symm fun _ u _ => h u * h u]
      simp [pickPair, A, sq]
    · rw [symmetric eq fun _ u v => h u * h v, add_zero]
      exact ex_pickPair_mul_le room ((Law.ex_sub ..).trans (by rw [Law.ex_const]; exact sub_self _))
  let total (p : V × V) := ∑ i, h (point (name i) p)
  have crosses : ((pickPair X).ex fun p => g (line X p) * total p) = 38 * A := by
    simp only [total, Finset.mul_sum, Law.ex_sum, cross]
    simp
  have products : ((pickPair X).ex fun p => total p ^ 2) ≤ 38 * (38 * (A / 100000) + (A - A / 100000)) := by
    simp only [total, sq, Finset.sum_mul_sum, Law.ex_sum]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => product i j).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, card_F, nsmul_eq_mul]
    push_cast
    ring
  have squares := (pickPair X).ex_mono fun p => show 2.002 * (g (line X p) * total p) ≤
    1.002001 * g (line X p) ^ 2 + total p ^ 2 by nlinarith only [sq_nonneg (1.001 * g (line X p) - total p)]
  rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, crosses, large] at squares
  have nonneg : 0 ≤ A := Law.ex_nonneg _ _ fun _ => sq_nonneg _
  unfold decay
  linarith only [squares, products, small, nonneg]

end EKEM.Flag
