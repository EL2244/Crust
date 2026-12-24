import Join.CoverBound
/-! If every draw that occupies the site evaluates one block W, Read returns W or 0. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace FiniteLaws
open _root_.FiniteLaws.Comp
section
variable {α β : Type} [Finite α] [Finite β]
theorem bind_w {c : Comp α} {k : α → Comp β} {b} (h : (c.bind k).w b ≠ 0) : ∃ a, c.w a ≠ 0 ∧ (k a).w b ≠ 0 :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ x => mul_ne_zero_iff.1 x.2
theorem pure_w {a b : α} (h : (Comp.pure a).w b ≠ 0) : b = a := by_contra fun n => h (by simp [Comp.pure, ind, n])
theorem rep_w {c : Comp α} {b : β} : ∀ {m} {k : List α → Comp β}, (rep c m k).w b ≠ 0 → ∃ l, (∀ a ∈ l, c.w a ≠ 0) ∧ (k l).w b ≠ 0
  | 0, _, h => ⟨[], nofun, h⟩
  | _ + 1, _, h => by
    rw [rep] at h
    obtain ⟨l, u, y⟩ := rep_w h
    obtain ⟨a, x, v⟩ := bind_w y
    exact ⟨a :: l, List.forall_mem_cons.2 ⟨x, u⟩, v⟩
end
variable {Ω K V L Z Wd : Type} [Finite Ω] [Finite L] [Fintype Z] [Finite V] [Finite Wd] [Zero Wd] (D : Comp Ω) (t : ℝ) (Lv : Ω → Prop)
/-- Lines that vote the truth or are erased decode to the truth or to 0. -/
theorem dec_true {ev : Wd → Z → V} {d} (hd : ∀ W W', W ≠ W' → d ≤ #{z | ev W z ≠ ev W' z}) {r : Z → Option V} {W}
    (h : ∀ z, ∀ v ∈ r z, v = ev W z) : dec ev d r = W ∨ dec ev d r = 0 := by
  unfold dec
  split_ifs with e
  swap; · exact .inr rfl
  refine .inl (by_contra fun n => ?_)
  have a := e.choose_spec
  have b := (card_nsmul_le_sum _ _ 1 fun z (hz : z ∈ ({z | ev e.choose z ≠ ev W z} : Finset Z)) =>
    show 1 ≤ LinearAlgebraFacts.cost (r z) (ev e.choose z) by
      unfold LinearAlgebraFacts.cost
      split_ifs with x y
      exacts [le_rfl, absurd (h z _ y) (mem_filter.1 hz).2, one_le_two]).trans (sum_le_sum_of_subset (subset_univ _))
  have := hd _ _ n
  rw [smul_eq_mul] at b; omega
theorem stage_true (cl : Z → Ω → L) (ξ : Ω → K) (m) {ev : Wd → Z → V} {d} (hd : ∀ W W', W ≠ W' → d ≤ #{z | ev W z ≠ ev W' z}) {o : Ω}
    (wo : D.w o ≠ 0) (lo : Lv o) (vt : Z → Ω → V) (W : Wd) (h : ∀ z ω ω', Lv ω → Lv ω' → cl z ω = cl z o → cl z ω' = cl z o → ξ ω ≠ ξ o → ξ ω' ≠ ξ o →
      ξ ω' ≠ ξ ω → vt z ω' = vt z ω → vt z ω = ev W z) {u} (hu : (stage D t Lv cl ξ m ev d o vt).w u ≠ 0) : u = W ∨ u = 0 := by
  obtain ⟨r, x, y⟩ := bind_w hu
  rw [pure_w y]
  refine dec_true hd fun z v e => ?_
  obtain ⟨l, a, b⟩ := rep_w (pi_supp x z)
  have p : 0 < D.Pr fun ω => cl z ω = cl z o := E_pos _ (fun _ => ind0 _) wo (by simp)
  have q : 0 < (ld D t (cl z) (cl z o)).Pr Lv := pos_of_mul_pos_of_pos p ((D.loop_E _ _).symm ▸ E_pos _
    (fun _ => mul_nonneg (ind0 _) (ind0 _)) wo (by simp [ind_pos lo]))
  have s : ∀ ω ∈ l, Lv ω ∧ cl z ω = cl z o := fun ω m => ⟨loop_supp _ q.ne' (a ω m), loop_supp D p.ne' (loop_w (c := ld D t (cl z) (cl z o)) (a ω m))⟩
  rw [pure_w b, lval] at e
  split_ifs at e with k
  swap; · cases e
  obtain ⟨ω, m, ω', m', x1, x2, x3, x4, x5⟩ := k.choose_spec.1
  exact (Option.some.inj e).symm.trans (x4.symm.trans (h z ω ω' (s ω m).1 (s ω' m').1 (s ω m).2 (s ω' m').2 x1 x2 x3 (x5.trans x4.symm)))
where pos_of_mul_pos_of_pos {a b : ℝ} (p : 0 < a) (q : 0 < a * b) : 0 < b := (mul_pos_iff_of_pos_left p).1 q
end FiniteLaws
namespace FiniteLaws.Par
open _root_.FiniteLaws.Comp
variable {K Ω Rs : Type} [Field K] [Fintype K] [Finite Ω] [Finite Rs] {P : Par K} (D : Comp Ω) (t : ℝ) (Lv : Ω → Prop) (ab : Ω → P.Cn) (rs : Ω → Rs) (y : Ω → K)
theorem on_line {Z : Type} {lam : P.Cn →ₗ[K] K} {d : Z → P.Cn} {z ω o} (c : cls ab rs lam d z ω = cls ab rs lam d z o) :
    ab ω = ab o + (lam (ab ω) - lam (ab o)) • d z := by
  rw [sub_smul]; exact (sub_eq_iff_eq_add.1 (Prod.mk.inj c).1).trans (by abel)
/-- **Read on honest draws.** -/
theorem get_true (h : P.OK) (W : P.Mat) (tr : ∀ ω, Lv ω → y ω = bil W (ab ω)) {o} (wo : D.w o ≠ 0) (lo : Lv o) {u}
    (hu : (Get D t Lv ab rs y o).w u ≠ 0) : u = W ∨ u = 0 := by
  obtain ⟨g, -, hu⟩ := bind_w hu
  obtain ⟨g', -, hu⟩ := bind_w hu
  obtain ⟨u', hu, e⟩ := bind_w hu
  obtain rfl := pure_w (a := u') e
  refine stage_true D t Lv _ _ _ (pev_dist (e := e3) (k := P.k3) (Fin.val_injective.comp finProdFinEquiv.injective) (fun a => Fin.is_lt _) h.i3)
    wo lo _ W (fun z ω ω' a a' c c' n n' m v => ?_) hu
  have k : bil W (d3 z) = pev e3 P.p3 W z := by
    simp only [bil, pev, Fintype.sum_prod_type, d3, e3, finProdFinEquiv_apply_val, pow_add]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have s := tr ω a; have s' := tr ω' a'
  rw [on_line ab rs c, bil_add, ← tr o lo, k] at s
  rw [on_line ab rs c', bil_add, ← tr o lo, k] at s'
  have m' : l1 (ab ω') - l1 (ab o) ≠ l1 (ab ω) - l1 (ab o) := fun e => m (sub_left_injective e)
  rw [← sub_ne_zero] at n n' m'
  rw [s, s'] at v
  rw [s]
  generalize l1 (ab ω) - l1 (ab o) = x at *
  generalize l1 (ab ω') - l1 (ab o) = x' at *
  generalize bil W ((d3 z).1, (ab o).2) + bil W ((ab o).1, (d3 z).2) = A at *
  generalize ∑ i, (d3 z).1 i * g i + ∑ j, g' j * (d3 z).2 j = A' at *
  have : A = A' := by
    field_simp at v
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show (A - A') * (x * x' * (x' - x)) = 0 by linear_combination -v)).resolve_right (mul_ne_zero (mul_ne_zero n n') m'))
  subst this
  field_simp; ring
end FiniteLaws.Par
