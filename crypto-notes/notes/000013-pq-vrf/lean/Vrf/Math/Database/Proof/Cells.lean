import Vrf.Math.Database.Proof.Weights
import Quantum.Proof.BaseForm
/-! # What a query does to the weights of the compressed oracle -/
noncomputable section
namespace Vrf.Database
open Classical Finset Compressed Common.Walk
variable {C V B B' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] {Rc E : DB C V} {j : C}

/-- The weights of databases, with the cells of the record Rc open and the others compressed. -/
abbrev wts (Rc : DB C V) (Ψ : St B C V) : DB C V → ℝ := rho (angle Rc) Ψ
/-- The weight of the value u at j once that cell is open. -/
def tw (Rc : DB C V) (j : C) (Ψ : St B C V) (E : DB C V) (u : V) : ℝ := ∑ b, ‖turned Rc j Ψ b E u‖ ^ 2
theorem tot_closed (hj : Rc j = none) (hE : E j = none) (Ψ : St B C V) : tot j (wts Rc Ψ) E = ∑ u, tw Rc j Ψ E u := by
  simp only [tot, wts, rho, tw]
  rw [sum_comm, sum_comm (s := (univ : Finset V)), ← sum_add_distrib]
  exact sum_congr rfl fun b _ => (slice_norms _ _ _ _ rfl (comp_empty Rc j hj Ψ b E hE) (comp_held Rc j hj Ψ b E)).2.symm
theorem turn_le (hj : Rc j = none) (hE : E j = none) (Ψ : St B C V) (L : Set V) (g : ℝ) (hL : (Compressed.chance L : ℝ) ≤ g) :
    √(∑ u, if u ∈ L then tw Rc j Ψ E u else 0) ≤ √(held j (wts Rc Ψ) E L) + √g * √(tot j (wts Rc Ψ) E) ∧
    √(held j (wts Rc Ψ) E L) ≤ √(∑ u, if u ∈ L then tw Rc j Ψ E u else 0) + √g * √(tot j (wts Rc Ψ) E) := by
  have swap (x : B → V → ℝ) : ∑ u, (if u ∈ L then ∑ b, x b u else 0) = ∑ b, ∑ u, if u ∈ L then x b u else 0 := by
    rw [sum_comm]; exact sum_congr rfl fun u _ => by split_ifs <;> simp
  have nn (x : V → ℂ) : 0 ≤ ∑ u, if u ∈ L then ‖x u‖ ^ 2 else 0 := sum_nonneg fun u _ => by split_ifs <;> positivity
  have n (b) := (slice_norms _ _ _ _ rfl (comp_empty Rc j hj Ψ b E hE) (comp_held Rc j hj Ψ b E)).1
  have top : √g * √(∑ b, ‖comp (angle Rc) (Ψ b) E‖ ^ 2) ≤ √g * √(tot j (wts Rc Ψ) E) := by
    gcongr
    exact le_add_of_nonneg_right (sum_nonneg fun u _ => rho_nonneg _ _ _)
  have key (f xi : B → V → ℂ) (m : B → ℂ) (hm : ∀ b, ‖comp (angle Rc) (Ψ b) E‖ ^ 2 = Fintype.card V * ‖m b‖ ^ 2)
      (hx : ∀ b u, xi b u = f b u - m b) : √(∑ b, ∑ u, if u ∈ L then ‖f b u‖ ^ 2 else 0) ≤
        √(∑ b, ∑ u, if u ∈ L then ‖xi b u‖ ^ 2 else 0) + √g * √(tot j (wts Rc Ψ) E) := by
    have := root_sum (z := fun _ => 0) (y := fun b => ‖comp (angle Rc) (Ψ b) E‖ ^ 2) (Real.sqrt_nonneg g) (fun b => nn (xi b))
      (fun _ => sq_nonneg _) (fun _ => le_rfl) fun b => (show √(∑ u, if u ∈ L then ‖f b u‖ ^ 2 else 0) ≤ _ by
        rw [Real.sqrt_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_iff.2 ⟨by positivity, slice_set (f b) _ (m b) (xi b) (hm b) (hx b) L g hL⟩)
    rw [sum_const_zero, Real.sqrt_zero, add_zero] at this
    linarith
  simp only [held, wts, rho, tw, swap]
  exact ⟨key _ _ _ n (comp_held Rc j hj Ψ · E), key _ _ (fun b => -_) (fun b => by rw [norm_neg]; exact n b)
    fun b u => by rw [comp_held Rc j hj, sub_neg_eq_add, sub_add_cancel]⟩
omit [Nonempty V] in
theorem wts_open (hj : Rc j ≠ none) (hE : E j = none) (Ψ : St B C V) :
    wts Rc Ψ E = 0 ∧ ∀ u, wts Rc Ψ (E.put j u) = tw Rc j Ψ E u := by
  have a : angle Rc j = 0 := by simp [angle, hj]
  refine ⟨sum_eq_zero fun b _ => ?_, fun u => ?_⟩
  · simp [comp_at _ _ E j, a, hE, cell_zero_none]
  · simp only [tw, turned, ← a, Function.update_eq_self]; rfl
/-- A map that keeps the weight of each value at j is a query at j. -/
theorem gain_same {Ψ : St B C V} {Ψ' : St B' C V} (h : ∀ E u, tw Rc j Ψ' E u = tw Rc j Ψ E u) : Gain (wts Rc Ψ) (wts Rc Ψ') := by
  refine Hop.gain (j := j) (rho_nonneg _ _) (rho_nonneg _ _) fun E hE => ?_
  by_cases hj : Rc j = none
  · have t : tot j (wts Rc Ψ') E = tot j (wts Rc Ψ) E := by simp only [tot_closed hj hE, h]
    refine ⟨t, fun L g hL => ?_⟩
    have a := (turn_le hj hE Ψ L g hL).1
    have b := (turn_le hj hE Ψ' L g hL).2
    simp only [h, t] at b
    linarith
  · simp only [tot, held, wts_open hj hE, h]
    exact ⟨trivial, fun _ _ _ => le_add_of_nonneg_right (by positivity)⟩
omit [Nonempty V] [Fintype B] in
theorem turned_cut (Ψ : St B C V) (b : B) (v u : V) :
    turned Rc j (cut j v Ψ) b E u = if u = v then turned Rc j Ψ b E u else 0 := by
  have := comp_cut (Function.update (angle Rc) j 0) (Ψ b) j v (by simp) (E.put j u)
  rw [show E.put j u j = some u by simp [DB.put]] at this
  simp only [Option.some.injEq] at this
  exact this
theorem gain_ask (Rc : DB C V) (j : C) (Ψ : St B C V) : Gain (wts Rc Ψ) fun D => ∑ v, wts Rc (cut j v Ψ) D := by
  have := gain_same (Rc := Rc) (j := j) (Ψ := Ψ) (Ψ' := fun b : V × B => cut j b.1 Ψ b.2) fun E u => by
    have e (b : V × B) : turned Rc j (fun b : V × B => cut j b.1 Ψ b.2) b E u = _ := turned_cut Ψ b.2 b.1 u
    simp only [tw, e, Fintype.sum_prod_type]
    rw [sum_eq_single u (fun v _ hv => by simp [hv.symm]) (by simp)]
    simp
  convert this using 2 with D
  simp only [wts, rho, Fintype.sum_prod_type]
theorem gain_look (Rc : DB C V) (j : C) (Ψ : St B C V) : Gain (wts Rc Ψ) fun D => ∑ v, wts (Rc.put j v) (cut j v Ψ) D := by
  by_cases hj : Rc j = none
  swap
  · have a : angle Rc j = 0 := by simp [angle, hj]
    simpa only [wts, angle_put, ← a, Function.update_eq_self] using gain_ask Rc j Ψ
  refine Hop.gain (j := j) (rho_nonneg _ _) (fun D => sum_nonneg fun v _ => rho_nonneg _ _ _) fun E hE => ?_
  have o (v) := wts_open (Rc := Rc.put j v) (j := j) (by simp [DB.put]) hE (cut j v Ψ)
  have e (u) : ∑ v, wts (Rc.put j v) (cut j v Ψ) (E.put j u) = tw Rc j Ψ E u := by
    have t (v b) : turned (Rc.put j v) j (cut j v Ψ) b E u = turned Rc j (cut j v Ψ) b E u := by simp [turned, angle_put]
    simp only [(o _).2, tw, t, turned_cut]
    rw [sum_eq_single u (fun v _ hv => by simp [hv.symm]) (by simp)]
    simp
  refine ⟨by rw [tot_closed hj hE, tot]; simp only [e, (o _).1, sum_const_zero, zero_add], fun L g hL => ?_⟩
  have a := (turn_le hj hE Ψ L g hL).1
  have : 0 ≤ √g * √(tot j (wts Rc Ψ) E) := by positivity
  rw [held]; simp only [e]
  linarith
/-- The value reads at most one cell. -/
def OneCell {A : Type} (w : (C → V) → A) : Prop := (∃ a, ∀ h, w h = a) ∨ ∃ (j : C) (e : V → A), ∀ h, w h = e (h j)
theorem gain_perm (Rc : DB C V) (Ψ : St B C V) (π : (C → V) → Equiv.Perm B) (hπ : OneCell π) :
    Gain (wts Rc Ψ) (wts Rc fun b h => Ψ (π h b) h) := by
  rcases hπ with ⟨a, ha⟩ | ⟨j, e, he⟩
  · convert Gain.refl (wts Rc Ψ) using 1
    funext D
    simp only [ha]
    exact Equiv.sum_comp a fun b => ‖comp (angle Rc) (Ψ b) D‖ ^ 2
  · refine gain_same (j := j) fun E u => Eq.trans (sum_congr rfl fun b _ => ?_)
      (Equiv.sum_comp (e u) fun b => ‖turned Rc j Ψ b E u‖ ^ 2)
    have a := turned_cut (Rc := Rc) (j := j) (E := E) (fun b h => Ψ (π h b) h) b u u
    have a' := turned_cut (Rc := Rc) (j := j) (E := E) Ψ (e u b) u u
    rw [if_pos rfl] at a a'
    rw [← a, ← a', turned, turned]
    congr 3
    funext h
    by_cases c : h j = u <;> simp [cut, c, he]
/-- One slot of a layer. -/
theorem gain_slot {S : Quantum.Regs} (Rc : DB C V) (Ψ : St S.Basis C V) (i : Fin S.K) (val : (C → V) → S.X → S.V)
    (hv : ∀ x, OneCell (val · x)) : Gain (wts Rc Ψ) (wts Rc fun z h => Quantum.shift {i} (val h) (Ψ · h) z) := by
  let π (a : S.V) : Equiv.Perm ((Fin S.K → S.V) × S.W) :=
    ⟨fun z => (fun c => if c ∈ ({i} : Finset _) then z.1 c - a else z.1 c, z.2),
      fun z => (fun c => if c ∈ ({i} : Finset _) then z.1 c + a else z.1 c, z.2),
      fun z => Prod.ext (funext fun c => by dsimp only; split_ifs <;> simp) rfl,
      fun z => Prod.ext (funext fun c => by dsimp only; split_ifs <;> simp) rfl⟩
  have := Gain.sum (fun x => rho_nonneg _ _) fun x : Fin S.K → S.X =>
    gain_perm Rc (fun a => Ψ (x, a)) (fun h => π (val h (x i))) ((hv (x i)).imp (fun ⟨a, ha⟩ => ⟨π a, fun h => congrArg π (ha h)⟩)
      fun ⟨j, e, he⟩ => ⟨j, π ∘ e, fun h => congrArg π (he h)⟩)
  convert this using 2 with D D
  · simp only [wts, rho, Fintype.sum_prod_type]
  · rw [wts, rho, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    congr 3
    funext h
    refine congrArg (Ψ · h) (Prod.ext rfl (Prod.ext (funext fun c => ?_) rfl))
    by_cases e : c = i <;> simp [π, e]
omit [Nonempty V] in
theorem wts_act [DecidableEq B] {ι : Type} [Fintype ι] (op : ι → Matrix B B ℂ) (hop : ∑ o, (op o).conjTranspose * op o = 1)
    (Ψ : St B C V) (D : DB C V) : ∑ o, wts Rc (app (op o) Ψ) D = wts Rc Ψ D := kraus op hop Ψ (compL _ D)
end Vrf.Database
