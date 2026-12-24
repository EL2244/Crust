import Join.WireTests
/-! The tape: uniform symbols for cells and for the coefficients k..d, then the overwrites, give the
uniform law on Tapes, so the view is uniform on Views. That the symbols are uniform is a premise. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof
open ClaimLayer

/-- Constant fibres: f a is uniform on s. -/
theorem Pr_fibres {α β γ : Type} [Fintype α] [Fintype γ] [Nonempty γ] {f : α → β} {j : α → γ} {s : Set β}
    (h : Set.BijOn (fun a => (f a, j a)) Set.univ (s ×ˢ Set.univ)) (Ev : β → Prop) :
    Pr (fun a => Ev (f a)) = {v ∈ s | Ev v}.ncard / s.ncard := by
  have k : ∀ E : β → Prop, #{a | E (f a)} = {v ∈ s | E v}.ncard * Fintype.card γ := fun E => by
    rw [← Set.ncard_coe_finset, ← (h.injOn.mono (Set.subset_univ _)).ncard_image, ← Nat.card_eq_fintype_card,
      ← Set.ncard_univ, ← Set.ncard_prod]
    refine congrArg _ (Set.ext fun z => ⟨?_, fun ⟨⟨a, b⟩, c⟩ => ?_⟩)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨(h.mapsTo trivial).1, (mem_filter.1 ha).2⟩, trivial⟩
    · obtain ⟨u, -, rfl⟩ := h.surjOn ⟨a, c⟩
      exact ⟨u, mem_filter.2 ⟨mem_univ _, b⟩, rfl⟩
  have t := k fun _ => True
  simp only [filter_true, card_univ, and_true, Set.ofPred_mem_eq] at t
  rw [Pr, k, t, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

section row
variable {B I : Type} [Field B] [Fintype I]
theorem Cantor.nov_cells [CharP B 2] {om : ℕ → B} {n : ℕ} (h : Cantor om n) (ka : ℕ) (hk : 2 ^ ka ≤ n) :
    ∀ i p, 2 ^ ka ≤ i → p < 2 ^ ka → (nov B i).eval (om p) = 0 := by
  induction ka with
  | zero => exact fun i p a b => by rw [show p = 0 by omega, h.1, nov_zero, ite_eq_right (by omega)]
  | succ ka ih =>
    intro i p a b
    rw [nov_eq, eval_mul, eval_comp, eval_add, eval_pow, eval_pow, eval_X, h.half (b.trans_le hk),
      ih (by omega) _ _ (by omega) (by omega), mul_zero]
theorem top_zero (k : ℕ) : ∀ (l : ℕ) (t : Fin l → B), ∑ j, C (t j) * nov B (k + j) = 0 → t = 0
  | 0, _, _ => Subsingleton.elim _ _
  | l + 1, t, h => by
    have z : t (Fin.last l) = 0 := by
      have := congrArg (coeff · (k + l)) h
      have m := (nov_monic (B := B) (k + l)).1.coeff_natDegree
      rw [(nov_monic _).2] at m
      simpa [Fin.sum_univ_castSucc, m, fun j : Fin l => coeff_eq_zero_of_natDegree_lt
        ((nov_monic (B := B) (k + j)).2.trans_lt (Nat.add_lt_add_left j.2 k))] using this
    rw [Fin.sum_univ_castSucc, z, C_0, zero_mul, add_zero] at h
    exact _root_.funext (Fin.lastCases z (congrFun (top_zero k l (fun j => t j.castSucc) h)))
variable (x : I → B) {l : ℕ}
/-- The row with given cells and given coefficients k, …, k + l - 1. -/
noncomputable def rowp (c : I → B) (t : Fin l → B) : B[X] :=
  Lagrange.interpolate univ x c + ∑ j, C (t j) * nov B (Fintype.card I + j)
/-- Distinct cells on which N_i vanishes for i ≥ k. -/
def Cells : Prop := Function.Injective x ∧ ∀ i ω, Fintype.card I ≤ i → (nov B i).eval (x ω) = 0
theorem Cantor.cells [CharP B 2] {om : ℕ → B} {n ka : ℕ} (h : Cantor om n) (hk : 2 ^ ka ≤ n) (e : I ≃ Fin (2 ^ ka)) :
    Cells fun ω => om (e ω) :=
  ⟨fun a b q => e.injective (Fin.ext (h.inj _ ((e a).2.trans_le hk) _ ((e b).2.trans_le hk) q)),
    fun i ω hi => h.nov_cells ka hk i _ (by rwa [Fintype.card_congr e, Fintype.card_fin] at hi) (e ω).2⟩
variable {x} (hx : Cells x) {d : ℕ}
include hx
theorem rowp_eval (c) (t : Fin l → B) (ω) : (rowp x c t).eval (x ω) = c ω := by
  rw [rowp, eval_add, Lagrange.eval_interpolate_at_node _ hx.1.injOn (mem_univ ω), eval_finsetSum, sum_eq_zero, add_zero]
  exact fun j _ => by rw [eval_mul, hx.2 _ _ (Nat.le_add_right _ _), mul_zero]
theorem rowp_inj {c c'} {t t' : Fin l → B} (h : rowp x c t = rowp x c' t') : c = c' ∧ t = t' := by
  obtain rfl : c = c' := _root_.funext fun ω => by rw [← rowp_eval hx c t, h, rowp_eval hx]
  refine ⟨rfl, sub_eq_zero.1 (top_zero (Fintype.card I) l _ ?_)⟩
  simpa only [Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib, sub_eq_zero] using add_left_cancel h
theorem rowp_deg (hd : d + 1 = Fintype.card I + l) (c) (t : Fin l → B) : (rowp x c t).natDegree ≤ d :=
  natDegree_add_le_of_degree_le (Hide.nd (Lagrange.degree_interpolate_lt _ hx.1.injOn) (by rw [card_univ]; omega))
    (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans ((nov_monic _).2.trans_le (by omega)))
theorem rowp_onto (hd : d + 1 = Fintype.card I + l) {p : B[X]} (h : p.natDegree ≤ d) :
    ∃ t : Fin l → B, rowp x (fun ω => p.eval (x ω)) t = p := by
  obtain ⟨v, rfl⟩ := nv_onto h
  have e : rowp x (fun ω => (nv (Fintype.card I) v).eval (x ω)) (fun j : Fin l => v (Fintype.card I + j)) = nv (d + 1) v := by
    rw [rowp, ← Lagrange.eq_interpolate (f := nv (Fintype.card I) v) hx.1.injOn (deg_sum_lt _ fun i hi => (deg_lt_iff _ _).2 (.inr
      ((natDegree_C_mul_le _ _).trans_lt ((nov_monic i).2.trans_lt (mem_range.1 hi))))), hd, nv, nv, sum_range_add,
      sum_range fun j => C (v (Fintype.card I + j)) * _]
  exact ⟨_, (congrArg (rowp x · _) (_root_.funext fun ω => by rw [← e, rowp_eval hx])).trans e⟩
end row

namespace Lay
section pads
variable {B L D I S J Je G0 Gp Wc Qc : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype D]
  [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc] [Nonempty (G0 ⊕ Gp)]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m) (w : Wc → B)
theorem rd_ext {t t' : D → I → B} (h : ∀ c, Y.rd t c = Y.rd t' c) : t = t' :=
  _root_.funext fun i => _root_.funext fun ω => by simpa [rd] using h (Y.cell (i, ω))
theorem pad_same {π π' : Cl Je J × Gp → B} (h : ∀ z, z.1 ≠ Y.vo → π z = π' z) (g) :
    Y.gx w π (.inr g) = Y.gx w π' (.inr g) ∧ Y.gb w π (.inr g) = Y.gb w π' (.inr g) ∧
    Y.gc w π (.inr g) - π (Y.vo, g) = Y.gc w π' (.inr g) - π' (Y.vo, g) := by
  refine ⟨congrArg _ (sum_congr rfl fun j _ => congrArg (Y.τ.φ _) (h _ (by simp [vo]))),
    congrArg _ (sum_congr rfl fun j _ => congrArg (Y.τ.φ _) (h _ (by simp [vo]))), ?_⟩
  simp only [gc, pc, tw, Sum.elim_inr, id, ← add_sum_erase univ _ (mem_univ Y.τ.o), Tw.φo, vo]
  rw [sum_congr rfl fun j hj => congrArg (Y.τ.φ j) (h (.inr (.inr j), g) (by simpa [vo] using ne_of_mem_erase hj))]
  ring
/-- a_(v0,·) is overwritten so that X B = C. -/
noncomputable def mend (a : Cl Je J × Gp → B) (z : Cl Je J × Gp) : B :=
  if z.1 = Y.vo then a z + (Y.gx w a (.inr z.2) * Y.gb w a (.inr z.2) - Y.gc w a (.inr z.2)) else a z
theorem mend_mem (a) : Y.mend w a ∈ Y.Pads w := fun g => by
  obtain ⟨p, q, s⟩ := Y.pad_same w (π := Y.mend w a) (π' := a) (fun z h => ite_eq_right h) g
  have : Y.mend w a (Y.vo, g) = _ := ite_eq_left rfl
  rw [p, q]
  linear_combination -s - this
theorem pads_ext {π π'} (p : π ∈ Y.Pads w) (p' : π' ∈ Y.Pads w) (h : ∀ z, z.1 ≠ Y.vo → π z = π' z) : π = π' :=
  _root_.funext fun z => by
    by_cases e : z.1 = Y.vo
    · obtain ⟨_, g⟩ := z
      obtain rfl : _ = Y.vo := e
      obtain ⟨a, b, c⟩ := Y.pad_same w h g
      have := p g
      rw [a, b] at this
      linear_combination p' g - this - c
    · exact h z e
end pads

variable {B L H D U I S J Je G0 Gp Wk Sp Qc G : Type} {m l : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L]
  [Fintype H] [Fintype D] [Fintype U] [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp]
  [Fintype Wk] [Fintype Sp] [Fintype Qc] [Fintype G] [Nonempty (G0 ⊕ Gp)]
  (Y : Lay B L D I S J Je G0 Gp (Wk ⊕ Sp) Qc m) (x : I → B) (ω0 : I) (w : Wk → B)
/-- Raw symbols: cells and upper coefficients, of the masks of R and of the rows. -/
abbrev Raw (B H D U I : Type) (l : ℕ) := ((H → I → B) × (Rw D U → I → B)) × ((H → Fin l → B) × (Rw D U → Fin l → B))
variable (ρ : Raw B H D U I l)
def spare (s : Sp) : B := Y.rd (fun i => ρ.1.2 (.inl i)) (.inl (.inr s))
noncomputable def tpad : Cl Je J × Gp → B := Y.mend (Sum.elim w (Y.spare ρ)) (Y.pads fun i => ρ.1.2 (.inl i))
/-- The cells after the overwrites: wires w, a_(v0,·), Q, and cell ω0 of M0. -/
noncomputable def ovw : Rw D U → I → B := Sum.elim (Y.put (Sum.elim w (Y.spare ρ)) (Y.tpad w ρ)) fun q ω =>
  if q.1 = 0 ∧ ω = ω0 then ρ.1.2 (.inr q) ω - ∑ ω, ρ.1.2 (.inr q) ω else ρ.1.2 (.inr q) ω
noncomputable def make : (Cl Je J × Gp → B) × (H → B[X]) × (Rw D U → B[X]) :=
  (Y.tpad w ρ, fun e => rowp x (ρ.1.1 e) (ρ.2.1 e), fun i => rowp x (Y.ovw ω0 w ρ i) (ρ.2.2 i))
/-- The overwritten symbols. -/
def lost : (Wk → B) × (Gp → B) × (Qc → B) × (U → B) :=
  (fun a => Y.rd (fun i => ρ.1.2 (.inl i)) (.inl (.inl a)), fun g => Y.pads (fun i => ρ.1.2 (.inl i)) (Y.vo, g),
    fun c => Y.rd (fun i => ρ.1.2 (.inl i)) (.inr (.inr c)), fun u => ρ.1.2 (.inr (0, u)) ω0)
theorem over_sum (u) : ∑ ω, Y.ovw ω0 w ρ (.inr (0, u)) ω = 0 := by
  have : ∀ ω, Y.ovw ω0 w ρ (.inr (0, u)) ω = ρ.1.2 (.inr (0, u)) ω - if ω = ω0 then ∑ ω, ρ.1.2 (.inr (0, u)) ω else 0 :=
    fun ω => by by_cases e : ω = ω0 <;> simp [ovw, e]
  simp [this]
variable {Y x w} (h : Y.OK) (hw : ∀ sp, Y.Rel (Sum.elim w sp)) (hx : Cells x) {d : ℕ} (hd : d + 1 = Fintype.card I + l)
include hx hd
/-- Raw symbols correspond one to one to spare cells, a tape, and the overwritten symbols. -/
theorem tape_bij : Set.BijOn (fun ρ : Raw B H D U I l => ((Y.spare ρ, Y.make x ω0 w ρ), Y.lost ω0 ρ)) Set.univ
    ({z | z.2 ∈ Tapes Y.inner x (nov B (Fintype.card I)) d (fill h (hw z.1))} ×ˢ Set.univ) := by
  have ms : ∀ p q : B[X], ∑ ω, (p + nov B (Fintype.card I) * q).eval (x ω) = ∑ ω, p.eval (x ω) := fun p q =>
    sum_congr rfl fun ω _ => by rw [eval_add, eval_mul, hx.2 _ _ le_rfl, zero_mul, add_zero]
  refine ⟨fun ρ _ => ⟨⟨Y.mend_mem _ _, fun _ => rowp_deg hx hd _ _, fun _ => rowp_deg hx hd _ _,
    _root_.funext fun i => _root_.funext fun ω => rowp_eval hx _ _ ω,
    fun u => (ms _ _).trans ((sum_congr rfl fun ω _ => rowp_eval hx _ _ ω).trans (Y.over_sum ω0 w ρ u))⟩, trivial⟩, ?_, ?_⟩
  · intro ρ _ ρ' _ e
    simp only [make, lost, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2, e3, e4⟩, j1, j2, j3, j4⟩ := e
    have a := fun i => rowp_inj hx (congrFun e3 i)
    have b := fun i => rowp_inj hx (congrFun e4 i)
    refine Prod.ext (Prod.ext (_root_.funext fun i => (a i).1) (_root_.funext (Sum.rec (congrFun (Y.rd_ext
      (t := fun i => ρ.1.2 (.inl i)) (t' := fun i => ρ'.1.2 (.inl i)) ?_)) fun q => _root_.funext fun ω => ?_)))
      (Prod.ext (_root_.funext fun i => (a i).2) (_root_.funext fun i => (b i).2))
    · rintro ((c | c) | ⟨q, g⟩ | c)
      · exact congrFun j1 c
      · exact congrFun e1 c
      · by_cases v : q = Y.vo
        · exact v ▸ congrFun j2 g
        · exact (ite_eq_right v).symm.trans ((congrFun e2 (q, g)).trans (ite_eq_right v))
      · exact congrFun j3 c
    · by_cases v : q.1 = 0 ∧ ω = ω0
      · obtain ⟨j, u⟩ := q
        obtain ⟨rfl : j = 0, rfl⟩ := v
        exact congrFun j4 u
      · exact (ite_eq_right v).symm.trans ((congrFun (b (.inr q)).1 ω).trans (ite_eq_right v))
  rintro ⟨⟨sp, π, μ, φ⟩, jw, jp, jq, ju⟩ ⟨⟨p1, p2, p3, p4, p5⟩, -⟩
  choose t ht using fun e => rowp_onto hx hd (p2 e)
  choose t' ht' using fun i => rowp_onto hx hd (p3 i)
  let ρ : Raw B H D U I l := ((fun e ω => (μ e).eval (x ω), Sum.elim (fun i ω => Sum.elim (Sum.elim jw sp)
    (Sum.elim (fun z => if z.1 = Y.vo then jp z.2 else π z) jq) (Y.cell (i, ω))) fun q ω =>
      if q.1 = 0 ∧ ω = ω0 then ju q.2 else (φ (.inr q)).eval (x ω)), t, t')
  have e1 : Y.spare ρ = sp := _root_.funext fun s => by simp [spare, rd, ρ]
  have e2 : Y.tpad w ρ = π := by
    rw [tpad, e1]
    exact Y.pads_ext _ (Y.mend_mem _ _) p1 fun z v => (ite_eq_right v).trans (by simp [pads, rd, ρ, v])
  have off : ∀ q ω, ¬ (q.1 = 0 ∧ ω = ω0) → Y.ovw ω0 w ρ (.inr q) ω = (φ (.inr q)).eval (x ω) :=
    fun q ω v => (ite_eq_right v).trans (ite_eq_right v)
  have e3 : ∀ i, Y.ovw ω0 w ρ i = fun ω => (φ i).eval (x ω) := Sum.rec (fun i => by
    rw [ovw, e1, e2]; exact (congrFun p4 i).symm) fun q => _root_.funext fun ω => by
      by_cases v : q.1 = 0 ∧ ω = ω0
      swap
      · exact off q ω v
      obtain ⟨j, u⟩ := q
      obtain ⟨rfl : j = 0, rfl⟩ := v
      have s := (Y.over_sum ω w ρ u).trans ((ms _ _).symm.trans (p5 u)).symm
      rw [← add_sum_erase univ _ (mem_univ ω), ← add_sum_erase univ _ (mem_univ ω),
        sum_congr rfl fun a ha => off (0, u) a fun v => ne_of_mem_erase ha v.2] at s
      exact add_right_cancel s
  refine ⟨ρ, trivial, Prod.ext (Prod.ext e1 (Prod.ext e2 (Prod.ext (_root_.funext ht) (_root_.funext fun i => ?_)))) ?_⟩
  · exact (congrArg (rowp x · _) (e3 i)).trans (ht' i)
  · simp [lost, pads, rd, ρ]
/-- Zero knowledge from raw symbols: for all coins and any l points off the cells, the view is uniform on Views. -/
theorem tape_view (κ : Module.Basis U B L) (Γ : G → (Rw D U → B) →ₗ[B] (H → B)) (g r δ) (T : Finset B)
    (hT : ∀ ω, x ω ∉ T) (hl : #T = l) (Ev : _ → Prop) :
    Pr (fun ρ : Raw B H D U I l => Ev (view Y.inner κ x (nov B (Fintype.card I)) Γ (fill h (hw (Y.spare ρ))) g r δ T
      (Y.make x ω0 w ρ))) = {v ∈ Views Y.inner κ x (nov B (Fintype.card I)) Γ d g r δ T | Ev v}.ncard /
        (Views Y.inner κ x (nov B (Fintype.card I)) Γ d g r δ T).ncard := by
  have b := fun sp => ApprovalProof.hides Y.inner κ Γ (fill h (hw sp)) g r δ T hx.1 hT (hl ▸ hd) (nov_monic _).2 (nov_monic _).1.ne_zero
  have t := tape_bij (H := H) (U := U) ω0 h hw hx hd
  refine Pr_fibres (j := fun ρ => (Y.spare ρ, Y.lost ω0 ρ)) ⟨fun ρ _ => ⟨(b _).mapsTo (t.mapsTo trivial).1, trivial⟩,
    fun ρ _ ρ' _ e => ?_, fun z hz => ?_⟩ Ev
  · have k : ∀ sp sp' (_ : sp = sp') z z', z ∈ Tapes Y.inner x (nov B (Fintype.card I)) d (fill h (hw sp)) →
        z' ∈ Tapes Y.inner x (nov B (Fintype.card I)) d (fill h (hw sp')) →
        view Y.inner κ x (nov B (Fintype.card I)) Γ (fill h (hw sp)) g r δ T z =
        view Y.inner κ x (nov B (Fintype.card I)) Γ (fill h (hw sp')) g r δ T z' → z = z' := by
      rintro sp _ rfl z z' p q
      exact fun e => (b sp).injOn p q e
    have e1 := congrArg (·.2.1) e
    exact t.injOn trivial trivial (Prod.ext (Prod.ext e1 (k _ _ e1 _ _ (t.mapsTo trivial).1 (t.mapsTo trivial).1
      (congrArg (·.1) e))) (congrArg (·.2.2) e))
  · obtain ⟨v, sp, j⟩ := z
    obtain ⟨u, hu, rfl⟩ := (b sp).surjOn hz.1
    obtain ⟨ρ, -, e⟩ := t.surjOn (a := ((sp, u), j)) ⟨hu, trivial⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact ⟨ρ, trivial, rfl⟩
end Lay
end LoggedLedger.ApprovalProof
