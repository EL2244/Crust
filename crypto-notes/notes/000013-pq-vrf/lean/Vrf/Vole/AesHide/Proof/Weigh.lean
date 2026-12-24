import Vrf.Vole.AesHide.Proof.Held
import Vrf.Vole.AesHide.Proof.World
/-! # The hidden values are uniform, and one choice at most fits given tables -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {ω : Ω P} {s : P.St} {w : Bits P.S.Wit}

abbrev Tops (P : Params) := (Fin P.G.τ → Blk) × (P.G.Inner → Blk)
/-- For a fixed plan, the tops, the hidden nodes and the hidden blocks are uniform. -/
theorem raw_law (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (p : Plan P) (i c) (f : Tops P → Rest P → ℝ≥0∞) :
    (mean (unif (Open P)) fun o => mean (unif P.S.Draws) fun d => mean (unif (Rest P)) fun r =>
      f (leanHidden P.G (w ∘ .inl) c o) (fill (made ω s w (p, o, d) i c).unseen r)) =
    mean (unif (Tops P)) fun a => mean (unif (Rest P)) (f a) := by
  have b := (St.opens P.G (Fin 128) (Fin P.tl) Empty (Bits (Fin P.c)) (Z P) Dg (V P) P.dm 4 (node P) (w ∘ .inl) c).1
  refine .trans (mean_congr _ fun o _ => ?_) (mean_unif_congr (Equiv.ofBijective _ b) fun a => mean (unif (Rest P)) (f a))
  have u := St.oneToOne P.S P.R (Z P) (V P) (ops P) (tab ω) (say s) w (ω.1 (.salt s)) c (seeds ω (ω.1 (.salt s)) c o) ex
  have l (y : P.S.Left) : y = fun _ => 0 := funext fun j => (j.2 (ok.lead _)).elim
  have u' : Bijective fun d : P.S.Draws => (made ω s w (p, o, d) i c).unseen :=
    u.comp (f := fun d => (d, fun _ => 0)) ⟨fun _ _ h => congrArg Prod.fst h, fun y => ⟨y.1, Prod.ext rfl (l _).symm⟩⟩
  exact (mean_unif_congr (Equiv.ofBijective _ u') fun X => mean (unif (Rest P)) fun r =>
    f (leanHidden P.G (w ∘ .inl) c o) (fill X r)).trans (mean_fill ok _)
theorem mean_unif_eq {α : Type} [Fintype α] [Nonempty α] (b : α) : mean (unif α) (fun a => ind (a = b)) = (Nat.card α : ℝ≥0∞)⁻¹ := by
  rw [mean_ind_eq, PMF.uniformOfFintype_apply, Nat.card_eq_fintype_card]
theorem prod_size {ι : Type} [Fintype ι] (f : ι → Cell P) (n : ℕ) (h : ∀ j, (f j).size = n) :
    ((univ.toList.map f).map Cell.size).prod = n ^ Nat.card ι := by
  rw [List.map_map, show Cell.size ∘ f = fun _ => n from funext h, List.map_const', List.prod_replicate, length_toList,
    card_univ, Nat.card_eq_fintype_card]
theorem size_cells (m : Made P) (k r) : ((m.cells k r).map Cell.size).prod =
    Nat.card (Plan P) * Nat.card (Tops P) * Nat.card (Rest P) * Nat.card Dg := by
  simp only [Made.cells, List.cons_append, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
  rw [prod_size _ (Nat.card Blk) fun _ => rfl, prod_size _ (Nat.card Blk) fun _ => rfl, prod_size _ (Nat.card P.G.Chal) fun _ => rfl]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun (β := P.G.Chal), Nat.card_fun (α := Fin P.G.τ),
    Nat.card_fun (α := P.G.Inner), Nat.card_fun (α := P.S.Mask), Nat.card_fun (α := Block P), Nat.card_fun (α := P.G.E × Fin 2),
    Nat.card_sum (α := Fin P.G.τ), Nat.card_sum (α := P.G.Inner), Nat.card_sum (α := Block P)]
  simp only [Cell.size, pow_add]
  rw [show Nat.card (Pt.coins (P := P) m.σ m.δ).Ans = Nat.card Dg from rfl]
  generalize Nat.card P.G.Chal ^ Nat.card (Fin (2 ^ 32)) = a
  ac_rfl
/-- The weight of a proof's hidden cells. -/
def Made.W (m : Made P) (ω : Ω P) : ℝ≥0∞ := mean m.hidden (weight · ω)
def Made.Held (m : Made P) (ω : Ω P) : Prop := ∃ k r, ∀ a ∈ m.cells k (fill m.unseen r), a.Holds ω
theorem Made.W_eq_zero {m : Made P} (h : ¬ m.Held ω) : m.W ω = 0 := by
  rw [Made.W, Made.hidden, mean_map]
  exact le_antisymm (mean_le _ fun x _ => by rw [weight, ind_neg fun a => h ⟨_, _, a⟩, mul_zero]) zero_le
theorem draws_eq {x x' : Drawn P} {i i' c c'} (h : (made ω s w x i c).π = (made ω s w x' i' c').π) :
    x.2 = x'.2 ∧ i = i' ∧ c = c' := by
  obtain ⟨a1, a2, a3, a4⟩ := made_later ω s w x i c
  obtain ⟨b1, b2, b3, b4⟩ := made_later ω s w x' i' c'
  rw [h] at a1 a2 a3 a4
  exact ⟨Prod.ext (congrArg Proof.opening h) (Prod.ext (congrArg Proof.fix h) (Prod.ext (congrArg Proof.garbled h)
    (Prod.ext (congrArg Proof.hidden h) (Prod.ext (a1.symm.trans b1) (Prod.ext (a2.symm.trans b2) (funext fun e => e.elim)))))),
    a4.symm.trans b4, a3.symm.trans b3⟩
theorem weigh (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (rel : P.R.Holds (say s) w) :
    (mean (unif (Drawn P)) fun x => ((faker P).found x.1).elim 0 fun y => (made ω s w x y.1 y.2).W ω) ≤ 1 := by
  by_cases ex0 : ∃ x : Drawn P, ∃ y ∈ (faker P).found x.1, (made ω s w x y.1 y.2).Held ω
  swap
  · refine mean_le _ fun x _ => ?_
    rcases e : (faker P).found x.1 with _ | y
    · exact zero_le
    · exact (Made.W_eq_zero fun h => ex0 ⟨x, y, e, h⟩).trans_le zero_le
  obtain ⟨⟨p₀, o₀, d₀⟩, ⟨i₀, c₀⟩, f₀, k₀, r₀, h₀⟩ := ex0
  set r₀' := fill (made ω s w (p₀, o₀, d₀) i₀ c₀).unseen r₀
  let S : ℝ≥0∞ := (Nat.card (Plan P) * Nat.card (Tops P) * Nat.card (Rest P) * Nat.card Dg : ℕ)
  have one (x : Drawn P) : (((faker P).found x.1).elim 0 fun y => (made ω s w x y.1 y.2).W ω) ≤
      ind (x.1 = p₀) * mean (unif (Rest P)) fun r => S * (Nat.card Dg : ℝ≥0∞)⁻¹ * (ind (leanHidden P.G (w ∘ .inl) c₀ x.2.1 =
        leanHidden P.G (w ∘ .inl) c₀ o₀) * ind (fill (made ω s w (p₀, x.2) i₀ c₀).unseen r = r₀')) := by
    obtain ⟨p, o, d⟩ := x
    rcases f : (faker P).found p with _ | ⟨i, c⟩
    · exact zero_le
    by_cases hh : (made ω s w (p, o, d) i c).Held ω
    swap
    · exact (Made.W_eq_zero hh).trans_le zero_le
    obtain ⟨k, r, h⟩ := hh
    have f₀ : (faker P).found p₀ = some (i₀, c₀) := f₀
    have h₀ : ∀ a ∈ (made ω s w (p₀, o₀, d₀) i₀ c₀).cells k₀ r₀', a.Holds ω := h₀
    obtain ⟨e, rfl, rfl⟩ := draws_eq (Option.some.inj ((held St ok ex gr rel (x := (p, o, d)) f h).symm.trans
      (held St ok ex gr rel (x := (p₀, o₀, d₀)) f₀ h₀)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, a2, -, -, a5⟩ := (cells_hold ω).1 h
    obtain ⟨b1, b2, b3, b4, b5⟩ := (cells_hold ω).1 h₀
    obtain rfl : p = p₀ := Prod.ext (a2.symm.trans b2) (funext fun j => (a5 j).symm.trans (b5 j))
    rw [ind_pos rfl, one_mul, Option.elim_some, Made.W, Made.hidden, mean_map, mean_unif_prod, mean_comm]
    refine mean_mono _ fun r _ => ?_
    rw [ind_pos rfl, one_mul, ← mean_unif_eq k₀, mul_assoc, ← mean_mul_const, ← mean_mul]
    refine mean_mono _ fun k _ => ?_
    rw [weight, size_cells, ← ind_and]
    refine mul_le_mul_right (ind_mono fun a => ?_) _
    obtain ⟨a1, -, a3, a4, -⟩ := (cells_hold ω).1 a
    obtain rfl : k = k₀ := a1.symm.trans b1
    exact ⟨rfl, Prod.ext (funext fun j => (a3 (.inr j)).symm.trans (b3 (.inr j))) (Prod.ext
      (funext fun j => (a4 (.inr (.inl j))).symm.trans (b4 (.inr (.inl j))))
      (funext fun j => (a4 (.inr (.inr j))).symm.trans (b4 (.inr (.inr j)))))⟩
  refine (mean_mono _ fun x _ => one x).trans ?_
  rw [mean_unif_prod]
  simp only [mean_mul]
  rw [mean_mul_const, mean_unif_eq, mean_unif_prod]
  have := raw_law (ω := ω) (s := s) (w := w) St ok ex p₀ i₀ c₀ fun a r => ind (a = leanHidden P.G (w ∘ .inl) c₀ o₀) * ind (r = r₀')
  simp only [mean_mul] at this ⊢
  rw [this]
  simp only [mean_mul, mean_mul_const, mean_unif_eq, S, Nat.cast_mul]
  have inv (α : Type) : (Nat.card α : ℝ≥0∞) * (Nat.card α : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.mul_inv_le_one _
  refine le_trans (le_of_eq ?_) (mul_le_one' (mul_le_one' (inv (Plan P)) (inv (Tops P))) (mul_le_one' (inv (Rest P)) (inv Dg)))
  ac_rfl
/-- The birthday bound for the blocks of the coins. -/
theorem clash_le (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (p : Plan P) (i c) :
    (mean (unif (Open P × P.S.Draws)) fun x => (made ω s w (p, x) i c).clash) ≤ 148 ^ 2 / 2 ^ 129 := by
  rw [mean_unif_prod]
  refine (raw_law (ω := ω) (s := s) (w := w) St ok ex p i c fun a r => ind (¬ Injective (Sum.elim a.1 r.1))).le.trans' (le_of_eq ?_) |>.trans ?_
  · refine mean_congr _ fun o _ => mean_congr _ fun d _ => mean_congr _ fun r _ => ?_
    congr 3; funext j; cases j <;> rfl
  let e := Fintype.equivFin (Coin P)
  let T := (univ ×ˢ univ).filter fun y : Fin (card (Coin P)) × Fin (card (Coin P)) => y.1 < y.2
  let f (x : Tops P × Rest P) : Coin P → Blk := Sum.elim x.1.1 x.2.1
  rw [← mean_unif_prod fun x : Tops P × Rest P => ind (¬ Injective (f x))]
  calc _ ≤ mean (unif (Tops P × Rest P)) fun x => ∑ y ∈ T, ind (f x (e.symm y.1) + f x (e.symm y.2) = 0) := by
        refine mean_mono _ fun x _ => (ind_mono fun h => ?_).trans (ind_exists_mem_le T _)
        obtain ⟨a, b, h, ne⟩ := Function.not_injective_iff.1 h
        rcases lt_or_gt_of_ne (e.injective.ne ne) with l | l
        · exact ⟨(e a, e b), by simpa [T] using l, by simp [h, blk_add_self]⟩
        · exact ⟨(e b, e a), by simpa [T] using l, by simp [h, blk_add_self]⟩
    _ ≤ ∑ y ∈ T, 1 / 2 ^ 128 := by
        rw [mean_sum]
        refine sum_le_sum fun y hy => ?_
        have ne : e.symm y.1 ≠ e.symm y.2 := e.symm.injective.ne (mem_filter.1 hy).2.ne
        generalize e.symm y.1 = a at ne; generalize e.symm y.2 = b at ne
        let κ (t : Blk) : Tops P × Rest P := ((fun j => if .inl j = a then t else 0, 0), (fun j => if .inr j = a then t else 0, 0))
        have k (t x j) : f (x + κ t) j = f x j + if j = a then t else 0 := by cases j <;> rfl
        exact (mean_shift _ (fun t => Equiv.addRight (κ t)) (fun t x => by
          simp only [Equiv.coe_addRight, k, if_true, if_neg ne.symm, add_zero]; exact add_right_comm ..) 0).trans_eq' rfl
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Finset.card_product_filter_lt, card_univ, Fintype.card_fin]
        have : card (Coin P) ≤ 148 := by
          have := ok.trees; have := ok.masks
          simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_eq_zero]; omega
        have : ((card (Coin P)).choose 2 : ℝ≥0∞) ≤ 148 ^ 2 / 2 := by
          refine (Nat.cast_le.2 (Nat.choose_le_choose 2 this)).trans ?_
          rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num [Nat.choose_two_right]
        refine (mul_le_mul_left this _).trans_eq ?_
        rw [one_div, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← pow_succ']
end Vrf.Vole.Cipher
