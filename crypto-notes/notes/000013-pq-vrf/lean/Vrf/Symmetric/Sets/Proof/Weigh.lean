import Vrf.Symmetric.Sets.Proof.Model
import Vrf.Vole.AesHide.Proof.Weigh
/-! # On tables that hold the hidden cells the prover sends the simulated proof, and one choice at most fits -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {a : F.I} (ω : Ω F) (s : F.St) (w : F.Wit)

abbrev item (x : Draw a) (i : Fin (2 ^ 32)) (c : (F.P a).G.Chal) : Item F := ⟨a, made (proj a ω) s w x.cut i c, x.1.2⟩
theorem run_fake (D : Log (V F)) (φ : Option (One a) × Log (V F) → ℝ≥0∞) : mean (run (tab ω) (fake a s w) D) φ =
    mean (unif (Draw a)) fun x => ((faker _).found x.cut.1).elim (φ (none, D)) fun y =>
      φ (some (item ω s w x y.1 y.2).2, trace (tab ω) (inSet a (rest s w x.cut y.1 y.2)) ++ D) := by
  rw [mean_fake, view_tab]
  exact mean_congr _ fun x _ => congrArg _ (funext fun y => by rw [val_rest (proj a ω) s w x.cut y.1 y.2])
theorem forall_cells {x : Item F} {k r} {Q : Cell F → Prop} : (∀ c ∈ cells x k r, Q c) ↔ Q (.hash (.coins x.2.1.σ x.2.1.δ) k) ∧
    Q (.whole x.2.1.h x.2.1.plan.1) ∧ (∀ j, Q (.hi k (num (caddr _ j)) (x.2.1.coin r j))) ∧
    (∀ j, Q (.lo (x.2.1.key j) (x.2.1.arg j) (x.2.1.ans r j))) ∧ ∀ i, Q (.hash (.delta x.2.1.h i) (x.2.2 i)) := by
  simp only [cells, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, mem_toList, mem_univ,
    forall_const, and_assoc]
theorem cells_hold {x : Item F} {k r} : (∀ c ∈ cells x k r, c.Holds ω) ↔ ω.1 (.coins x.2.1.σ x.2.1.δ) = k ∧ ω.2.2 x.2.1.h = x.2.1.plan.1 ∧
    (∀ j, ω.2.2 k (num (caddr _ j)) = x.2.1.coin r j) ∧ (∀ j, ω.2.1 (x.2.1.key j) (x.2.1.arg j) = x.2.1.ans r j) ∧
    ∀ i, ω.1 (.delta x.2.1.h i) = x.2.2 i := forall_cells
theorem size_cells (x : Item F) (k r) : ((cells x k r).map Cell.size).prod =
    Nat.card Wide * Nat.card (Tops (F.P x.1)) * Nat.card (Rest (F.P x.1)) * Nat.card Dg := by
  have p {ι : Type} [Fintype ι] (f : ι → Cell F) (h : ∀ j, (f j).size = Nat.card Blk) :
      ((univ.toList.map f).map Cell.size).prod = Nat.card Blk ^ Nat.card ι := by
    rw [List.map_map, show Cell.size ∘ f = fun _ => _ from funext h, List.map_const', List.prod_replicate, length_toList,
      card_univ, Nat.card_eq_fintype_card (α := ι)]
  simp only [cells, List.cons_append, List.map_cons, List.map_append, List.prod_cons, List.prod_append]
  rw [p _ fun _ => rfl, p _ fun _ => rfl, p _ fun _ => rfl]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fun (α := Fin (2 ^ 32)), Nat.card_fun (α := Fin (F.P x.1).G.τ),
    Nat.card_fun (α := (F.P x.1).G.Inner), Nat.card_fun (α := (F.P x.1).S.Mask), Nat.card_fun (α := Block (F.P x.1)),
    Nat.card_fun (α := (F.P x.1).G.E × Fin 2), Nat.card_sum (α := Fin (F.P x.1).G.τ), Nat.card_sum (α := (F.P x.1).G.Inner),
    Nat.card_sum (α := Block (F.P x.1))]
  simp only [Cell.size, pow_add]
  rw [show Nat.card (Pt.coins (F := F) x.2.1.σ x.2.1.δ).Ans = Nat.card Dg from rfl]
  generalize Nat.card Blk ^ Nat.card (Fin (2 ^ 32)) = y
  ac_rfl
def W (x : Item F) (ω : Ω F) : ℝ≥0∞ := mean (hidden x) (weight · ω)
def Held (x : Item F) (ω : Ω F) : Prop := ∃ k r, ∀ c ∈ cells x k (fill x.2.1.unseen r), c.Holds ω
variable {ω s w}
theorem W_eq_zero {x : Item F} (h : ¬ Held x ω) : W x ω = 0 := by
  rw [W, hidden, mean_map]
  exact le_antisymm (mean_le _ fun x _ => by rw [weight, ind_neg fun a => h ⟨_, _, a⟩, mul_zero]) zero_le
theorem held (ok : (F.P a).Ok) (ex : (F.G a).Exact) (gr : (F.P a).R.Graded (F.dm + 1)) (rel : (F.P a).R.Holds (say s) w) {x : Draw a}
    {i c k r} (f : (faker _).found x.cut.1 = some (i, c))
    (h : ∀ y ∈ cells (item ω s w x i c) k (fill (item ω s w x i c).2.1.unseen r), y.Holds ω) :
    val (Cipher.tab (proj a ω)) ((ops _).prove (say s) w) = some (made (proj a ω) s w x.cut i c).π := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (cells_hold ω).1 h
  exact Cipher.held steps ok ex gr rel f ((Cipher.cells_hold _).2 ⟨h1, h2, h3, h4, fun j => congrArg (F.trim a) (h5 j)⟩)
theorem weigh (ok : (F.P a).Ok) (ex : (F.G a).Exact) (gr : (F.P a).R.Graded (F.dm + 1)) (rel : (F.P a).R.Holds (say s) w) :
    (mean (unif (Draw a)) fun x => ((faker _).found x.cut.1).elim 0 fun y => W (item ω s w x y.1 y.2) ω) ≤ 1 := by
  by_cases ex0 : ∃ x : Draw a, ∃ y ∈ (faker _).found x.cut.1, Held (item ω s w x y.1 y.2) ω
  swap
  · refine mean_le _ fun x _ => ?_
    rcases e : (faker (F.P a)).found x.cut.1 with _ | y
    · exact zero_le
    · exact (W_eq_zero fun h => ex0 ⟨x, y, e, h⟩).trans_le zero_le
  obtain ⟨⟨p₀, o₀, d₀⟩, ⟨i₀, c₀⟩, f₀, k₀, r₀, h₀⟩ := ex0
  set r₀' := fill (item ω s w (p₀, o₀, d₀) i₀ c₀).2.1.unseen r₀
  let S : ℝ≥0∞ := (Nat.card Wide * Nat.card (Tops (F.P a)) * Nat.card (Rest (F.P a)) * Nat.card Dg : ℕ)
  have one (x : Draw a) : (((faker _).found x.cut.1).elim 0 fun y => W (item ω s w x y.1 y.2) ω) ≤
      ind (x.1 = p₀) * mean (unif (Rest (F.P a))) fun r => S * (Nat.card Dg : ℝ≥0∞)⁻¹ * (ind (leanHidden (F.P a).G (w ∘ .inl) c₀ x.2.1 =
        leanHidden (F.P a).G (w ∘ .inl) c₀ o₀) * ind (fill (item ω s w (p₀, x.2) i₀ c₀).2.1.unseen r = r₀')) := by
    obtain ⟨p, o, d⟩ := x
    rcases f : (faker (F.P a)).found (Draw.cut (a := a) (p, o, d)).1 with _ | ⟨i, c⟩
    · exact zero_le
    by_cases hh : Held (item ω s w (p, o, d) i c) ω
    swap
    · exact (W_eq_zero hh).trans_le zero_le
    obtain ⟨k, r, h⟩ := hh
    have h₀ : ∀ c ∈ cells (item ω s w (p₀, o₀, d₀) i₀ c₀) k₀ r₀', c.Holds ω := h₀
    obtain ⟨e, rfl, rfl⟩ := draws_eq (Option.some.inj ((held ok ex gr rel (x := (p, o, d)) f h).symm.trans
      (held ok ex gr rel (x := (p₀, o₀, d₀)) f₀ h₀)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, a2, -, -, a5⟩ := (cells_hold ω).1 h
    obtain ⟨b1, b2, b3, b4, b5⟩ := (cells_hold ω).1 h₀
    obtain rfl : p = p₀ := Prod.ext (a2.symm.trans b2) (funext fun j => (a5 j).symm.trans (b5 j))
    rw [ind_pos rfl, one_mul, Option.elim_some, W, hidden, mean_map, mean_unif_prod, mean_comm]
    refine mean_mono _ fun r _ => ?_
    rw [ind_pos rfl, one_mul, ← mean_unif_eq k₀, mul_assoc, ← mean_mul_const, ← mean_mul]
    refine mean_mono _ fun k _ => ?_
    rw [weight, size_cells, ← ind_and]
    refine mul_le_mul_right (ind_mono fun z => ?_) _
    obtain ⟨a1, -, a3, a4, -⟩ := (cells_hold ω).1 z
    obtain rfl : k = k₀ := a1.symm.trans b1
    exact ⟨rfl, Prod.ext (funext fun j => (a3 (.inr j)).symm.trans (b3 (.inr j))) (Prod.ext
      (funext fun j => (a4 (.inr (.inl j))).symm.trans (b4 (.inr (.inl j))))
      (funext fun j => (a4 (.inr (.inr j))).symm.trans (b4 (.inr (.inr j)))))⟩
  refine (mean_mono _ fun x _ => one x).trans ?_
  rw [mean_unif_prod]
  simp only [mean_mul]
  rw [mean_mul_const, mean_unif_eq, mean_unif_prod]
  have := raw_law (ω := proj a ω) (s := s) (w := w) steps ok ex (narrow a p₀) i₀ c₀ fun y r => ind (y = leanHidden (F.P a).G (w ∘ .inl) c₀ o₀) * ind (r = r₀')
  simp only [mean_mul] at this ⊢
  erw [this]
  simp only [mean_mul_const, mean_unif_eq, S, Nat.cast_mul]
  have inv (α : Type) : (Nat.card α : ℝ≥0∞) * (Nat.card α : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.mul_inv_le_one _
  refine le_trans (le_of_eq ?_) (mul_le_one' (mul_le_one' (inv Wide) (inv (Tops (F.P a)))) (mul_le_one' (inv (Rest (F.P a))) (inv Dg)))
  ac_rfl
end Vrf.Symmetric.Sets
