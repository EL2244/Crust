import Vrf.Qrom.Proof.Samples.Tensor
/-! # Samples, part three: the cache, and a test on it -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Finset Function Sum
set_option linter.unusedSectionVars false
variable {X Y B : Type} {n : ℕ} [Fintype X] [Fintype Y] [Fintype B] {p : Y → ℝ}

def top (full : X ⊕ Fin n → Bool) (x : X) : ℕ := #{x' | x' ≠ x ∧ full (inl x')}
def cell (full : X ⊕ Fin n → Bool) (x : X) : Option ((X ⊕ Fin n) × (X ⊕ Fin n)) :=
  if h : top full x < n then
    if full (inl x) ∧ ¬full (inr ⟨_, h⟩) then some (inl x, inr ⟨_, h⟩)
    else if full (inr ⟨_, h⟩) ∧ ¬full (inl x) then some (inr ⟨_, h⟩, inl x) else none
  else none
theorem cell_some {full : X ⊕ Fin n → Bool} {x e} (h : cell full x = some e) : full e.1 ∧ ¬full e.2 ∧
    ∃ k : top full x < n, e = (inl x, inr ⟨_, k⟩) ∨ e = (inr ⟨_, k⟩, inl x) := by
  unfold cell at h
  split_ifs at h with k a b <;> cases h
  · exact ⟨a.1, a.2, k, .inl rfl⟩
  · exact ⟨b.1, b.2, k, .inr rfl⟩
theorem top_congr {full full' : X ⊕ Fin n → Bool} {x} (h : ∀ x', x' ≠ x → full (inl x') = full' (inl x')) : top full x = top full' x :=
  congrArg _ (filter_congr fun x' _ => and_congr_right fun c => by rw [h x' c])
theorem cell_swap {full : X ⊕ Fin n → Bool} {x e} (h : cell full x = some e) : cell (full ∘ Equiv.swap e.1 e.2) x = some e.swap := by
  obtain ⟨a, b, k, c⟩ := cell_some h
  have t : top (full ∘ Equiv.swap e.1 e.2) x = top full x := top_congr fun x' c' => by
    rcases c with rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne, c']
  unfold cell
  rw [dif_pos (t ▸ k)]
  simp only [t]
  rcases c with rfl | rfl <;> simp_all
abbrev shape {J C : Type} (ρ : J → Option C) : J → Bool := fun c => (ρ c).isSome
theorem shape_update {J C : Type} [DecidableEq J] {ρ : J → Option C} {e} (h : shape ρ e) (y : C) : shape (update ρ e (some y)) = shape ρ := by
  funext c
  by_cases u : c = e
  · subst u; simpa [shape] using h
  · simp [shape, update_of_ne u]

variable (q : B → Option X)
def en (a : (X ⊕ Fin n → Option Y) × B) := (q a.2).bind (cell (shape a.1))
variable {q}
theorem en_some {a : (X ⊕ Fin n → Option Y) × B} {e} (h : en q a = some e) : ∃ x, q a.2 = some x ∧ cell (shape a.1) x = some e :=
  Option.bind_eq_some_iff.1 h
theorem en_swap {a : (X ⊕ Fin n → Option Y) × B} {e} (h : en q a = some e) : en q (a.1 ∘ Equiv.swap e.1 e.2, a.2) = some e.swap := by
  obtain ⟨x, hx, c⟩ := en_some h
  rw [en, hx]; exact cell_swap c
theorem en_full {a : (X ⊕ Fin n → Option Y) × B} {e} (h : en q a = some e) : shape a.1 e.1 :=
  let ⟨_, _, c⟩ := en_some h; (cell_some c).1
theorem en_update {a : (X ⊕ Fin n → Option Y) × B} {e} (h : en q a = some e) (y) : en q (update a.1 e.1 (some y), a.2) = some e := by
  unfold en; dsimp only; rw [shape_update (en_full h)]; exact h
variable (q)
def fl (a : (X ⊕ Fin n → Option Y) × B) : (X ⊕ Fin n → Option Y) × B := (en q a).elim a fun e => (a.1 ∘ Equiv.swap e.1 e.2, a.2)
def θ (a : Y × (X ⊕ Fin n → Option Y) × B) : Y × (X ⊕ Fin n → Option Y) × B :=
  (en q a.2).elim a fun e => ((a.2.1 e.1).getD a.1, update a.2.1 e.1 (some a.1), a.2.2)
variable (p n) in
def cache : Flip (wt₂ (J := X ⊕ Fin n) (B := B) p) p where
  fl := fl q
  θ := θ q
  fl_fl a := by
    cases h : en q a with
    | none => simp [fl, h]
    | some e => simp [fl, h, en_swap h, comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_comm e.2]
  w_fl a := by
    cases h : en q a with
    | none => simp [fl, h]
    | some e => simp only [fl, h, Option.elim, wt₂, wt_perm]
  θ_θ a := by
    cases h : en q a.2 with
    | none => simp [θ, h]
    | some e =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (en_full h)
      have : update a.2.1 e.1 (some y) = a.2.1 := hy ▸ update_eq_self _ _
      simp [θ, h, en_update h, hy, this]
  w_θ a := by
    cases h : en q a.2 with
    | none => simp [θ, h]
    | some e =>
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (en_full h)
      simp only [θ, h, Option.elim, wt₂, wt, hy, Option.getD_some]
      rw [← mul_prod_erase _ _ (mem_univ e.1), ← mul_prod_erase _ (fun j => w₀ p (a.2.1 j)) (mem_univ e.1), hy, update_self,
        prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
      exact mul_left_comm _ _ _
  idem y y' a := by
    cases h : en q a with
    | none => simp [θ, h]
    | some e => simp [θ, h, en_update h]
  comm y a := by
    cases h : en q a with
    | none => simp [θ, fl, h]
    | some e => simp [θ, fl, h, en_update h, en_swap h, update_comp_equiv]

/-- The stack holds a spare cell for each place from the number of samples in the table on. -/
def Stacked (ρ : X ⊕ Fin n → Option Y) : Prop := ∀ j : Fin n, (ρ (inr j)).isSome ↔ #{x | (ρ (inl x)).isSome} ≤ j
variable (n) in
/-- A state on tables, beside spare cells that hold fresh samples. -/
def spare (g : (X → Option Y) × B → ℂ) (a : (X ⊕ Fin n → Option Y) × B) : ℂ := if Stacked a.1 then g (a.1 ∘ inl, a.2) else 0
variable {q} (one : ∑ y, p y = 1)
include one
theorem sq_spare (g : (X → Option Y) × B → ℂ) : sq (wt₂ p) (spare n g) = sq (wt₂ p) g := by
  simp only [sq, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z _ => ?_
  rw [← (Equiv.sumArrowEquivProdArrow X (Fin n) (Option Y)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun D _ => ?_
  have e (st : Fin n → Option Y) : wt₂ p (Sum.elim D st, z) * ‖spare n g (Sum.elim D st, z)‖ ^ 2 =
      (∏ j, w₀ p (st j) * if ((st j).isSome ↔ #{x | (D x).isSome} ≤ j) then 1 else 0) * (wt₂ p (D, z) * ‖g (D, z)‖ ^ 2) := by
    rw [prod_mul_distrib, Fintype.prod_boole]
    simp only [spare, wt₂, wt, Fintype.prod_sum_type, elim_inl, elim_inr, elim_comp_inl]
    by_cases c : ∀ j : Fin n, (st j).isSome ↔ #{x | (D x).isSome} ≤ j
    · rw [if_pos c, if_pos (show Stacked (Sum.elim D st) from c)]; ring
    · rw [if_neg c, if_neg (show ¬Stacked (Sum.elim D st) from c)]; simp
  refine (sum_congr rfl fun st _ => e st).trans ?_
  rw [← sum_mul, ← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    fun (j : Fin n) o => w₀ p o * if (o.isSome ↔ #{x | (D x).isSome} ≤ j) then 1 else 0, prod_eq_one, one_mul]
  intro j _
  by_cases c : #{x | (D x).isSome} ≤ j <;> simp [Fintype.sum_option, c, w₀, one]
theorem proj_none {a : (X ⊕ Fin n → Option Y) × B} (h : en q a = none) (u) : (cache n p q).proj u a = u a := by
  simp [Flip.proj, cache, θ, h, ← sum_mul, one' one]
omit one in
theorem proj_some {a : (X ⊕ Fin n → Option Y) × B} {e} (h : en q a = some e) (u) :
    (cache n p q).proj u a = ∑ y, (p y : ℂ) * u (update a.1 e.1 (some y), a.2) := by
  simp [Flip.proj, cache, θ, h]
theorem clear (g : (X → Option Y) × B → ℂ) (a) : (spare n g - (cache n p q).proj (spare n g)) a = 0 ∨
    (spare n g - (cache n p q).proj (spare n g)) ((cache n p q).fl a) = 0 := by
  have st {a : (X ⊕ Fin n → Option Y) × B} {j c} (h : en q a = some (inr j, c)) :
      (spare n g - (cache n p q).proj (spare n g)) a = 0 := by
    have e (y : Y) : spare n g (update a.1 (inr j) (some y), a.2) = spare n g a := by
      have := shape_update (en_full h) y
      simp only [spare, update_inr_comp_inl]
      refine if_congr (forall_congr' fun i => ?_) rfl rfl
      rw [show (update a.1 (inr j) (some y) (inr i)).isSome = _ from congrFun this (inr i)]
      simp
    simp [proj_some h, e, ← sum_mul, one' one]
  cases h : en q a with
  | none => exact .inl (by simp [proj_none one h])
  | some e =>
    obtain ⟨x, -, c⟩ := en_some h
    obtain ⟨-, -, k, rfl | rfl⟩ := cell_some c
    · exact .inr (st (c := inl x) (by simpa [cache, fl, h] using en_swap h))
    · exact .inl (st h)
/-- The exact test turns the point, while the stack is not empty. -/
theorem exact_spare (g g' : (X → Option Y) × B → ℂ)
    (hg : ∀ D z, g' (D, z) = (q z).elim (g (D, z)) fun x => ∑ b, turn p (D x) b * g (update D x b, z))
    (room : ∀ D z x, q z = some x → g (D, z) ≠ 0 → #{x' | x' ≠ x ∧ (D x').isSome} < n) :
    (cache n p q).exact (spare n g) = spare n g' := by
  funext ⟨ρ, z⟩
  have nil (h : en q (ρ, z) = none) : (cache n p q).exact (spare n g) (ρ, z) = spare n g (ρ, z) := by
    have : (cache n p q).fl (ρ, z) = (ρ, z) := by simp [cache, fl, h]
    simp [Flip.exact, this]
  cases hx : q z with
  | none => rw [nil (by simp [en, hx])]; simp [spare, hg, hx]
  | some x =>
  by_cases k : top (shape ρ) x < n
  swap
  · rw [nil (by simp [en, hx, cell, k])]
    have z0 (b) : g (update (ρ ∘ inl) x b, z) = 0 := by_contra fun c => k (lt_of_eq_of_lt
      (congrArg Finset.card (filter_congr fun x' _ => and_congr_right fun c => by simp [update_of_ne c])) (room _ _ _ hx c))
    have : g (ρ ∘ inl, z) = 0 := by rw [← z0 ((ρ ∘ inl) x), update_eq_self]
    simp [spare, hg, hx, z0, this]
  let b : Fin n := ⟨_, k⟩
  let put (o o' : Option Y) := update (update ρ (inl x) o) (inr b) o'
  let rest := ∀ j, j ≠ b → ((ρ (inr j)).isSome ↔ b < j)
  have tp (o o') : top (shape (put o o')) x = b := top_congr fun x' c => by simp [put, shape, c]
  have val (g : (X → Option Y) × B → ℂ) (o o') :
      spare n g (put o o', z) = if (o'.isSome ↔ ¬o.isSome) ∧ rest then g (update (ρ ∘ inl) x o, z) else 0 := by
    have sz : #{x' | (put o o' (inl x')).isSome} = b + o.isSome.toNat := by
      rw [← tp o o', top, ← card_filter_add_card_filter_not (fun x' => x' ≠ x), filter_filter, filter_filter]
      simp only [and_comm, not_not]
      congr 1
      rw [filter_congr (q := fun x' => x' = x ∧ o.isSome) fun x' _ => and_congr_right fun e => by simp [e, put]]
      cases o
      · simp
      · simpa using card_eq_one.2 ⟨x, by ext; simp⟩
    refine if_congr ?_ (by simp [put]) rfl
    simp only [Stacked, sz]
    refine Iff.trans (b := _ ∧ ∀ j, j ≠ b → _) ⟨fun H => ⟨H b, fun j _ => H j⟩, fun H j => if e : j = b then e ▸ H.1 else H.2 j e⟩ ?_
    refine and_congr (by cases o <;> simp [put]) ?_
    refine forall₂_congr fun j c => ?_
    have : (j : ℕ) ≠ b := fun e => c (Fin.ext e)
    simp only [put, update_of_ne (inr_injective.ne c), ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, Fin.lt_def]
    cases o <;> simp <;> omega
  have ce (o o') : en q (put o o', z) = if o.isSome ∧ ¬o'.isSome then some (inl x, inr b)
      else if o'.isSome ∧ ¬o.isSome then some (inr b, inl x) else none := by
    simp only [en, hx, Option.bind_some, cell, tp, b.2, dif_pos]
    simp [put, shape]
  have sw (o o') : put o o' ∘ Equiv.swap (inl x) (inr b) = put o' o := by
    rw [Equiv.comp_swap_eq_update]; simp [put, update_comm]
  have ua (o o' v) : update (put o o') (inl x) v = put v o' := by simp [put, update_comm]
  have ub (o o' v) : update (put o o') (inr b) v = put o v := by simp [put]
  have self : ρ = put (ρ (inl x)) (ρ (inr b)) := by simp [put]
  generalize ρ (inl x) = o, ρ (inr b) = o' at self
  have ex (e) (h : en q (put o o', z) = some e) : (cache n p q).exact (spare n g) (put o o', z) = spare n g (put o o', z) -
      ∑ y, (p y : ℂ) * spare n g (update (put o o') e.1 (some y), z) +
      ∑ y, (p y : ℂ) * spare n g (update (put o o' ∘ Equiv.swap e.1 e.2) e.2 (some y), z) := by
    have : (cache n p q).fl (put o o', z) = (put o o' ∘ Equiv.swap e.1 e.2, z) := by simp [cache, fl, h]
    simp only [Flip.exact, Pi.add_apply, Pi.sub_apply, comp_apply, this, proj_some h, proj_some (en_swap h)]
    rfl
  rw [self] at nil
  conv_lhs => rw [self]
  conv_rhs => rw [self, val, hg, hx]
  rcases o with _ | y <;> rcases o' with _ | y'
  · rw [nil (by simp [ce]), val]; simp
  · rw [ex (inr b, inl x) (by simp [ce])]
    simp only [Equiv.swap_comm (inr b), sw, ua, ub, val]
    by_cases r : rest <;> simp [r, Fintype.sum_option, turn, ← sum_mul, one' one]
  · rw [ex (inl x, inr b) (by simp [ce])]
    simp only [sw, ua, ub, val]
    by_cases r : rest <;> simp [r, Fintype.sum_option, turn, ← sum_mul, one' one, sub_mul, sum_sub_distrib]
    ring
  · rw [nil (by simp [ce]), val]; simp
end Vrf.Qrom.Samples
