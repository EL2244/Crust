import ThreeXors.IndependentFactors.QuadraticGenerator.SettingAndInclusions
import ThreeXors.IndependentFactors.Share.SumsOverClasses

/-! # The view, and the two distributions

The *view* of Section 21.6 lists the tables that have to look uniform: the aggregates of the sharing, all posts, and the
masked tables of the boxes. The role sums of the generator are linear in the view, apart from Y₀ and the cofactors.

This file has the first step of the proof of Theorem 21.22. On a uniform view, the expression Ψ (`output`) is
distributed as the generator if its bit is 0, and is uniform if its bit is 1. -/

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Classical

/-- The post space of an owner (Definition 21.1): each of its posts is blind to its window. -/
abbrev Board.room {X I : Type} (b : Board X I) (o : I) : Submodule F2 (b.Post o → Table X) :=
  .pi Set.univ fun i => Bl (b.win o i)

/-- Any values of the aggregates, each in its space, come from a valid posting. -/
theorem Board.exists_total {X I : Type} [Fintype I] {b : Board X I} {y : b.L → Table X} (h : ∀ l, y l ∈ b.space l) :
    ∃ po, b.Valid po ∧ ∀ l, b.total po l = y l := by
  obtain ⟨t, mem, sum⟩ := exists_sum_fiber (cls := fun p : Σ o, b.Post o => b.letter p.1 p.2)
    (S := fun p => Bl (b.win p.1 p.2)) (y := y) fun l => by simpa only [iSup_sigma, space] using h l
  exact ⟨fun o i => t ⟨o, i⟩, fun o i => mem ⟨o, i⟩, fun l => by
    simpa only [total, Finset.sum_filter, Fintype.sum_sigma] using sum l⟩

namespace Quad

section Names
variable {V Cm Jx : Type}

/-- The box (u, a, e): one summand of the left or right mask of a wire. -/
def mask : Wire V Cm Jx → Fin 2 → Cm → Item V Cm ⊕ Gate V Cm Jx × Fin 2 × Cm
  | .inl u, a, j => .inl (u, a, j)
  | .inr g, a, j => .inr (g, a, j)

/-- The sector of a wire: `none` for an input wire, and the side of its item for a gate. -/
def plane : Wire V Cm Jx → Option (Fin 2) := Sum.elim (fun _ => none) fun g => some g.1.2.1

theorem partner_mask (x : Wire V Cm Jx) (a j j') : Windows.partner (mask x a j) j' = some (mask x a.rev j') := by
  cases x <;> rfl

/-- A sum over all boxes is the term of K_* plus a sum over the wires, sides and summands. -/
theorem sum_over_boxes [Fintype V] [Fintype Cm] [Fintype Jx] {M : Type} [AddCommMonoid M] (f : Cell V Cm Jx → M) :
    ∑ κ, f κ = f none + ∑ x, ∑ a, ∑ j, f (some (mask x a j)) := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, mask, Fintype.sum_prod_type (α₂ := Fin 2 × Cm),
    Fintype.sum_prod_type (α₁ := Fin 2) (α₂ := Cm)]

end Names

namespace Setting
variable {X V Cm Jx : Type} [Fintype X] [DecidableEq X] [Fintype V] [Fintype Cm] [Fintype Jx] (T : Setting X V Cm Jx)

/-- A view consists of the aggregates of the sharing, the posts of the copy of the shares, the masked table and the
posts of each box, and the posts of the copy of the unknown terms. -/
abbrev View : Type :=
  ((T.share.L → Table X) × T.copy.Posts) × (∀ κ, Table X × (T.opening.Post κ → Table X)) × T.norm.Posts

/-- The space in which the view looks uniform. -/
def views : Submodule F2 T.View :=
  ((Submodule.pi Set.univ T.share.space).prod (.pi Set.univ T.copy.room)).prod
    ((Submodule.pi Set.univ fun κ => (Bl (T.w.cell κ)).prod (T.opening.room κ)).prod (.pi Set.univ T.norm.room))

variable {T}

/-- The values of the aggregates in a view. -/
noncomputable def letter (v : T.View) : T.Letter → Table X :=
  Sum.elim (T.opening.total fun κ => (v.2.1 κ).2) (Sum.elim (T.norm.total v.2.2) (Sum.elim v.1.1 (T.copy.total v.1.2)))

/-- The factor `a` of the product of the sector `π`: the sum of the masked tables of its wires on that side. -/
noncomputable def factor (v : T.View) (π : Option (Fin 2)) (a : Fin 2) : Table X :=
  ∑ x with plane x = π, ∑ j, (v.2.1 (some (mask x a j))).1

/-- The table Ψ: the output of the generator on the role sums of the view, with Y₀ = `u` and the cofactors `ξ`, plus `b`
times K_*. -/
noncomputable def output (b : F2) (u : Table X) (ξ : T.Letter → Table X) (v : T.View) : Table X :=
  u + ∑ π, factor v π 0 * factor v π 1 + ∑ l, letter v l * ξ l + b • (v.2.1 none).1

/-- Ψ is quadratic in the view, so it has a small circuit. -/
theorem degLE_output (b u) (ξ : T.Letter → Table X) : DegLE (output b u ξ) 2 := by
  have factor (π a) : IsAffine fun v : T.View => factor v π a := .sum _ fun x => .sum _ fun j => by fun_prop
  have letter (l) : IsAffine fun v : T.View => letter v l := by
    obtain l | l | l | l := l <;> dsimp only [Setting.letter, Sum.elim_inl, Sum.elim_inr, Board.total]
    all_goals fun_prop
  exact (((DegLE.const u).add (.sum _ fun π _ => (factor π 0).degLE_mul (factor π 1))).add
    (.sum _ fun l _ => (letter l).degLE_mul (.const _))).add
    ((IsAffine.degLE_pi (.const_smul b (by fun_prop))).mono one_le_two)

/-- The role sums that come from a view, a table Y₀ and cofactors. -/
private noncomputable def word (p : T.views × T.U × ∀ l, T.Ξ l) :
    Option ((Option (Fin 2) ⊕ T.Letter) × Fin 2) → Table X
  | none => p.2.1
  | some (.inl π, a) => factor (p.1 : T.View) π a
  | some (.inr l, a) => if a = 0 then letter (p.1 : T.View) l else p.2.2 l

/-- The role sums are linear in the view, Y₀ and the cofactors. -/
private theorem word_add (p q : T.views × T.U × ∀ l, T.Ξ l) (o) : word (p + q) o = word p o + word q o := by
  obtain _ | ⟨π | l, a⟩ := o
  · rfl
  · simp [word, factor, Finset.sum_add_distrib]
  · simp only [word]
    split_ifs
    · obtain l | l | l | l := l <;> simp [letter, Board.total, Finset.sum_add_distrib]
    · rfl

/-- The space of a factor of a sector is spanned by the windows of its boxes. -/
private theorem words_sector (π a) : T.words (some (.inl π, a)) =
    ⨆ (γ : Wire V Cm Jx × Cm) (_ : plane γ.1 = π), Bl (T.w.cell (some (mask γ.1 a γ.2))) := by
  cases π <;> simp [words, iSup_prod, iSup_sum, plane, mask, Windows.cell, iSup_comm (ι := _ = _)]

/-- Each role sum lies in its space. -/
private theorem word_mem (p : T.views × T.U × ∀ l, T.Ξ l) (o) : word p o ∈ T.words o := by
  obtain ⟨⟨v, ⟨pub, sides⟩, cells, debts⟩, u, ξ⟩ := p
  obtain _ | ⟨π | l, a⟩ := o
  · exact u.2
  · rw [words_sector]
    exact sum_mem fun x hx => sum_mem fun j _ => Submodule.mem_iSup_of_mem (x, j)
      (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 hx).2 (cells _ trivial).1)
  · simp only [word, words]
    split_ifs
    · obtain l | l | l | l := l
      exacts [Board.Valid.total_mem (fun κ i => (cells κ trivial).2 i trivial) l,
        Board.Valid.total_mem (fun d i => debts d trivial i trivial) l, pub l trivial,
        Board.Valid.total_mem (fun o i => sides o trivial i trivial) l]
    · exact (ξ l).2

/-- Any values of K_*, of the factors of the sectors and of the aggregates, each in its space, come from a view. -/
private theorem exists_view (z : Table X) (y : ∀ o, T.words o) : ∃ v ∈ T.views, (v.2.1 none).1 = z ∧
    (∀ π a, factor v π a = y (some (.inl π, a))) ∧ ∀ l, letter v l = y (some (.inr l, 0)) := by
  -- Split the factors of the sectors among their boxes, and the aggregates among their posts.
  choose t mem sum using fun a => exists_sum_fiber (y := fun π => (y (some (.inl π, a)) : Table X))
    fun π => (words_sector π a).le (y _).2
  obtain ⟨p₁, valid₁, total₁⟩ := T.opening.exists_total fun l => (y (some (.inr (.inl l), 0))).2
  obtain ⟨p₂, valid₂, total₂⟩ := T.norm.exists_total fun l => (y (some (.inr (.inr (.inl l)), 0))).2
  obtain ⟨p₃, valid₃, total₃⟩ := T.copy.exists_total fun l => (y (some (.inr (.inr (.inr (.inr l))), 0))).2
  let value : Cell V Cm Jx → Table X
    | none => z
    | some (.inl (u, a, j)) => t a (.inl u, j)
    | some (.inr (g, a, j)) => t a (.inr g, j)
  have value_mask (x a j) : value (some (mask x a j)) = t a (x, j) := by cases x <;> rfl
  -- These tables form the view.
  refine ⟨((fun l => y (some (.inr (.inr (.inr (.inl l))), 0)), p₃), fun κ => (value κ, p₁ κ), p₂),
    ⟨⟨fun l _ => (y (some (.inr (.inr (.inr (.inl l))), 0))).2, fun o _ i _ => valid₃ o i⟩,
      fun κ _ => ⟨?_, fun i _ => valid₁ κ i⟩, fun d _ i _ => valid₂ d i⟩, rfl, fun π a => ?_, ?_⟩
  · obtain _ | ⟨u, a, j⟩ | ⟨g, a, j⟩ := κ
    exacts [Bl_empty.ge trivial, mem a (.inl u, j), mem a (.inr g, j)]
  · rw [← sum a π, Finset.sum_filter, Fintype.sum_prod_type]
    simp only [factor, value_mask, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  · rintro (l | l | l | l)
    exacts [total₁ l, total₂ l, rfl, total₃ l]

/-- The map from a view, Y₀ and cofactors to the role sums and K_* is linear and onto. So on uniform arguments these are
independent and uniform. -/
private theorem law_output (b : F2) :
    (law fun p : T.views × T.U × ∀ l, T.Ξ l => output b p.2.1 (fun l => p.2.2 l) (p.1 : T.View)) =
      law fun q : (∀ o, T.words o) × Table X =>
        (q.1 none : Table X) + ∑ π, (q.1 (some (π, 0)) : Table X) * q.1 (some (π, 1)) + b • q.2 := by
  have onto := law_of_surjective (AddMonoidHom.mk' (fun p : T.views × T.U × ∀ l, T.Ξ l =>
      (fun o => (⟨_, word_mem p o⟩ : T.words o), ((p.1 : T.View).2.1 none).1))
    fun p q => Prod.ext (funext fun o => Subtype.ext (word_add p q o)) rfl) fun ⟨y, z⟩ => by
      obtain ⟨v, hv, last, planes, letters⟩ := exists_view z y
      refine ⟨(⟨v, hv⟩, y none, fun l => y (some (.inr l, 1))), Prod.ext (funext fun o => Subtype.ext ?_) last⟩
      obtain _ | ⟨π | l, a⟩ := o
      · rfl
      · exact planes π a
      · match a with
        | 0 => exact letters l
        | 1 => rfl
  rw [← law_comp onto]
  exact law_congr fun p => by simp [output, word, add_assoc]

/-- With the bit 0 and a uniform view, Ψ is distributed as the generator. -/
theorem law_output_zero :
    (law fun p : T.views × T.U × ∀ l, T.Ξ l => output 0 p.2.1 (fun l => p.2.2 l) (p.1 : T.View)) =
      law fun t : ∀ o, T.words o => (t none : Table X) + ∑ π, (t (some (π, 0)) : Table X) * t (some (π, 1)) := by
  simp only [law_output, zero_smul, add_zero]
  exact law_fst fun t : ∀ o, T.words o => (t none : Table X) + ∑ π, (t (some (π, 0)) : Table X) * t (some (π, 1))

/-- With the bit 1 and a uniform view, Ψ is uniform, because K_* is. -/
theorem law_output_one :
    (law fun p : T.views × T.U × ∀ l, T.Ξ l => output 1 p.2.1 (fun l => p.2.2 l) (p.1 : T.View)) =
      unif (Table X) := by
  refine (law_output 1).trans (law_prod_const fun _ => ?_)
  simp only [one_smul, law_add_left]

end Setting

end Quad

end Pke.IndependentFactors
