import Mathlib

/-!
# Grushko's theorem

If `n` elements generate the free product `A ∗ B`, then `A` and `B` together need at most `n` generators.

The proof is Stallings's folding argument, told in terms of equations. Spelling out the generators gives a system of
equations `a x = y` and `b x = y`, whose unknowns are points of a set on which `A` and `B` act. The system is *rigid*:
in every solution, all unknowns are the same fixed point. Then the equations of one factor alone already force two
unknowns to be equal, and we can get rid of one unknown and one equation. When a single unknown is left, the
coefficients generate the two factors.
-/
namespace FourSphere

open Monoid Monoid.Coprod Function Equiv

namespace Grushko

variable {A B Ω : Type} [Group A] [Group B]

/-- The triple `(a, x, y)` stands for the equation `a x = y` between the unknowns `x` and `y`. -/
abbrev System (A : Type) : Type := List (A × ℕ × ℕ)

/-- The values `f` solve the system, for the action `ρ`. -/
def Solves (ρ : A →* Perm Ω) (f : ℕ → Ω) (E : System A) : Prop := ∀ e ∈ E, ρ e.1 (f e.2.1) = f e.2.2

/-- The unknowns `p` and `q` are equal in every solution. -/
def Forces (E : System A) (p q : ℕ) : Prop := ∀ (Ω : Type) (ρ : A →* Perm Ω) f, Solves ρ f E → f p = f q

/-- In every common solution of the two systems, the unknowns in `V` are one point, which both groups fix. -/
def Rigid (V : Finset ℕ) (E : System A) (F : System B) : Prop :=
  ∀ (Ω : Type) (ρ : A →* Perm Ω) (τ : B →* Perm Ω) f, Solves ρ f E → Solves τ f F →
    ∃ ω, (∀ x ∈ V, f x = ω) ∧ (∀ a, ρ a ω = ω) ∧ ∀ b, τ b ω = ω

variable {V : Finset ℕ} {E : System A} {F : System B} {p q : ℕ}

theorem Rigid.symm (h : Rigid V E F) : Rigid V F E := fun Ω τ ρ f hF hE =>
  (h Ω ρ τ f hE hF).imp fun _ h => ⟨h.1, h.2.symm⟩

/-- If a system forces `p = q`, then that equality can replace one of its equations. -/
theorem Forces.exchange (forces : Forces E p q) (ne : p ≠ q) : ∃ E' : System A, E'.length + 1 = E.length ∧
    ∀ (Ω : Type) (ρ : A →* Perm Ω) f, Solves ρ f E' → f p = f q → Solves ρ f E := by
  classical
  -- Some equation expresses `p` by another unknown `r`.
  obtain ⟨e, mem, a, r, hr, form⟩ : ∃ e ∈ E, ∃ a r, r ≠ p ∧ (e = (a, r, p) ∨ e = (a⁻¹, p, r)) := by
    by_contra no
    refine ne (Eq.symm ((forces Prop 1 (· = p) fun ⟨a, x, y⟩ mem => propext ⟨?_, ?_⟩).mp rfl))
    · exact fun (h : x = p) => by_contra fun h' => no ⟨_, mem, a⁻¹, y, h', by simp [h]⟩
    · exact fun (h : y = p) => by_contra fun h' => no ⟨_, mem, a, x, h', by simp [h]⟩
  -- Substitute `a r` for `p` in the other equations.
  let c (x : ℕ) : A := if x = p then a else 1
  let s (x : ℕ) : ℕ := if x = p then r else x
  refine ⟨(E.erase e).map fun e => ((c e.2.2)⁻¹ * (e.1 * c e.2.1), s e.2.1, s e.2.2), ?_, fun Ω ρ f solves eq => ?_⟩
  · have := List.length_pos_of_mem mem
    rw [List.length_map, List.length_erase_of_mem mem]
    omega
  have solves' : Solves ρ (fun x => ρ (c x) (f (s x))) E := fun e' mem' => by
    obtain rfl | other := eq_or_ne e' e
    · obtain rfl | rfl := form <;> simp [c, s, hr]
    · have := solves _ (List.mem_map_of_mem ((List.mem_erase_of_ne other).2 mem'))
      simpa only [map_mul, map_inv, Perm.mul_apply, Perm.inv_eq_iff_eq] using this
  have : ρ a (f r) = f q := by simpa [c, s, ne.symm] using forces Ω ρ _ solves'
  rwa [show (fun x => ρ (c x) (f (s x))) = f from funext fun x => by by_cases h : x = p <;> simp [c, s, *]] at solves'

/-- **A fold** removes one unknown and one equation. -/
theorem Rigid.fold (h : Rigid V E F) (forces : Forces E p q) (ne : p ≠ q) :
    ∃ (E' : System A) (F' : System B), E'.length + 1 = E.length ∧ F'.length = F.length ∧ Rigid (V.erase p) E' F' := by
  obtain ⟨E', length, implies⟩ := forces.exchange ne
  let s (x : ℕ) : ℕ := if x = p then q else x
  refine ⟨E'.map fun e => (e.1, s e.2.1, s e.2.2), F.map fun e => (e.1, s e.2.1, s e.2.2), by simpa, by simp,
    fun Ω ρ τ f hE hF => ?_⟩
  obtain ⟨ω, all, fixed⟩ := h Ω ρ τ (f ∘ s)
    (implies Ω ρ _ (fun _ mem => hE _ (List.mem_map_of_mem mem)) (by simp [s]))
    fun _ mem => hF _ (List.mem_map_of_mem mem)
  exact ⟨ω, fun x hx => by simpa [s, (Finset.mem_erase.1 hx).1] using all x (Finset.mem_erase.1 hx).2, fixed⟩

/-- A system that forces no equality has a solution in which all unknowns differ. -/
theorem exists_injective_solution (free : ∀ p q, Forces E p q → p = q) :
    ∃ (Ω : Type) (ρ : A →* Perm Ω) (f : ℕ → Ω), Solves ρ f E ∧ Injective f := by
  have (i : {i : ℕ × ℕ // i.1 ≠ i.2}) :
      ∃ (Ω : Type) (ρ : A →* Perm Ω) (f : ℕ → Ω), Solves ρ f E ∧ f i.1.1 ≠ f i.1.2 := by
    simpa [Forces] using mt (free _ _) i.2
  choose Ω ρ f solves ne using this
  exact ⟨∀ i, Ω i, .mk' (fun a => piCongrRight fun i => ρ i a) fun _ _ => by ext; simp, fun x i => f i x,
    fun e mem => funext fun i => solves i e mem, fun p q e => by_contra fun h => ne ⟨(p, q), h⟩ (congrFun e _)⟩

/-- Two such solutions, one for each factor, can be glued along the unknowns. -/
theorem Rigid.eq_of_no_fold (h : Rigid V E F) (freeE : ∀ p q, Forces E p q → p = q)
    (freeF : ∀ p q, Forces F p q → p = q) (hp : p ∈ V) (hq : q ∈ V) : p = q := by
  classical
  obtain ⟨X, ρ, f, hE, hf⟩ := exists_injective_solution freeE
  obtain ⟨Y, τ, g, hF, hg⟩ := exists_injective_solution freeF
  obtain ⟨t, ht⟩ : ∃ t : Perm (X ⊕ Y), ∀ x, t (.inl (f x)) = .inr (g x) := by
    let t : X ⊕ Y → X ⊕ Y := Sum.elim (extend f (.inr ∘ g) .inl) (extend g (.inl ∘ f) .inr)
    have : ∀ z, t (t z) = z := by
      rintro (z | z)
      · obtain ⟨x, rfl⟩ | no := em (∃ x, f x = z)
        exacts [by simp [t, hf.extend_apply, hg.extend_apply], by simp [t, extend_apply' _ _ _ no]]
      · obtain ⟨x, rfl⟩ | no := em (∃ x, g x = z)
        exacts [by simp [t, hf.extend_apply, hg.extend_apply], by simp [t, extend_apply' _ _ _ no]]
    exact ⟨⟨t, t, this, this⟩, fun x => hf.extend_apply ..⟩
  let ρ' : A →* Perm (X ⊕ Y) := (Perm.sumCongrHom X Y).comp (ρ.prod 1)
  let τ' : B →* Perm (X ⊕ Y) := (Perm.sumCongrHom X Y).comp (.prod 1 τ)
  obtain ⟨ω, all, -⟩ := h _ ρ' ((MulAut.conj t).symm.toMonoidHom.comp τ') (fun x => .inl (f x))
    (fun e mem => congrArg Sum.inl (hE e mem)) fun e mem => by
      show t⁻¹ (τ' e.1 (t _)) = _
      rw [Perm.inv_eq_iff_eq, ht, ht]
      exact congrArg Sum.inr (hF e mem)
  exact hf (Sum.inl_injective ((all p hp).trans (all q hq).symm))

/-- The coefficients of a rigid system generate the group. -/
theorem Rigid.rank_le [Group.FG A] (h : Rigid V E F) (hp : p ∈ V) : Group.rank A ≤ E.length := by
  classical
  let H := Subgroup.closure ((E.map Prod.fst).toFinset : Set A)
  have fixes (a : A) : a • ((1 : A) : A ⧸ H) = (1 : A) ↔ a ∈ H := SetLike.ext_iff.1 (MulAction.stabilizer_quotient H) a
  obtain ⟨_, all, fixed, -⟩ := h (A ⧸ H) (MulAction.toPermHom _ _) 1 (fun _ => (1 : A))
    (fun e mem => (fixes _).2 (Subgroup.subset_closure (List.mem_toFinset.2 (List.mem_map_of_mem mem)))) fun _ _ => rfl
  obtain rfl := all p hp
  exact (Group.rank_le ((Subgroup.eq_top_iff' H).2 fun a => (fixes a).1 (fixed a))).trans
    ((List.toFinset_card_le _).trans_eq (List.length_map _))

/-- Folding until one unknown is left. -/
theorem Rigid.rank_add_rank_le [Group.FG A] [Group.FG B] (n : ℕ) (h : Rigid V E F) (card : n < V.card) :
    Group.rank A + Group.rank B + n ≤ E.length + F.length := by
  induction n generalizing V E F with
  | zero =>
    obtain ⟨p, hp⟩ := Finset.card_pos.1 card
    exact (Nat.add_le_add (h.rank_le hp) (h.symm.rank_le hp) :)
  | succ n ih =>
    obtain ⟨p, E', F', length, h'⟩ : ∃ (p : ℕ) (E' : System A) (F' : System B),
        E'.length + F'.length + 1 = E.length + F.length ∧ Rigid (V.erase p) E' F' := by
      by_contra no
      obtain ⟨x, hx, y, hy, ne⟩ := Finset.one_lt_card.1 (show 1 < V.card by omega)
      refine ne (h.eq_of_no_fold (fun p q forces => by_contra fun ne => ?_)
        (fun p q forces => by_contra fun ne => ?_) hx hy)
      · obtain ⟨E', F', _, _, h'⟩ := h.fold forces ne
        exact no ⟨p, E', F', by omega, h'⟩
      · obtain ⟨F', E', _, _, h'⟩ := h.symm.fold forces ne
        exact no ⟨p, E', F', by omega, h'.symm⟩
    have := ih h' (by have := V.pred_card_le_card_erase (a := p); omega)
    omega

/-- Spelling out `g` takes one new unknown and one equation for each syllable. The new unknowns have the numbers from
`k` on, and lie in the orbit of `x`. The last of them is `g x`. -/
theorem exists_spelling (g : A ∗ B) (x k : ℕ) : ∃ (E : System A) (F : System B) (y : ℕ),
    ∀ (Ω : Type) (ρ : A →* Perm Ω) (τ : B →* Perm Ω) f, Solves ρ f E → Solves τ f F → Coprod.lift ρ τ g (f x) = f y ∧
      ∀ z, k ≤ z → z < k + E.length + F.length → ∃ g, Coprod.lift ρ τ g (f x) = f z := by
  induction g using Coprod.induction_on' with
  | one => exact ⟨[], [], x, fun _ _ _ _ _ _ => ⟨by simp, by grind⟩⟩
  | inl_mul a g ih =>
    obtain ⟨E, F, y, ih⟩ := ih
    refine ⟨(a, y, k + E.length + F.length) :: E, F, k + E.length + F.length, fun Ω ρ τ f hE hF => ?_⟩
    obtain ⟨step, hE⟩ := List.forall_mem_cons.1 hE
    obtain ⟨eq, orbit⟩ := ih Ω ρ τ f hE hF
    have : Coprod.lift ρ τ (inl a * g) (f x) = f (k + E.length + F.length) := by simpa [eq] using step
    exact ⟨this, by grind⟩
  | inr_mul b g ih =>
    obtain ⟨E, F, y, ih⟩ := ih
    refine ⟨E, (b, y, k + E.length + F.length) :: F, k + E.length + F.length, fun Ω ρ τ f hE hF => ?_⟩
    obtain ⟨step, hF⟩ := List.forall_mem_cons.1 hF
    obtain ⟨eq, orbit⟩ := ih Ω ρ τ f hE hF
    have : Coprod.lift ρ τ (inr b * g) (f x) = f (k + E.length + F.length) := by simpa [eq] using step
    exact ⟨this, by grind⟩

/-- The system that says that each element of a list fixes the unknown 0. -/
theorem exists_rose (l : List (A ∗ B)) : ∃ (E : System A) (F : System B) (k : ℕ), E.length + F.length = k + l.length ∧
    ∀ (Ω : Type) (ρ : A →* Perm Ω) (τ : B →* Perm Ω) f, Solves ρ f E → Solves τ f F →
      (∀ g ∈ l, Coprod.lift ρ τ g (f 0) = f 0) ∧ ∀ z ≤ k, ∃ g, Coprod.lift ρ τ g (f 0) = f z := by
  induction l with
  | nil => exact ⟨[], [], 0, rfl, fun _ _ _ _ _ _ => ⟨by simp, fun z h => ⟨1, by simp [Nat.le_zero.1 h]⟩⟩⟩
  | cons g l ih =>
    obtain ⟨E, F, k, length, ih⟩ := ih
    obtain ⟨E', F', y, spells⟩ := exists_spelling g 0 (k + 1)
    refine ⟨(1, y, 0) :: (E ++ E'), F ++ F', k + E'.length + F'.length, by grind, fun Ω ρ τ f hE hF => ?_⟩
    simp only [Solves, List.forall_mem_cons, List.forall_mem_append] at hE hF
    obtain ⟨fixed, orbit⟩ := ih Ω ρ τ f hE.2.1 hF.1
    obtain ⟨eq, orbit'⟩ := spells Ω ρ τ f hE.2.2 hF.2
    exact ⟨List.forall_mem_cons.2 ⟨by simpa [eq] using hE.1, fixed⟩,
      fun z hz => if h : z ≤ k then orbit z h else orbit' z (by omega) (by omega)⟩

end Grushko

open Grushko in
/-- **Grushko's theorem.** -/
theorem rank_add_rank_le_rank_coprod (A B : Type) [Group A] [Group B] [Group.FG A] [Group.FG B] [Group.FG (A ∗ B)] :
    Group.rank A + Group.rank B ≤ Group.rank (A ∗ B) := by
  obtain ⟨S, card, top⟩ := Group.rank_spec (A ∗ B)
  obtain ⟨E, F, k, length, rose⟩ := exists_rose S.toList
  have rigid : Rigid (Finset.range (k + 1)) E F := fun Ω ρ τ f hE hF => by
    obtain ⟨fixed, orbit⟩ := rose Ω ρ τ f hE hF
    have all (g) : Coprod.lift ρ τ g (f 0) = f 0 :=
      (Subgroup.closure_le ((MulAction.stabilizer (Perm Ω) (f 0)).comap (Coprod.lift ρ τ))).2
        (fun g hg => fixed g (Finset.mem_toList.2 hg)) (top.ge trivial)
    refine ⟨f 0, fun x hx => ?_, fun a => all (inl a), fun b => all (inr b)⟩
    obtain ⟨g, eq⟩ := orbit x (Finset.mem_range_succ_iff.1 hx)
    rw [← eq, all]
  have := rigid.rank_add_rank_le k (by simp)
  rw [Finset.length_toList] at length
  omega

/-- A free product with a nontrivial group needs more generators, so it changes a finitely generated group. -/
theorem isEmpty_coprod_mulEquiv (A H : Type) [Group A] [Group H] [Group.FG A] [Nontrivial H] : IsEmpty (A ∗ H ≃* A) := by
  refine ⟨fun e => ?_⟩
  have : Group.FG (A ∗ H) := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have : Group.FG H := Group.fg_of_surjective (Coprod.snd_surjective (M := A))
  have := (rank_add_rank_le_rank_coprod A H).trans_eq (Group.rank_congr e)
  have := Group.rank_pos H
  omega

end FourSphere
