import FregeModP.SequentCalculus.Semantics
import FregeModP.UpperBounds.Game
/-!
# Wide formulas in the game of the Prover and the Liar

A wide ∨ or ∧ becomes a run of binary ones. The Prover can hold the Liar to the truth table of any wide formula in a
constant number of rounds. Binary search finds the argument that decides a gate, and shows that the order of the
arguments does not matter.
-/
namespace FregeModP.SequentCalculus
open ProofSystems WideFormula UpperBounds
open Game hiding depth
variable {p k d h : ℕ} {V ι : Type} {A : WideFormula p V} {l t : List (WideFormula p V)} {g g' : Gate p} {Φ : CNF V}

/-- The arguments of a MOD gate are reversed, because the MOD_p axioms add them at the other end. -/
def WideFormula.toFormula : WideFormula p V → Formula p V
  | var v => .var v
  | .not A => .not A.toFormula
  | gate .or l => (l.map toFormula).foldr .or (.const false)
  | gate .and l => (l.map toFormula).foldr .and (.const true)
  | gate (.mod r) l => .mod r (l.map toFormula).reverse

theorem size_toFormula (A : WideFormula p V) : A.toFormula.size < 2 * A.size := by
  induction A with
  | var | not => simp [toFormula, size, Formula.size] <;> omega
  | nil g => cases g <;> simp [toFormula, size, Formula.size]
  | cons g A l first rest =>
    specialize rest g
    cases g <;> simp [toFormula, size, Formula.size] at rest ⊢ <;> omega

theorem depth_toFormula (A : WideFormula p V) : A.toFormula.depth ≤ A.depth := by
  induction A with
  | var | not => simp [toFormula, depth, Formula.depth, *]
  | nil g => cases g <;> simp [toFormula, depth, Formula.depth]
  | cons g A l first rest =>
    specialize rest g
    cases g with simp only [toFormula, depth, List.map_cons, List.foldr_cons] at rest ⊢
    | or | and => cases l <;> grind [Formula.depth, Formula.isOr, Formula.isAnd]
    | mod r =>
      rw [Formula.depth_mod_le] at rest ⊢
      grind

/-- The formula has size at most `2 ^ k` and depth at most `d`. -/
def Small (k d : ℕ) (A : WideFormula p V) : Prop := A.size ≤ 2 ^ k ∧ A.depth ≤ d

namespace Small

theorem of_not (small : Small k d A.not) : Small k d A := by grind [Small, size, depth]

theorem of_mem (small : Small k d (gate g l)) (mem : A ∈ l) : Small k d A := by
  have := le_sum_map size mem
  have := (foldr_max_le (f := depth) (l := l)).1 le_rfl A mem
  grind [Small, size, depth]

theorem of_suffix (small : Small k d (gate g l)) (suffix : t <:+ l) : Small k d (gate g' t) := by
  obtain ⟨front, rfl⟩ := suffix
  simp only [Small, size, depth] at small ⊢
  induction front <;> grind

theorem of_sublist (small : Small k d (gate g l)) (fewer : t.Sublist l) : Small k d (gate g' t) := by
  obtain ⟨short, shallow⟩ := small
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by rw [depth] at shallow; omega⟩
  have := (fewer.map size).sum_le_sum fun _ _ => Nat.zero_le _
  rw [size] at short
  exact ⟨by rw [size]; omega, depth_gate_le.2 fun A hA => depth_gate_le.1 shallow A (fewer.subset hA)⟩

theorem length_le (small : Small k d (gate g l)) : l.length ≤ 2 ^ k := by
  have := List.length_le_sum_of_one_le (l.map size) (List.forall_mem_map.2 fun A _ => by grind [size_toFormula A])
  grind [Small, size]

theorem within (small : Small k d A) : Within True (k + 1) d A.toFormula :=
  ⟨by have := size_toFormula A; have := small.1; omega, (depth_toFormula A).trans small.2, .inl trivial⟩

end Small

/-- The game in which the Prover may ask about small formulas, and about the MOD_p axioms that they satisfy. -/
abbrev game (p : ℕ) (Φ : CNF V) (k d : ℕ) : Game p V := .against Φ True (k + 47) (d + 23)

theorem Small.allowed (small : Small k d A) : (game p Φ k d).Allows A.toFormula :=
  small.within.mono (σ' := k + 47) (d' := d + 23)

/-! ## Truth tables -/

theorem proves_mod_cons {r : ZMod p} (small : Small k d (gate (.mod r) (A :: l))) : (game p Φ k d).Proves 100 fun α =>
    α (gate (.mod r) (A :: l)).toFormula = (gate (.mod r) (A :: l)).expected fun B => α B.toFormula := by
  have whole := small.within
  have shorter (r) := (small.of_suffix (g' := .mod r) (List.suffix_cons ..)).within
  simp only [expected, toFormula, List.map_cons, List.reverse_cons] at whole shorter ⊢
  exact (proves_mod (G := game p Φ k d) whole shorter (small.of_mem (.head _)).within le_rfl le_rfl).mono

/-- The Liar's answers obey the truth tables. -/
theorem proves_expected (small : Small k d A) :
    (game p Φ k d).Proves 100 fun α => α A.toFormula = A.expected fun B => α B.toFormula := by
  have allowed := small.allowed (Φ := Φ)
  obtain _ | _ | ⟨_ | _ | r, _ | ⟨A, l⟩⟩ := A
  case gate.mod.cons => exact proves_mod_cons small
  all_goals simp only [expected, toFormula, List.map, List.foldr, List.reverse_nil] at allowed ⊢
  case var => exact .obvious fun _ => trivial
  case not => exact (proves_not allowed).mono
  case gate.or.nil | gate.and.nil => exact (proves_const _).mono
  case gate.or.cons => exact (proves_or allowed).mono
  case gate.and.cons => exact (proves_and allowed).mono
  case gate.mod.nil =>
    obtain rfl | ne := eq_or_ne r 0
    · exact (proves_given allowed (.inr .zero)).imp (by simp)
    · have negation : (game p Φ k d).Allows (.not (.mod r [])) := by
        simpa [toFormula] using small.within.not.mono (σ' := k + 47) (d' := d + 23)
      exact ((proves_given negation (.inr (.nonzero r ne))).and (proves_not negation)).imp (by grind)

/-! ## Wide gates -/

/-- One argument with the value `b` gives that value to the gate. -/
inductive Decides : Bool → Gate p → Prop
  | or : Decides true .or
  | and : Decides false .and

variable {b : Bool} {P : Answers p V → Prop}

theorem Decides.proves_cons (decides : Decides b g) (small : Small k d (gate g (A :: l))) :
    (game p Φ k d).Proves 100 fun α =>
      α (gate g (A :: l)).toFormula = b ↔ α A.toFormula = b ∨ α (gate g l).toFormula = b := by
  cases decides <;> exact (proves_expected small).imp (by grind [expected])

/-- If the Liar gives the deciding value to an argument, the gate has to get it too. -/
theorem Decides.introduce (decides : Decides b g) (small : Small k d (gate g l)) (mem : A ∈ l) :
    (game p Φ k d).Proves (k + 100) fun α => α A.toFormula = b → α (gate g l).toFormula = b := by
  have search := Proves.list_induction (G := game p Φ k d) (h := 100) (H := fun α => α A.toFormula = b)
    (fun t α => A ∈ t → α (gate g t).toFormula = b) small.length_le
    (fun t ht => (Determined.answer (small.of_suffix ht).allowed).map (A ∈ t → · = b))
    fun B t ht => (decides.proves_cons (small.of_suffix ht)).imp (by grind)
  exact search.imp (by grind)

/-- If the Liar gives the deciding value to a gate, the Prover finds an argument `f i` that has this value, while the
gate on the arguments after it does not. -/
theorem Decides.search {l : List ι} {f : ι → WideFormula p V} (decides : Decides b g)
    (small : Small k d (gate g (l.map f)))
    (each : ∀ i t, i :: t <:+ l → (game p Φ k d).Proves h fun α =>
      α (gate g (t.map f)).toFormula ≠ b → α (f i).toFormula = b → P α) :
    (game p Φ k d).Proves (h + k + 200) fun α => α (gate g (l.map f)).toFormula = b → P α := by
  have search := Proves.list_induction (G := game p Φ k d) (h := h + 100) (k := k) (l := l) (H := fun α => ¬P α)
    (fun t α => α (gate g (t.map f)).toFormula ≠ b) (by simpa using small.length_le)
    (fun t ht => (Determined.answer (small.of_suffix (ht.map f)).allowed).map (· ≠ b))
    fun i t ht => ((each i t ht).and (decides.proves_cons (A := f i) (small.of_suffix (ht.map f)))).imp (by grind)
  have empty := proves_expected (Φ := Φ) (small.of_suffix (g' := g) List.nil_suffix)
  cases decides <;> exact (search.and empty).imp (by grind [expected])

/-- In particular the Prover finds some argument that has the value. -/
theorem Decides.eliminate (decides : Decides b g) (small : Small k d (gate g l))
    (each : ∀ A ∈ l, Small k d A → (game p Φ k d).Proves h fun α => α A.toFormula = b → P α) :
    (game p Φ k d).Proves (h + k + 200) fun α => α (gate g l).toFormula = b → P α := by
  rw [← l.map_id]
  refine decides.search (by rwa [l.map_id]) fun A t ht => ?_
  have mem : A ∈ l := ht.subset (.head _)
  exact (each A mem (small.of_mem mem)).imp fun _ hP _ => hP

/-! ## The order of the arguments -/

/-- Gates of one kind, one for each residue. The values of all of them on `A :: l` follow from the value of `A` and
their values on `l`, and two such steps commute. -/
structure Family (p : ℕ) (V : Type) where
  member : ZMod p → Gate p
  next : Bool → (ZMod p → Bool) → ZMod p → Bool
  comm (a b v) : next a (next b v) = next b (next a v)
  expected_cons (α : WideFormula p V → Bool) (r A l) :
    (gate (member r) (A :: l)).expected α = next (α A) (fun r => α (gate (member r) l)) r

theorem exists_family (g : Gate p) : ∃ (κ : Family p V) (r : ZMod p), κ.member r = g := by
  obtain _ | _ | r := g
  · exact ⟨⟨fun _ => .or, fun b v r => b || v r, fun a b v => funext (by grind), fun _ _ _ _ => rfl⟩, 0, rfl⟩
  · exact ⟨⟨fun _ => .and, fun b v r => b && v r, fun a b v => funext (by grind), fun _ _ _ _ => rfl⟩, 0, rfl⟩
  · exact ⟨⟨.mod, fun b v r => if b then v (r - 1) else v r, fun a b v => by cases a <;> cases b <;> rfl,
      fun _ _ _ _ => rfl⟩, r, rfl⟩

/-- A reordering of `l'` is built up along the suffixes of `l'`, by one insertion at a time. -/
private theorem exists_insertions {l l' : List ι} (perm : l.Perm l') :
    ∃ f : ℕ → List ι, f 0 = [] ∧ f l'.length = l ∧ (∀ i, (f i).Sublist l) ∧
      ∀ a t, a :: t <:+ l' → ∃ l₁ l₂, f (t.length + 1) = l₁ ++ a :: l₂ ∧ f t.length = l₁ ++ l₂ := by
  induction l' generalizing l with
  | nil => exact ⟨fun _ => [], rfl, perm.eq_nil.symm, by simp, by simp⟩
  | cons b l' ih =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (perm.symm.subset (.head _))
    obtain ⟨f, zero, last, sub, step⟩ := ih (List.perm_middle.symm.trans perm).cons_inv
    refine ⟨fun i => if i = l'.length + 1 then l₁ ++ b :: l₂ else f i, by simpa using zero, by simp, fun i => ?_,
      fun a t suffix => ?_⟩
    · dsimp only
      split
      exacts [.refl _, (sub i).trans (by simp)]
    · rcases List.suffix_cons_iff.1 suffix with same | suffix
      · obtain ⟨rfl, rfl⟩ := List.cons.inj same
        exact ⟨l₁, l₂, by simp, by simpa using last⟩
      · have := suffix.length_le
        rw [List.length_cons] at this
        simpa only [ite_eq_right (show t.length + 1 ≠ l'.length + 1 by omega),
          ite_eq_right (show t.length ≠ l'.length + 1 by omega)] using step a t suffix

namespace Family
variable (κ : Family p V) [NeZero p]

/-- The Liar's answers about the gates of the family on the arguments `l`. -/
def view (α : Answers p V) (l : List (WideFormula p V)) (r : ZMod p) : Bool := α (gate (κ.member r) l).toFormula

theorem determined_view (small : Small k d (gate g l)) : Determined (game p Φ k d).Allows p (κ.view · l) := by
  have := Determined.answers fun r => (small.of_suffix (g' := κ.member r) List.suffix_rfl).allowed (Φ := Φ)
  rwa [ZMod.card] at this

theorem proves_cons (small : Small k d (gate g (A :: l))) :
    (game p Φ k d).Proves (p * 100) fun α => κ.view α (A :: l) = κ.next (α A.toFormula) (κ.view α l) :=
  (Proves.all fun r => proves_expected (small.of_suffix (g' := κ.member r) List.suffix_rfl)).imp
    (fun α each => funext fun r => (each r).trans (κ.expected_cons ..)) (by rw [ZMod.card])

/-- An argument in the middle counts like the first. -/
theorem proves_middle {l₁ l₂ : List (WideFormula p V)} (small : Small k d (gate g (l₁ ++ A :: l₂))) :
    (game p Φ k d).Proves (p * 500 + 4 * (k * p)) fun α =>
      κ.view α (l₁ ++ A :: l₂) = κ.next (α A.toFormula) (κ.view α (l₁ ++ l₂)) := by
  have longer {t} (ht : t <:+ l₁) : Small k d (gate g (t ++ A :: l₂)) :=
    small.of_sublist (ht.sublist.append (.refl _))
  have shorter {t} (ht : t <:+ l₁) : Small k d (gate g (t ++ l₂)) :=
    small.of_sublist (ht.sublist.append (List.sublist_cons_self ..))
  have search (a : Bool) := Proves.list_induction (G := game p Φ k d) (h := p * 100 + p * 100) (H := fun _ => True)
    (k := k) (l := l₁) (fun t α => κ.view α (t ++ A :: l₂) = κ.next a (κ.view α (t ++ l₂)))
    (small.of_sublist (g' := g) (List.sublist_append_left ..)).length_le
    (fun t ht => (κ.determined_view (longer ht)).map₂ (κ.determined_view (shorter ht)) (· = κ.next a ·))
    fun B t ht => ((κ.proves_cons (longer ht)).and (κ.proves_cons (shorter ht))).imp fun α both _ ih => by
      simp only [List.append_eq, List.cons_append] at both ⊢
      rw [both.1, both.2, ih, κ.comm]
  exact ((κ.proves_cons (longer List.nil_suffix)).and (Proves.all search)).imp
    (fun α both => both.2 _ trivial both.1) (by rw [Fintype.card_bool]; linarith)

end Family

/-- **The Liar has to give a gate the same value in any order of its arguments.** -/
theorem proves_perm [NeZero p] {l' : List (WideFormula p V)} (perm : l.Perm l') (small : Small k d (gate g l))
    (small' : Small k d (gate g l')) :
    (game p Φ k d).Proves (600 * p * (k + 1)) fun α => α (gate g l).toFormula = α (gate g l').toFormula := by
  obtain ⟨κ, r, rfl⟩ := exists_family (V := V) g
  obtain ⟨f, zero, last, sub, step⟩ := exists_insertions perm
  have search := Proves.list_induction (G := game p Φ k d) (h := p * 100 + (p * 500 + 4 * (k * p)))
    (H := fun _ => True) (fun t α => κ.view α t = κ.view α (f t.length)) small'.length_le
    (fun t ht => (κ.determined_view (small'.of_suffix (g' := .or) ht)).map₂
      (κ.determined_view (small.of_sublist (g' := .or) (sub _))) (· = ·))
    fun A t ht => by
      obtain ⟨l₁, l₂, after, before⟩ := step A t ht
      refine ((κ.proves_cons (small'.of_suffix (g' := .or) ht)).and
        (κ.proves_middle (small.of_sublist (g' := .or) (after ▸ sub _)))).imp fun α both _ ih => ?_
      rw [List.length_cons, after, both.1, both.2, ih, before]
  refine search.imp (fun α same => ?_) (by linarith [Nat.zero_le (k * p)])
  exact (congrFun (last ▸ same trivial (by rw [List.length_nil, zero])) r).symm

end FregeModP.SequentCalculus
