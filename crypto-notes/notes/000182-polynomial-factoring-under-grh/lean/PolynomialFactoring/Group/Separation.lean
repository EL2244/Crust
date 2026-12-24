import PolynomialFactoring.Group.GenericProduct

/-!
# Making the product separated (Lemma 12.6)

Identify two objects if they are interdefinable values of one product. Associativity, used twice, shows that this is
compatible with all other products.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

namespace GenericProduct

variable {Ω S : Type} [Fintype Ω] [Coding Ω S] {M : Coloring Ω} (P : M.GenericProduct S) {s s' t v : S}

/-- Interdefinable values of one product. -/
def Twins (s s' : S) : Prop := (M.Determines s s' ∧ M.Determines s' s) ∧ ∃ p : S × S, P.Mul p.1 p.2 s ∧ P.Mul p.1 p.2 s'

variable {P}

theorem Twins.symm : P.Twins s s' → P.Twins s' s := fun ⟨det, p, h⟩ => ⟨det.symm, p, h.symm⟩

variable [M.Short 900 S]

theorem Twins.inv : P.Twins s s' → P.Twins (P.inv s) (P.inv s') := fun ⟨det, p, h, h'⟩ =>
  ⟨⟨by determined [P.inv_determines s], by determined [P.inv_determines s']⟩,
    (P.inv p.2, P.inv p.1), P.flip h, P.flip h'⟩

/-- Twin factors have twin products. -/
theorem Twins.mul (twins : P.Twins s s') (h : P.Mul s t v) : ∃ v', P.Twins v v' ∧ P.Mul s' t v' := by
  -- Write `s` and `s'` as values of a product `a * b` that is independent from `t`.
  obtain ⟨det, p, both⟩ := twins
  obtain ⟨⟨a, b⟩, ⟨hs, hs'⟩, generic⟩ :=
    M.exists_generic_with (fun p : S × S => P.Mul p.1 p.2 s ∧ P.Mul p.1 p.2 s') s t p both
  have line := (P.collinear h).facts
  have free : 3 ≤ M.rank (a, b, t) := by ranks [(P.collinear both.1).facts, (P.collinear hs).det]
  clear generic
  -- Then `v` and a value `v'` of `s' * t` are both values of `a * r`, for a value `r` of `b * t`.
  obtain ⟨r, hr, hv⟩ := P.assoc_right hs h free
  obtain ⟨v', h', hv'⟩ := P.assoc hs' hr free
  -- Both lie on the distinct lines `st` and `ar`.
  have one : M.rank (v, v') ≤ 1 := by
    ranks [(P.collinear hs).det, (P.collinear hr).det, (P.collinear h').det, (P.collinear hv).det,
      (P.collinear hv').facts]
  exact ⟨v', ⟨⟨by ranks only [one, P.rank_eq v], by ranks only [one, P.rank_eq v']⟩, (a, r), hv, hv'⟩, h'⟩

/-! ## Chains of twins -/

variable (P) in
/-- Joined by a chain of twins. -/
def Akin : S → S → Prop := Relation.ReflTransGen P.Twins

theorem Akin.determines (akin : P.Akin s s') : M.Determines s s' := by
  induction akin with
  | refl => exact .refl M s
  | tail _ twins ih => exact ih.trans twins.1.1

theorem Akin.inv (akin : P.Akin s s') : P.Akin (P.inv s) (P.inv s') :=
  Relation.ReflTransGen.lift P.inv (fun _ _ => Twins.inv) _ _ akin

theorem Akin.mul_right (akin : P.Akin s s') (h : P.Mul s t v) : ∃ v', P.Akin v v' ∧ P.Mul s' t v' := by
  induction akin with
  | refl => exact ⟨v, .refl, h⟩
  | tail _ twins ih =>
    obtain ⟨v₁, chain, h₁⟩ := ih
    obtain ⟨v₂, step, h₂⟩ := twins.mul h₁
    exact ⟨v₂, chain.tail step, h₂⟩

/-- Being akin is a congruence. The second factor is changed by inverting the product. -/
theorem Akin.mul {t' : S} (hs : P.Akin s s') (ht : P.Akin t t') (h : P.Mul s t v) :
    ∃ v', P.Akin v v' ∧ P.Mul s' t' v' := by
  obtain ⟨v₁, first, h₁⟩ := hs.mul_right h
  obtain ⟨v₂, second, h₂⟩ := ht.inv.mul_right (P.flip h₁)
  have second : P.Akin v₁ (P.inv v₂) := by simpa only [P.inv_inv] using second.inv
  exact ⟨P.inv v₂, first.trans second, by simpa only [P.inv_inv] using P.flip h₂⟩

/-! ## The quotient -/

variable (P)

/-- The three rules pass to the quotient by a congruence whose blocks determine their members. -/
theorem exists_quotient {Q : Type} [Coding Ω Q] [M.Short 900 Q] {π : S → Q} (onto : π.Surjective)
    (map : M.InvariantMap () π) (member : ∀ s, M.Determines (π s) s)
    (inv_congr : ∀ {s s'}, π s = π s' → π (P.inv s) = π (P.inv s'))
    (mul_congr : ∀ {s s' t t' u}, π s = π s' → π t = π t' → P.Mul s t u → ∃ u', π u = π u' ∧ P.Mul s' t' u') :
    ∃ P' : M.GenericProduct Q, ∀ {s t U}, P'.Mul (π s) (π t) U → ∃ u, U = π u ∧ P.Mul s t u := by
  obtain ⟨inv, inv_block⟩ : ∃ inv : Q → Q, ∀ s, inv (π s) = π (P.inv s) :=
    ⟨fun U => π (P.inv (onto U).choose), fun s => inv_congr (onto (π s)).choose_spec⟩
  let Mul (A B U : Q) := ∃ s t u, P.Mul s t u ∧ π s = A ∧ π t = B ∧ π u = U
  have down {s t u : S} (h : P.Mul s t u) : Mul (π s) (π t) (π u) := ⟨s, t, u, h, rfl, rfl, rfl⟩
  -- A product of blocks can be computed from any members.
  have lift {s t : S} {U : Q} : Mul (π s) (π t) U → ∃ u, U = π u ∧ P.Mul s t u :=
    fun ⟨_, _, _, h, es, et, eu⟩ => eu ▸ mul_congr es et h
  refine ⟨{
    Mul, inv
    invariant_mul := by simp only [Mul]; invariant
    invariantMap_inv := map.descend onto (by simp only [inv_block]; invariant)
    nonempty := P.nonempty.map π
    rank_eq := onto.forall.2 fun s => by ranks [member s, P.rank_eq s]
    inv_inv := onto.forall.2 fun s => by rw [inv_block, inv_block, P.inv_inv]
    exists_mul := onto.forall.2 fun s => onto.forall.2 fun t free =>
      let ⟨u, h⟩ := P.exists_mul s t (by ranks)
      ⟨_, down h⟩
    collinear := ?collinear, left := ?left, right := ?right, assoc := ?assoc }, lift⟩
  case collinear =>
    rintro _ _ _ ⟨s, t, u, h, rfl, rfl, rfl⟩
    obtain ⟨⟨_, _⟩, _, _, _⟩ := P.collinear h, member s, member t, member u
    exact ⟨by ranks, by determined, by determined, by determined⟩
  case left =>
    rintro _ _ _ ⟨s, t, u, h, rfl, rfl, rfl⟩
    exact inv_block s ▸ down (P.left h)
  case right =>
    rintro _ _ _ ⟨s, t, u, h, rfl, rfl, rfl⟩
    exact inv_block t ▸ down (P.right h)
  case assoc =>
    rintro _ _ C _ BC ⟨a, b, ab, first, rfl, rfl, rfl⟩ blocks free
    obtain ⟨c, rfl⟩ := onto C
    obtain ⟨bc, rfl, second⟩ := lift blocks
    obtain ⟨v, third, fourth⟩ := P.assoc first second (by ranks)
    exact ⟨π v, down third, down fourth⟩

include P in
/-- **Lemma 12.6.** Identifying the objects that are akin makes the product separated. -/
theorem exists_separated :
    ∃ (Q : Type) (_ : Coding Ω Q) (_ : M.Short 900 Q) (P' : M.GenericProduct Q), P'.Separated := by
  obtain ⟨Q, coding, short, π, onto, map, (akin : ∀ {s s'}, π s = π s' ↔ P.Akin s s')⟩ :=
    M.exists_components 900 P.Twins Twins.symm (by unfold Twins; invariant)
  -- A block determines each of its members, because no two of them have one type.
  have member (s : S) : M.Determines (π s) s := ⟨fun s' same => by
    have block : M.Invariant (π s) fun x => π s = π x := by invariant
    exact same.eq_of_determines (by determined [(akin.1 ((block same).mp rfl)).determines])⟩
  obtain ⟨P', lift⟩ := P.exists_quotient onto map member (fun e => akin.2 (akin.1 e).inv)
    fun es et h => by simpa only [akin] using (akin.1 es).mul (akin.1 et) h
  refine ⟨Q, coding, short, P', fun A B U U' product product' det => ?_⟩
  -- Interdefinable values of a product of blocks have members that are twins.
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := onto A, onto B
  obtain ⟨⟨u, rfl, h⟩, u', rfl, h'⟩ := lift product, lift product'
  have forward : M.Determines u u' := by determined [member u']
  exact akin.2 (.single ⟨⟨forward, by ranks [P.rank_eq u, P.rank_eq u']⟩, (s, t), h, h'⟩)

end GenericProduct

end PolynomialFactoring.Coloring
