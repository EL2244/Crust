import PolynomialFactoring.Rank.Coloring

/-!
# Sorts and types (Definition 10.3)

A *sort* is a finite type whose elements, the *objects*, are coded by tuples of points, in such a way that coding the
same object is an invariant relation. Points, tuples and pairs of objects are objects.

The paper asks that all sorts have bounded length. Here `M.Short h A` says that `A` is a sort whose length can be
doubled `h` more times. Points have `h = 1000`, each level of pairing uses up one, and a lemma asks for more than the
lemmas that it uses. Instance search does this bookkeeping, so the numbers can be ignored in reading.
-/

noncomputable section

namespace PolynomialFactoring

open Classical

/-- The elements of `A` have codes, which are tuples of points. Not every tuple need be a code. -/
class Coding (Ω A : Type) where
  len : ℕ
  Codes : (Fin len → Ω) → A → Prop
  exists_code : ∀ a, ∃ u, Codes u a
  unique : ∀ {u a a'}, Codes u a → Codes u a' → a = a'

export Coding (len Codes exists_code)

variable {Ω A B C ι κ : Type}

instance Coding.tuple {l : ℕ} : Coding Ω (Fin l → Ω) := ⟨l, Eq, fun u => ⟨u, rfl⟩, fun h h' => h.symm.trans h'⟩

instance Coding.point : Coding Ω Ω := ⟨1, fun u a => u 0 = a, fun a => ⟨![a], rfl⟩, fun h h' => h.symm.trans h'⟩

instance Coding.unit : Coding Ω Unit := ⟨0, fun _ _ => True, fun _ => ⟨![], trivial⟩, fun _ _ => rfl⟩

variable [Coding Ω A] [Coding Ω B] [Coding Ω C]

instance Coding.pair : Coding Ω (A × B) where
  len := len Ω A + len Ω B
  Codes u p := Codes (u ∘ Fin.castAdd _) p.1 ∧ Codes (u ∘ Fin.natAdd _) p.2
  exists_code p := by
    obtain ⟨u, hu⟩ := exists_code (Ω := Ω) p.1
    obtain ⟨v, hv⟩ := exists_code (Ω := Ω) p.2
    exact ⟨Fin.append u v, by simpa [Function.comp_def] using hu, by simpa [Function.comp_def] using hv⟩
  unique h h' := Prod.ext (Coding.unique h.1 h'.1) (Coding.unique h.2 h'.2)

/-- Some entries of `x` code `a`, and the same entries of `y` code `a'`. -/
def Within (x y : ι → Ω) (a a' : A) : Prop := ∃ π : Fin (len Ω A) → ι, Codes (x ∘ π) a ∧ Codes (y ∘ π) a'

theorem within_pair {x y : ι → Ω} {p p' : A × B} :
    Within x y p p' ↔ Within x y p.1 p'.1 ∧ Within x y p.2 p'.2 := by
  refine ⟨fun ⟨π, h, h'⟩ => ⟨⟨_, h.1, h'.1⟩, ⟨_, h.2, h'.2⟩⟩, fun ⟨⟨π, h⟩, ρ, k⟩ => ⟨Fin.append π ρ, ?_⟩⟩
  have left : Fin.append π ρ ∘ Fin.castAdd _ = π := funext (Fin.append_left π ρ)
  have right : Fin.append π ρ ∘ Fin.natAdd _ = ρ := funext (Fin.append_right π ρ)
  rw [← left] at h
  rw [← right] at k
  exact ⟨⟨h.1, k.1⟩, h.2, k.2⟩

theorem within_unit {x y : ι → Ω} {a a' : Unit} : Within x y a a' := ⟨Fin.elim0, trivial, trivial⟩

/-- An inequality between numerals that instance search can prove. -/
class AtMost (h k : ℕ) : Prop where
  le : h ≤ k

instance {h k : ℕ} : AtMost h (no_index (k + h)) := ⟨Nat.le_add_left _ _⟩

namespace Coloring

variable [Fintype Ω] (M : Coloring Ω)

/-- `A` is a sort, and its codes stay short when their length is doubled `h` times. -/
class Short (h : ℕ) (A : Type) [Coding Ω A] : Prop where
  len_le : len Ω A * 2 ^ h ≤ shortLength
  /-- Coding the same object is an invariant relation. -/
  invariant : ∀ {ι : Type} {x y : ι → Ω} {π π' : Fin (len Ω A) → ι} {a : A}, M.Rel x y → Codes (x ∘ π) a →
    Codes (x ∘ π') a → ∃ a' : A, Codes (y ∘ π) a' ∧ Codes (y ∘ π') a'

variable {M} {h k l : ℕ}

theorem Short.of_le (short : M.Short k A) (le : h ≤ k) : M.Short h A :=
  ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos le)).trans short.len_le, short.invariant⟩

set_option synthInstance.checkSynthOrder false in
instance (priority := low) Short.mono [short : M.Short k A] [le : AtMost h k] : M.Short h A := short.of_le le.le

theorem Short.tuple (le : l * 2 ^ h ≤ shortLength) : M.Short h (Fin l → Ω) :=
  ⟨le, fun r e e' => ⟨_, rfl, funext fun i => M.regular.equalities r (congrFun (Eq.trans e' (Eq.symm e)) i)⟩⟩

instance Short.point : M.Short 1000 Ω :=
  ⟨(Nat.one_mul _).trans_le (two_pow_le_shortLength le_rfl),
    fun r e e' => ⟨_, rfl, M.regular.equalities r (Eq.trans e' (Eq.symm e))⟩⟩

instance Short.unit : M.Short h Unit := ⟨(Nat.zero_mul _).trans_le (Nat.zero_le _), fun _ _ _ => ⟨(), trivial, trivial⟩⟩

instance Short.fewPoints [le : AtMost l 1024] : M.Short 990 (Fin l → Ω) := by
  have (h : ℕ) (hh : h ≤ 990) : l * 2 ^ h ≤ shortLength :=
    calc l * 2 ^ h ≤ 2 ^ 10 * 2 ^ h := Nat.mul_le_mul_right _ le.le
      _ ≤ shortLength := Nat.pow_add 2 10 h ▸ two_pow_le_shortLength (by omega)
  exact .tuple (this _ le_rfl)

instance Short.code [short : M.Short h A] : M.Short h (Fin (len Ω A) → Ω) := .tuple short.len_le

instance Short.pair [sa : M.Short (h + 1) A] [sb : M.Short (h + 1) B] : M.Short h (A × B) where
  len_le := by
    have la := sa.len_le
    have lb := sb.len_le
    change (len Ω A + len Ω B) * 2 ^ h ≤ _
    rw [Nat.pow_succ, ← Nat.mul_assoc] at la lb
    rw [Nat.add_mul]
    omega
  invariant r e e' :=
    let ⟨a, ha⟩ := sa.invariant r e.1 e'.1
    let ⟨b, hb⟩ := sb.invariant r e.2 e'.2
    ⟨(a, b), ⟨ha.1, hb.1⟩, ha.2, hb.2⟩

variable (M A) in
theorem len_le [short : M.Short 0 A] : len Ω A ≤ shortLength := by simpa using short.len_le

variable (M) in
/-- Two objects have the same *type* if they have codes in one class. -/
def Same (a a' : A) : Prop := ∃ (ι : Type) (x y : ι → Ω), M.Rel x y ∧ Within x y a a'

theorem Same.exists_codes {a a' : A} (same : M.Same a a') : ∃ u u', M.Rel u u' ∧ Codes u a ∧ Codes u' a' :=
  let ⟨_, _, _, r, π, h⟩ := same
  ⟨_, _, M.regular.parts r π, h⟩

theorem Same.of_codes {a a' : A} {u u'} (r : M.Rel u u') (h : Codes u a) (h' : Codes u' a') : M.Same a a' :=
  ⟨_, u, u', r, id, h, h'⟩

theorem Same.refl (a : A) : M.Same a a :=
  let ⟨u, h⟩ := exists_code (Ω := Ω) a
  .of_codes ((M.regular.equivalence _).refl u) h h

theorem Same.symm {a a' : A} (same : M.Same a a') : M.Same a' a :=
  let ⟨_, _, r, h, h'⟩ := same.exists_codes
  .of_codes ((M.regular.equivalence _).symm r) h' h

/-- The type of a pair determines whether its entries are equal. -/
theorem Same.eq [short : M.Short 0 A] {a a' c' : A} (same : M.Same (a, a) (a', c')) : a' = c' := by
  obtain ⟨_, x, y, r, within⟩ := same
  obtain ⟨⟨π, h, h'⟩, ρ, k, k'⟩ := within_pair.1 within
  obtain ⟨z, hz, kz⟩ := short.invariant r h k
  exact (Coding.unique h' hz).trans (Coding.unique kz k')

/-- From `h : M.Same x y`, proves `M.Same x' y'` for tuples made of entries of `x` and the matching entries of `y`. -/
macro "rearrange " h:term : tactic =>
  `(tactic| (obtain ⟨ι, x, y, r, within⟩ := id $h
             refine ⟨ι, x, y, r, ?_⟩
             try simp only [within_pair] at within
             simp only [within_pair, within_unit, within, and_self]))

end Coloring

end PolynomialFactoring
