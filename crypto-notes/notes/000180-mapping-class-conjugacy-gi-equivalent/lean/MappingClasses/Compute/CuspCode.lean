import MappingClasses.Compute.Spelling

/-!
# The code of a cusp

A cusp is written down by the turns that lead to it from the base edge, as a compressed word. We call this its
*address*. It amounts to its continued fraction, so the numerator and the denominator may be doubly exponential in the
length of the code. A member of the modular group that is given by a compressed word can be applied to a cusp in
polynomial time (`Spelled.apply`): we put its word in front of the address, and pull the path tight.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

namespace Compressed

/-- The cusp with a given address. An address is a direction of the base edge, together with either the turns to be
taken from there, or nothing for the cusp at which the edge begins. -/
def ofAddress (p : Bool × Option (Word Bool)) : Cusp :=
  p.2.elim (half p.1 ⊤) fun w => walkApex (edgeOf (half p.1)) w.toList

theorem ofAddress_bijective : Function.Bijective ofAddress := by
  have left (w : List Bool) := ccw_walkApex (E := (⊤, 0)) farey_base w
  have right (w : List Bool) := ccw_walkApex (E := (0, ⊤)) farey_base.symm w
  have ne := farey_base.ne
  constructor
  · rintro ⟨ε, u⟩ ⟨ε', v⟩ eq
    obtain rfl : ε = ε' := by
      cases ε <;> cases ε' <;> cases u <;> cases v <;>
        simp only [ofAddress, half, edgeOf, Option.elim, Bool.false_eq_true, ↓reduceIte, S_top, S_zero,
          Perm.one_apply] at eq <;> grind [ccw_def]
    have edge := farey_base.map (half_mem ε)
    obtain _ | u := u <;> obtain _ | v := v
    · rfl
    · exact absurd eq (ccw_walkApex (E := edgeOf _) edge _).ne₁₃
    · exact absurd eq.symm (ccw_walkApex (E := edgeOf _) edge _).ne₁₃
    · rw [Word.ext (walkApex_injective (E := edgeOf _) edge eq)]
  · intro x
    obtain ⟨ε, h | h⟩ : ∃ ε, half ε ⊤ = x ∨ Ccw (half ε ⊤) (half ε 0) x := by
      obtain h | h : (⊤ = x ∨ Ccw ⊤ 0 x) ∨ 0 = x ∨ Ccw 0 ⊤ x := by by_picture [ne]
      exacts [⟨false, h⟩, ⟨true, by simpa only [half, ↓reduceIte, S_top, S_zero] using h⟩]
    · exact ⟨(ε, none), h⟩
    · obtain ⟨w, hw⟩ := exists_walkApex (E := edgeOf _) (farey_base.map (half_mem ε)) h
      exact ⟨(ε, some ⟨w⟩), hw⟩

/-- The address of a cusp. -/
@[irreducible] def address (x : Cusp) : Bool × Option (Word Bool) := (ofAddress_bijective.2 x).choose

@[simp] theorem ofAddress_address (x : Cusp) : ofAddress (address x) = x := by
  unfold address
  exact (ofAddress_bijective.2 x).choose_spec

@[simp] theorem address_ofAddress (p : Bool × Option (Word Bool)) : address (ofAddress p) = p :=
  ofAddress_bijective.1 (ofAddress_address _)

end Compressed

open Compressed

/-- An algorithm stores a cusp as its address. -/
instance : Coded Cusp :=
  ⟨fun x => enc (address x), enc_injective.comp (Function.LeftInverse.injective ofAddress_address)⟩

variable {A : Type} {e : A → Tree} {x : A → Cusp} {γ δ : A → Perm Cusp} {w : A → Word Bool}

namespace Compressed

@[ptime] theorem ptime_address (hx : PTime e x) : PTime e fun a => address (x a) := hx

@[ptime] theorem ptime_ofAddress {p : A → Bool × Option (Word Bool)} (hp : PTime e p) :
    PTime e fun a => ofAddress (p a) := PTree.congr hp fun a => congrArg enc (address_ofAddress (p a))

@[ptime] theorem _root_.MappingClasses.recognized_cusp : Recognized e fun _ => Cusp :=
  .of_codes (β := fun _ => Bool × Option (Word Bool)) (by polytime) (fun _ => address) (fun _ _ => rfl)
    fun _ p => ⟨_, address_ofAddress p⟩

/-- A compressed word for `γ a` in the generators of the modular group is computed in polynomial time. -/
structure Spelled (e : A → Tree) (γ : A → Perm Cusp) : Prop where
  exists_word : ∃ w : A → Word Bool, PTime e w ∧ ∀ a, γ a = spell (w a).toList

namespace Spelled

theorem mem (h : Spelled e γ) (a : A) : γ a ∈ modular :=
  let ⟨_, _, eq⟩ := h
  eq a ▸ spell_mem _

theorem pull {B : Type} {e' : B → Tree} (h : Spelled e γ) (b : B → A) (hb : PTree e' fun a => e (b a)) :
    Spelled e' fun a => γ (b a) :=
  let ⟨_, hw, eq⟩ := h
  ⟨_, hw.pull b hb, fun _ => eq _⟩

theorem weaken {ι : A → Type} [∀ a, Coded (ι a)] (h : Spelled e γ) : Spelled (ext e ι) fun p => γ p.1 :=
  h.pull _ ptree_ext

theorem congr (h : Spelled e γ) (eq : ∀ a, δ a = γ a) : Spelled e δ := (funext eq : δ = γ) ▸ h

theorem word (hw : PTime e w) : Spelled e fun a => spell (w a).toList := ⟨w, hw, fun _ => rfl⟩

@[ptime] protected theorem spell {l : A → List Bool} (hl : PTime e l) : Spelled e fun a => spell (l a) :=
  word (Word.ptime_mk hl)

@[ptime] theorem one : Spelled e fun _ => 1 := .spell (.const [])

@[ptime] protected theorem generator {g : A → Bool} (hg : PTime e g) : Spelled e fun a => generator (g a) :=
  (Spelled.spell (hg.cons .nil)).congr (by simp)

@[ptime] protected theorem S : Spelled e fun _ => S := .generator (.const true)
@[ptime] protected theorem N : Spelled e fun _ => N := .generator (.const false)

@[ptime] theorem mul (hγ : Spelled e γ) (hδ : Spelled e δ) : Spelled e fun a => γ a * δ a :=
  let ⟨_, hu, eq⟩ := hγ
  let ⟨_, hv, eq'⟩ := hδ
  ⟨_, Word.ptime_append hu hv, by simp [eq, eq']⟩

@[ptime] theorem ite {c : A → Prop} [∀ a, Decidable (c a)] (hc : PDec e c) (hγ : Spelled e γ) (hδ : Spelled e δ) :
    Spelled e fun a => if c a then γ a else δ a :=
  let ⟨_, hu, eq⟩ := hγ
  let ⟨_, hv, eq'⟩ := hδ
  ⟨_, PTime.ite hc hu hv, fun a => by split <;> simp [*]⟩

/-- A product of exponentially many factors, whose order is given by a compressed word. -/
theorem prod {β : Type} [Coded β] {w : A → Word β} {γ : A → β → Perm Cusp} (hw : PTime e w)
    (hγ : Spelled (ext e fun _ => β) fun p => γ p.1 p.2) : Spelled e fun a => ((w a).toList.map (γ a)).prod :=
  let ⟨u, hu, eq⟩ := hγ
  ⟨_, Word.ptime_flatMap (f := fun a x => u ⟨a, x⟩) hw hu, fun a => by simp [spell_flatMap, ← eq]⟩

@[ptime] theorem inv (hγ : Spelled e γ) : Spelled e fun a => (γ a)⁻¹ := by
  obtain ⟨w, hw, eq⟩ := hγ
  refine (prod (γ := fun _ g => if g then S else N * N) (Word.ptime_reverse hw) (by polytime)).congr fun a => ?_
  rw [eq, Word.toList_reverse]
  induction (w a).toList with
  | nil => simp
  | cons g l ih =>
    cases g <;> simp [ih, generator, inv_eq_of_mul_eq_one_left S_mul_S, inv_eq_of_mul_eq_one_left N_mul_N_mul_N]

theorem pow {k : A → ℕ} (hγ : Spelled e γ) (hk : BTime e k) : Spelled e fun a => γ a ^ k a :=
  (prod (w := fun a => Word.pow ⟨[()]⟩ (k a)) (γ := fun a _ => γ a) (by polytime) hγ.weaken).congr (by simp)

@[ptime] theorem zpow {k : A → ℤ} (hγ : Spelled e γ) (hk : BTime e k) : Spelled e fun a => γ a ^ k a :=
  ((hγ.pow (k := fun a => (k a).toNat) (by polytime)).mul (hγ.pow (k := fun a => (-k a).toNat) (by polytime)).inv).congr
    fun a => by rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub, Int.toNat_sub_toNat_neg]

@[ptime] protected theorem turns (hw : PTime e w) : Spelled e fun a => turns (w a).toList :=
  word (w := fun a => (w a).flatMap fun t => ⟨spellTurn t⟩) (by polytime)

end Spelled

/-- An end of the last edge of a walk was the apex just before the last turn away from it. -/
private theorem end_walkEdge (E : Cusp × Cusp) (t : Bool) (r : List Bool) :
    (if t then Prod.fst else Prod.snd) (walkEdge E r.reverse) =
      if r.findIdx (· != t) < r.length then walkApex E (r.drop (r.findIdx (· != t) + 1)).reverse
      else (if t then Prod.fst else Prod.snd) E := by
  induction r with
  | nil => rfl
  | cons s r ih => cases s <;> cases t <;> simp_all [walkEdge_append, turnEdge, List.findIdx_cons, walkApex]

/-- The image of `∞` is one of the three corners of the triangle at which the tight path ends. -/
private theorem ptime_apply_top (hγ : Spelled e γ) : PTime e fun a => γ a ⊤ := by
  obtain ⟨w, hw, eq⟩ := hγ
  let corner (ε : Bool) (v : Word Bool) (t : Bool) : Cusp :=
    if v.reverse.findIdx (· != t) < v.reverse.length then
      ofAddress (ε, some (v.reverse.drop (v.reverse.findIdx (· != t) + 1)).reverse)
    else ofAddress (if t then ε else !ε, none)
  have corner_eq (ε v t) : (half ε * turns v.toList) (if t then ⊤ else 0) = corner ε v t := by
    have := end_walkEdge (edgeOf (half ε)) t v.toList.reverse
    rw [List.reverse_reverse, walkEdge_edgeOf (half_mem ε)] at this
    cases t
    · exact this.trans (if_congr .rfl rfl (by cases ε <;> simp [ofAddress, half]))
    · exact this
  have fast : PolyTime fun n : Bool × Word Bool × Fin 3 =>
      if n.2.2 = 2 then ofAddress (n.1, some n.2.1) else corner n.1 n.2.1 (decide (n.2.2 = 0)) := by polytime
  refine (fast.call (canFind_normalForm.ptime_run hw)).congr fun a => ?_
  rw [eq, canFind_normalForm.spec (w a) trivial]
  obtain ⟨ε, v, k⟩ := canFind_normalForm.run (w a)
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp [← corner_eq, rotation, pow_succ, ofAddress, walkApex_edgeOf (half_mem ε)]

/-- One can find a member of the modular group that takes `∞` to a given cusp. -/
theorem exists_spelled (hx : PTime e x) : ∃ γ, Spelled e γ ∧ ∀ a, γ a ⊤ = x a := by
  refine ⟨fun a => half (address (x a)).1 *
    if (address (x a)).2.isSome then turns ((address (x a)).2.getD default).toList * N * N else 1, by polytime,
    fun a => .trans ?_ (ofAddress_address _)⟩
  dsimp only
  obtain ⟨ε, _ | w⟩ := address (x a) <;> simp [ofAddress, walkApex_edgeOf (half_mem ε)]

/-- A compressed word in the modular group can be applied to a cusp. -/
theorem Spelled.apply (hγ : Spelled e γ) (hx : PTime e x) : PTime e fun a => γ a (x a) :=
  let ⟨_, hδ, eq⟩ := exists_spelled hx
  (ptime_apply_top (hγ.mul hδ)).congr (by simp [eq])

end Compressed

end MappingClasses
