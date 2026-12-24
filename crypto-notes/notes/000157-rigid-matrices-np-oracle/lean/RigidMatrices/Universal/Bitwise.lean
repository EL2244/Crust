import RigidMatrices.Checking
import RigidMatrices.System
import RigidMatrices.Universal.BitSystem

/-!
# Boolean operations as constraints

NAND gives every Boolean operation, at all positions at once. Since one operand may be shifted, it also gives the
exchange of neighbouring entries. `IsTerm` says that a few constraints make a new unknown equal to a given function of
the old ones. The tactic `bitwise` uses these terms to express a formula.
-/

noncomputable section

namespace RigidMatrices

open Position

/-- The parameters of a system on matrices of bits, with a word length `b`. Factors polynomial in `b` are ignored. -/
structure Layout where
  (q μ ν w b : ℕ)
  wide : μ + 2 * ν < b

/-- The systems with these parameters. -/
def Layout.language (p : Layout) : Language (BitSystem p.μ p.ν p.w) (Stack p.μ p.ν) :=
  BitSystem.language p.q p.μ p.ν p.w p.b

theorem Layout.pos (p : Layout) : 0 < p.b := Nat.zero_lt_of_lt p.wide

theorem Layout.cost_eq (p : Layout) : p.language.cost = 2 ^ (2 * p.ν) := rfl

variable {Γ : Type} [Context Γ] {p : Γ → Layout} {w v : Γ → ℕ}

/-- The verifier knows the parameters, and a position fits in one of its words. -/
structure Layout.Known (p : Γ → Layout) : Prop where
  μ : Accessible fun γ => (p γ).μ
  ν : Accessible fun γ => (p γ).ν
  w : Accessible fun γ => (p γ).w
  b : Accessible fun γ => (p γ).b
  μ_small : Logarithmic fun γ => (p γ).μ
  ν_small : Logarithmic fun γ => (p γ).ν

theorem Layout.Known.weaken (hp : Known p) {D : Γ → Type} [∀ γ, Data (D γ)] : Known fun x : Σ γ, D γ => p x.1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hp
  constructor <;> checkable

omit [Context Γ] in
/-- A number of the order of the word length is an ignored factor. -/
theorem Layout.ignorable {n : Γ → ℕ} (h : ∀ γ, (p γ).μ + 2 * (p γ).ν < (p γ).b → n γ ≤ 2 * (p γ).b) :
    Ignorable (fun γ => (p γ).language) n :=
  ⟨2, fun γ => (h γ (p γ).wide).trans <| by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_right ..)⟩

namespace IsTerm

variable {t t' : ∀ γ, (ℕ → Stack (p γ).μ (p γ).ν) → Stack (p γ).μ (p γ).ν} (hp : Layout.Known p)
include hp

/-- A matrix that the verifier knows is brought in by one constraint. -/
theorem single {M : ∀ γ, BitMatrix (p γ).ν} (hM : Accessible M) :
    IsTerm (fun γ => (p γ).language) fun γ _ x => Stack.single (M γ) x := by
  obtain ⟨_, _, _, _, _, _⟩ := hp
  refine .of_equation (fun γ s names => ∃ i, (s i).input = names 1 ∧ (s i).value = M γ) ?_ ?_ ?_
  · simp only [Layout.cost_eq]
    checkable
  · exact fun γ s names X ⟨i, name, value⟩ solves => by simpa only [name, value] using (solves i).input
  · exact fun γ y (e : y 1 = .single (M γ)) => ⟨.input (M γ), rfl, fun s name h => by simp only [e]; exact h⟩

variable (ht : IsTerm (fun γ => (p γ).language) t) (ht' : IsTerm (fun γ => (p γ).language) t')

include ht ht' in
/-- A NAND is one constraint. -/
theorem nand (c : ∀ γ, Position (p γ).μ (p γ).ν) (hc : Accessible c) :
    IsTerm (fun γ => (p γ).language) fun γ y => .nand (c γ) (t γ y) (t' γ y) := by
  obtain ⟨_, _, _, _, _, _⟩ := hp
  refine operation (fun γ => Stack.nand (c γ)) ht ht' fun a b d => .of_equation (fun γ s names =>
    ∃ i, (s i).first = names a ∧ (s i).second = names b ∧ (s i).nand = names d ∧ (s i).offset = c γ) ?_ ?_ ?_
  · simp only [Layout.cost_eq]
    checkable
  · exact fun γ s names X ⟨i, same⟩ solves => by simpa only [same] using (solves i).nand
  · exact fun γ y e => ⟨.nand (c γ) (y a) (y b), rfl, fun s name h => by simp only [e]; exact h⟩

include ht ht' in
theorem not_and : IsTerm (fun γ => (p γ).language) fun γ y x => !(t γ y x && t' γ y x) :=
  (nand hp ht ht' (fun _ => ofNat 0) (by obtain ⟨_, _, _, _, _, _⟩ := hp; checkable)).congr fun _ _ =>
    funext fun _ => by simp only [Stack.nand, shift_zero]

include ht in
theorem not : IsTerm (fun γ => (p γ).language) fun γ y x => !t γ y x := (not_and hp ht ht).congr (by simp)

include ht ht' in
theorem and : IsTerm (fun γ => (p γ).language) fun γ y x => t γ y x && t' γ y x :=
  (not hp (not_and hp ht ht')).congr (by simp)

include ht ht' in
theorem or : IsTerm (fun γ => (p γ).language) fun γ y x => t γ y x || t' γ y x :=
  (not_and hp (not hp ht) (not hp ht')).congr (by simp)

include ht ht' in
theorem xor : IsTerm (fun γ => (p γ).language) fun γ y x => t γ y x ^^ t' γ y x :=
  (and hp (or hp ht ht') (not_and hp ht ht')).congr fun γ y => funext fun x => by
    cases t γ y x <;> cases t' γ y x <;> rfl

/-- The stack that is filled with one known bit. -/
theorem bit {c : Γ → Bool} (hc : Accessible c) : IsTerm (fun γ => (p γ).language) fun γ _ _ => c γ := by
  have ⟨_, _, _, _, _, _⟩ := hp
  have zero : IsTerm (fun γ => (p γ).language) fun _ _ _ => false :=
    (single hp (M := fun _ => .of fun _ _ => false) (by checkable)).congr (by simp [Stack.single])
  exact (((Expressible.known (P := fun γ => c γ = false) (by checkable)).and zero).or
    ((Expressible.known (P := fun γ => c γ = true) (by checkable)).and (not hp zero))).congr fun γ y => by
      cases h : c γ <;> simp [h]

/-- An unknown in which each entry is exchanged with its neighbour across bit `s` of the index. -/
theorem flip_unknown {a s : Γ → ℕ} (ha : Accessible a) (hs : Accessible s) (small : Logarithmic s) :
    IsTerm (fun γ => (p γ).language) fun γ y x => y (a γ) (Position.flip (s γ) x) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  exact (not hp (nand hp (bit hp (c := fun _ => true) (by checkable)) (unknown ha) (fun γ => ofNat (2 ^ s γ))
    (by checkable))).congr (by simp [Stack.nand, Position.flip])

end IsTerm

/-- An equation between two terms, written position by position. -/
theorem Expressible.everywhere {t t' : ∀ γ, (ℕ → Stack (p γ).μ (p γ).ν) → Stack (p γ).μ (p γ).ν}
    (ht : IsTerm (fun γ => (p γ).language) fun γ y x => t γ y x)
    (ht' : IsTerm (fun γ => (p γ).language) fun γ y x => t' γ y x) :
    Expressible (fun γ => (p γ).language) w v fun γ y => ∀ x, t γ y x = t' γ y x :=
  (Expressible.eq ht ht').congr fun _ _ => funext_iff.symm

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible first
  | apply Expressible.everywhere
  | apply IsTerm.bit
  | apply IsTerm.single
  | apply IsTerm.not
  | apply IsTerm.and
  | apply IsTerm.or
  | apply IsTerm.xor
  | apply IsTerm.flip_unknown
  | exact Layout.ignorable fun _ _ => by omega)

/-- Carries `Layout.Known p` over to a context with more data. -/
syntax "still_known " term : tactic

macro_rules | `(tactic| still_known $h) => `(tactic| first | exact $h | still_known Layout.Known.weaken $h)

/-- `expressible` for systems on matrices of bits. It also proves the conditions on known data. -/
macro "bitwise" : tactic => `(tactic| expressible <;> first
  | (with_reducible show Layout.Known _); still_known ‹Layout.Known _›
  | (with_reducible show Checks _ _ _); simp only [Layout.cost_eq]; checkable
  | checkable)

end RigidMatrices
