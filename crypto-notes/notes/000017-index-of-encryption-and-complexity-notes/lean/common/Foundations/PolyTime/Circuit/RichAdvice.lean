import Foundations.PolyTime.Circuit.GateAdvice
import Foundations.PolyTime.Machine.PolyBd

/-! Advice that is small yet rich enough: numbers and circuits bounded by a number `N` are included in the
advice, and whatever is computed from the advice is bounded by a power of `N`. -/

noncomputable section

namespace Pke.Unif

open Filter

universe u

variable {α : Type u} {N n : α → ℕ}

/-- The size of the advice is polynomial in `N`. -/
abbrev SmallAdvice (N : α → ℕ) (e : α → Tree) : Prop := PBound (fun a => enc (N a)) fun a => (e a).size

/-- The filter of properties `P` for which there is an advice `e` of size polynomial in `N` such that `P` holds
for every advice of size polynomial in `N` from which `e` is computed. -/
def richAdvice (N : α → ℕ) : Filter (α → Tree) where
  sets := {P | ∃ e, SmallAdvice N e ∧ ∀ e', SmallAdvice N e' → PTree e' e → e' ∈ P}
  univ_sets := ⟨_, .size, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨e, small, h⟩ le => ⟨e, small, fun e' small' rich => le (h e' small' rich)⟩
  inter_sets := fun ⟨e₁, small₁, h₁⟩ ⟨e₂, small₂, h₂⟩ => ⟨fun a => .node (e₁ a) (e₂ a),
    (small₁.add small₂).add (.const 1), fun e small rich => ⟨h₁ e small rich.fst, h₂ e small rich.snd⟩⟩

theorem eventually_ptree {e : α → Tree} (small : SmallAdvice N e) : ∀ᶠ e' in richAdvice N, PTree e' e :=
  ⟨e, small, fun _ _ rich => rich⟩

theorem exists_smallAdvice {P : (α → Tree) → Prop} (h : ∀ᶠ e in richAdvice N, P e) : ∃ e, SmallAdvice N e ∧ P e :=
  let ⟨e, small, h⟩ := h
  ⟨e, small, h e small .self⟩

/-- A number bounded by `N` can be included in the advice. -/
theorem eventually_ptime_of_le (le : ∀ a, n a ≤ N a) : ∀ᶠ e in richAdvice N, PTime e n :=
  eventually_ptree ((PTime.pbound PTree.self).of_le le).size_enc_nat

/-- A circuit of size bounded by `N` can be included in the advice. -/
theorem eventually_ptime_of_hasCirc {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
    [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → Y a}
    (h : ∀ a, HasCirc (f a) (N a)) (spaces : ∀ᶠ e in richAdvice N, PSpace e X ∧ PSpace e Y) :
    ∀ᶠ e in richAdvice N, PTime (ext e X) fun p => f p.1 p.2 := by
  obtain ⟨e, small, ⟨hX, hY⟩, hN⟩ := exists_smallAdvice (spaces.and (eventually_ptime_of_le fun _ => le_rfl))
  obtain ⟨e', -, small', time⟩ := exists_advice h hN.pbound hX hY
  exact (eventually_ptree (small'.pull_of_size id small)).mono fun _ rich => time.pull _ (rich.ext_map (φ := id) X)

/-- A gate list of length bounded by `N` can be included in the advice. -/
theorem eventually_uGates {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (ι a)]
    [∀ a, Finite (κ a)] (C : ∀ a, Gates (ι a) (κ a) (n a)) (le : ∀ a, n a ≤ N a)
    (wires : ∀ᶠ e in richAdvice N, Listed e ι ∧ Listed e κ) : ∀ᶠ e in richAdvice N, UGates e C := by
  obtain ⟨e, small, ⟨hι, hκ⟩, hn⟩ := exists_smallAdvice (wires.and (eventually_ptime_of_le le))
  obtain ⟨e', small', h⟩ := exists_uGates C hι hκ hn.pbound
  exact (eventually_ptree (small'.pull_of_size id small)).mono fun _ rich => h.pull id rich

/-- A number that is polynomially bounded in rich advice is bounded by a power of `N`. -/
theorem exists_le_pow_of_eventually {Q : α → ℕ → Prop} (two : ∀ a, 2 ≤ N a)
    (h : ∀ᶠ e in richAdvice N, ∃ T, PBound e T ∧ ∀ a, Q a (T a)) : ∃ k, ∀ a, ∃ T ≤ N a ^ k, Q a T :=
  let ⟨_, small, T, hT, h⟩ := exists_smallAdvice h
  let ⟨k, hk⟩ := (hT.pull_of_size id small).exists_le_pow two
  ⟨k, fun a => ⟨T a, hk a, h a⟩⟩

/-- A polynomially bounded function is at most a fixed power of its argument, for arguments at least two. -/
theorem exists_le_pow_of_polyBd {f : ℕ → ℕ} (h : Crypto.PolyBd f) : ∃ k, ∀ N, 2 ≤ N → f N ≤ N ^ k :=
  let ⟨k, hk⟩ := PBound.exists_le_pow (n := fun N : {N // 2 ≤ N} => N.1) ((PTime.pbound PTree.self).polyBd h) (·.2)
  ⟨k, fun N two => hk ⟨N, two⟩⟩

end Pke.Unif
