import RefutingSat.Encryption.Hybrids
import RefutingSat.Hints.Problem
import Shared.Complexity.Circuit.Gates

/-!
# A puzzle as a circuit that computes its own keys

To garble the circuit of a puzzle, we give each wire two keys. The keys of a secret input are its two hints, and we draw
the others ourselves. The *hidden point* lists the value and the active key of every wire. Each of its coordinates is
given by a known table of the values of two wires. This is so even for the active key of a secret input, because the
circuit outputs it.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

/-- Two keys for each wire. -/
abbrev Keys (W Key : Type) : Type := W → F2 → Key → F2

/-- The hidden point has the value of the wire `w` at `(w, none)`, and bit `o` of its active key at `(w, some o)`. -/
abbrev Coordinate (W Key : Type) : Type := W × Option Key

variable {R W Key ι : Type} [Bits R] [Fintype W] [Fintype Key] [Fintype ι] {N d s : ℕ}

/-- The active keys are those of the point `c`, and the others are uniform. -/
def keysAt (c : Coordinate W Key → F2) : Law (Keys W Key) := hints (fun w o => c (w, some o)) fun w => c (w, none)

/-- Each coordinate has a table that is indexed by the values of two wires. It may depend on public data in `R`, and on
the keys of later wires. -/
structure Tables (R W Key : Type) where
  (left right : Coordinate W Key → W)
  entry : R × Keys W Key → Coordinate W Key → F2 → F2 → F2
  rank : W → ℕ
  acyclic (ρ k k' v) : (∀ w, rank (left v) < rank w → rank (right v) < rank w → k w = k' w) →
    entry (ρ, k) v = entry (ρ, k') v

/-- The tables give the point `c`, whatever the inactive keys are. -/
def Tables.Compute (C : Tables R W Key) (ρ : R) (c : Coordinate W Key → F2) : Prop :=
  ∀ k ∈ (keysAt c).support, ∀ v, C.entry (ρ, k) v (c (C.left v, none)) (c (C.right v, none)) = c v

variable (R W Key) in
/-- Tables that compute a point, one of whose coordinates stays hidden from someone who sees the public data and all
keys. -/
structure HiddenBit (N d : ℕ) extends Tables R W Key where
  easy (v b₀ b₁) : Easy N 1 fun input => entry input v b₀ b₁
  hidden : Coordinate W Key
  draw : F2 → Law (R × (Coordinate W Key → F2))
  valid (τ) : ∀ p ∈ (draw τ).support, toTables.Compute p.1 p.2 ∧ p.2 hidden = τ
  alike : Alike N d ((draw 0).bind fun p => (keysAt p.2).map (p.1, ·))
    ((draw 1).bind fun p => (keysAt p.2).map (p.1, ·))

/-- Hints with a uniform label are two uniform strings. -/
theorem hints_sumElim {L : Type} [Finite L] [Nonempty L] (label : ι → L) (x : ι ⊕ W → F2) :
    ((unif (W → L)).bind fun more => hints (Sum.elim label more) x) =
      (hints label (x ∘ .inl)).bind fun Y => law fun k : W → F2 → L => Sum.elim Y k := by
  have other : ∀ a : F2, a + 1 ≠ a := by decide
  let e : (W → L) × (ι ⊕ W → L) ≃ (ι → L) × (W → F2 → L) :=
    { toFun p := (fun i => p.2 (.inl i), fun w b => if b = x (.inr w) then p.1 w else p.2 (.inr w))
      invFun p := (fun w => p.2 w (x (.inr w)), Sum.elim p.1 fun w => p.2 w (x (.inr w) + 1))
      left_inv p := Prod.ext (by simp) (funext fun w => by cases w <;> simp [other])
      right_inv p := Prod.ext rfl <| funext₂ fun w b => by
        by_cases h : b = x (.inr w)
        exacts [by simp [h], by simp [h, F2.add_one_eq_of_ne h]] }
  refine Law.ext' fun φ => ?_
  have := ex_unif_equiv e fun p => φ (Sum.elim (fun i b => if b = x (.inl i) then label i else p.1 i) p.2)
  simp only [ex_unif_pair, hints, Law.ex_bind, ex_law] at this ⊢
  refine Eq.trans ?_ this
  exact Law.ex_congr _ fun _ => Law.ex_congr _ fun _ => congrArg φ (funext fun w => by cases w <;> rfl)

namespace Wire

/-- The wires of a circuit: secret inputs, public inputs, constants and gates. -/
abbrev _root_.RefutingSat.Wire (ι R : Type) [Bits R] (s : ℕ) : Type := ι ⊕ Idx R ⊕ F2 ⊕ Fin s

variable (C : Gates (Idx R ⊕ ι) (ι × Key) s) (i₀ : ι)

/-- The wire that gate number `g` means by a name. A later gate counts as the constant 0. -/
def named (g : ℕ) : (Idx R ⊕ ι) ⊕ F2 ⊕ Fin s → Wire ι R s
  | .inl (.inr i) => .inl i
  | .inl (.inl j) => .inr (.inl j)
  | .inr (.inl c) => .inr (.inr (.inl c))
  | .inr (.inr g') => if g' < g then .inr (.inr (.inr g')) else .inr (.inr (.inl 0))

/-- Secret inputs come first, then public inputs and constants, and then the gates in their order. -/
def rank : Wire ι R s → ℕ
  | .inl _ => 0
  | .inr (.inr (.inr g)) => g + 2
  | .inr _ => 1

omit [Fintype ι] in
theorem rank_named (g : ℕ) (v : (Idx R ⊕ ι) ⊕ F2 ⊕ Fin s) : rank (named g v) < g + 2 := by
  rcases v with (_ | _) | _ | g' <;> simp only [named] <;> try split_ifs
  all_goals simp only [rank]; omega

/-- The wire that the table of a coordinate reads on one side. -/
def source (side : Fin s → (Idx R ⊕ ι) ⊕ F2 ⊕ Fin s) : Coordinate (Wire ι R s) Key → Wire ι R s
  | (.inl i, none) => .inl i
  | (.inl i, some o) => named s (C.out (i, o))
  | (.inr (.inr (.inr g)), _) => named g (side g)
  | (.inr _, _) => .inl i₀

/-- The truth table of a wire that is not a secret input. -/
def gate (ρ : R) (b₀ b₁ : F2) : Idx R ⊕ F2 ⊕ Fin s → F2 := Sum.elim (bits ρ) (Sum.elim id (C.op · b₀ b₁))

/-- The tables of the circuit `C`. -/
def tables : Tables R (Wire ι R s) Key where
  left := source C i₀ C.left
  right := source C i₀ C.right
  entry input v b₀ b₁ := v.1.elim (fun _ => b₀) fun w =>
    v.2.elim (gate C input.1 b₀ b₁ w) (input.2 (.inr w) (gate C input.1 b₀ b₁ w))
  rank := rank
  acyclic ρ k k' := by
    have earlier (side w o) : rank (source C i₀ side (.inr w, o)) < rank (.inr w : Wire ι R s) := by
      rcases w with _ | _ | g
      exacts [Nat.one_pos, Nat.one_pos, rank_named _ _]
    rintro ⟨i | w, o⟩ same
    · rfl
    · simp only [Sum.elim_inr, same _ (earlier _ w o) (earlier _ w o)]

/-- The value of each wire, for given public data and a given secret. -/
def value (p : R × (ι → F2)) : Wire ι R s → F2 :=
  Sum.elim p.2 (Sum.elim (bits p.1) (Sum.elim id (C.value (Sum.elim (bits p.1) p.2))))

/-- The hidden point, when `active` lists the active keys of the wires that are not secret inputs. -/
def point (p : R × (ι → F2)) (active : Idx R ⊕ F2 ⊕ Fin s → Key → F2) (v : Coordinate (Wire ι R s) Key) : F2 :=
  v.2.elim (value C p v.1) (Sum.elim (fun i o => C.run (Sum.elim (bits p.1) p.2) (i, o)) active v.1)

/-- The tables give the hidden point. -/
theorem tables_compute (p active) : (tables C i₀).Compute p.1 (point C p active) := by
  have reads (g : Fin s) (v) :
      value C p (named g v) = Gates.read (Sum.elim (bits p.1) p.2) (C.value (Sum.elim (bits p.1) p.2)) g v := by
    rcases v with (_ | _) | _ | g'
    iterate 3 rfl
    exact apply_ite (value C p) ..
  have gates (w o) : gate C p.1 (value C p (source C i₀ C.left (.inr w, o)))
      (value C p (source C i₀ C.right (.inr w, o))) w = value C p (.inr w) := by
    rcases w with _ | _ | g
    exacts [rfl, rfl, (congrArg₂ (C.op g) (reads g _) (reads g _)).trans (C.value_eq _ g).symm]
  rintro _ mem ⟨i | w, _ | o⟩
  all_goals obtain ⟨noise, rfl⟩ := mem_support_law.1 mem
  · rfl
  · change value C p (named s (C.out (i, o))) = (C.out (i, o)).elim _ _
    rcases C.out (i, o) with (_ | _) | _ | g <;> simp [named, value]
  · exact gates w none
  · exact congrFun (ite_eq_left (gates w (some o))) o

end Wire

/-- Puzzles that hide the bit `i₀` of their secret give tables with a hidden bit. -/
theorem exists_hiddenBit {g : R × (ι → F2) → ι → Key → F2} (circuit : HasCirc g s)
    {μ : F2 → Law (R × (ι → F2))} {i₀ : ι} (begins : ∀ τ, ∀ p ∈ (μ τ).support, p.2 i₀ = τ)
    (hard : Alike N (d + 1) (puzzle g (μ 0)) (puzzle g (μ 1))) :
    ∃ (W : Type) (_ : Fintype W), Fintype.card W = Fintype.card ι + (len R + (2 + s)) ∧
      Nonempty (HiddenBit R W Key N d) := by
  obtain ⟨C, rfl⟩ : ∃ C : Gates (Idx R ⊕ ι) (ι × Key) s, g = fun p i o => C.run (Sum.elim (bits p.1) p.2) (i, o) := by
    obtain ⟨C, run⟩ := hasCirc_iff_gates.1 circuit
    refine ⟨C.rename (Sum.map id Sigma.fst) fun q : ι × Key => ⟨q.1, q.2, ()⟩, ?_⟩
    funext p i o
    rw [Gates.run_rename]
    exact (congrFun (run p) ⟨i, o, ()⟩).symm.trans (congrArg (C.run · _) (funext fun j => by cases j <;> rfl))
  refine ⟨Wire ι R s, inferInstance, by simp [card_idx], ⟨Wire.tables C i₀, ?_, (.inl i₀, none),
    fun τ => (μ τ).bind fun p => law fun active => (p.1, Wire.point C p active), fun τ c mem => ?_, ?_⟩⟩
  · rintro ⟨i | w, o⟩ b₀ b₁
    · exact .const b₀
    refine Easy.bind (f := fun input : R × Keys (Wire ι R s) Key => Wire.gate C input.1 b₀ b₁ w)
      (g := fun b input => o.elim b (input.2 (.inr w) b)) (.bit ?_) fun b => .bit (.elim o (.const b) (by fun_prop))
    rcases w with j | w
    exacts [IsProj.id.fst.bit j, .const (w.elim id (C.op · b₀ b₁))]
  · simp only [Law.mem_support_bind, mem_support_law] at mem
    obtain ⟨p, mem, active, rfl⟩ := mem
    exact ⟨Wire.tables_compute C i₀ p active, begins τ p mem⟩
  · refine (hard.reduce (unif (Keys (Idx R ⊕ F2 ⊕ Fin s) Key)) (f := fun k input => (input.1, Sum.elim input.2 k))
      fun k => .proj (IsProj.id.fst.prodMk (.sumElim IsProj.id.snd (.const k)))).congr ?_ ?_
    all_goals
      rw [puzzle, Law.bind_bind, Law.bind_bind]
      exact Law.bind_congr _ fun p => congrArg (fun ν => Law.map ν (Prod.mk p.1))
        (hints_sumElim (fun i o => C.run (Sum.elim (bits p.1) p.2) (i, o)) (Wire.value C p))

end RefutingSat
