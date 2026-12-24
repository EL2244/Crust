import PathHiding.Netlists
import PathHiding.Trees.Pseudorandom
import Shared.Complexity.Bits.Renaming
import Shared.Cryptography.Pseudorandom.Stream

/-!
# Generators and pseudorandom functions with values in any space of strings

They all come from one generator that stretches by one bit (Lemma 7.9, and "Keys" in Section 8).
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- A circuit that stretches `N` bits to `N + 1`. -/
abbrev Generator (N : ℕ) : Type := Netlist (Fin N) (Fin (N + 1))

variable {N j : ℕ}

/-- The generator is small and secure. -/
structure SecureGenerator (A : Budget) (G : Generator N) : Prop where
  key_le : N ≤ A.size
  gates_le : G.1 ≤ A.size
  pseudorandom : Pseudorandom (law G.run) A.S A.ε

/-- The next key and one more bit. -/
def advance (G : Generator N) (k : Str N) : Str N × F2 := (fun i => G.run k i.castSucc, G.run k (Fin.last N))

open Classical in
/-- A numbering of the positions of a string. -/
def positionNumber {Y : Type} [Bits Y] [Coded (Idx Y)] (p : Idx Y) : Fin (len Y) :=
  ⟨(allOf (Idx Y)).idxOf p, (List.idxOf_lt_length_iff.2 (mem_allOf p)).trans_eq length_allOf⟩

section
variable (G : Generator N) (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)]

/-- The generator of Blum and Micali, run for long enough to fill an element of `Y`. -/
def expand (k : Str N) : Y := (bitsEquiv Y).symm fun p => stream (advance G) (len Y) k (positionNumber p)

/-- The tree of Goldreich, Goldwasser and Micali, with outputs in `Y`. -/
def keyTree : TreeProgram (Str N) Y := ⟨expand G (F2 → Str N), expand G Y⟩

/-- Its pseudorandom function. -/
def prf {w : ℕ} (k : Str N) (z : Str w) : Y := (keyTree G Y).value k z

private theorem isProj_split : IsProj fun v : Str (N + 1) => (fun i : Fin N => v i.castSucc, v (Fin.last N)) :=
  (IsProj.pi fun i : Fin N => IsProj.apply i.castSucc).prodMk (IsProj.apply _)

theorem hasCirc_advance : HasCirc (advance G) G.1 := isProj_split.comp_circ G.hasCirc_run

@[small_rule] theorem hasCirc_expand : HasCirc (expand G Y) (len Y * G.1) :=
  (isProj_ofBits (R := Y) positionNumber).comp_circ (hasCirc_stream (hasCirc_advance G))

end

attribute [small_rule] Netlist.hasCirc_run

/-- The values of a key that may be punctured. -/
def puncturedPrf (G : Generator N) (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] {w : ℕ}
    (key : Punctured (Str N) Y w) (z : Str w) : Y := ((keyTree G Y).punctured w).value key z

@[small_rule] theorem small_puncturedPrf : ∃ k, ∀ {N w : ℕ} (G : Generator N) (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y]
    [Coded (Idx Y)], Small (N + G.1 + w + len Y) k fun p : Punctured (Str N) Y w × Str w => puncturedPrf G Y p.1 p.2 :=
  ⟨_, fun {N w} G Y _ _ _ _ =>
    have : Small (N + G.1 + w + len Y) _ ((keyTree G Y).punctured w).out := by small
    by small⟩

theorem pseudorandom_expand {G : Generator N} (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y]
    (S : ℕ) (ε : ℝ) (h : Pseudorandom (law G.run) (S + len Y * G.1) ε) : Pseudorandom (law (expand G Y)) S (len Y * ε) := by
  classical
  have step : Pseudorandom (law (advance G)) _ ε := h.map_proj isProj_split (law_bijective (Fin.succFunEquiv F2 N).bijective)
  have distinct : Function.Injective (positionNumber (Y := Y)) := fun p q eq =>
    (List.idxOf_inj (mem_allOf p)).1 (congrArg Fin.val eq)
  exact (step.stream (hasCirc_advance G) le_rfl).map_proj (isProj_ofBits (R := Y) positionNumber)
    ((law_comp (law_coordinates distinct) (bitsEquiv Y).symm).trans (law_bijective (bitsEquiv Y).symm.bijective))

/-- **Lemma 7.9.** -/
theorem expand_alike : ∃ e, ∀ {A : Budget} {N : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y], AtMost A.size j (len Y) →
      law (expand G Y) ∼[A, e] unif Y :=
  ⟨_, fun hG Y _ _ _ _ _ short => (Alike.of_indist hG.pseudorandom).reduce (pseudorandom_expand Y) (by small)⟩

theorem keyTree_generates : ∃ i e, ∀ {A : Budget} {N : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y], AtMost A.size j (len Y) →
      (keyTree G Y).Generates A i e :=
  ⟨_, _, fun {_ N _} hG Y _ _ _ _ _ short => .intro (by small) (by small)
    (expand_alike.choose_spec hG (F2 → Str N) (by small)) (expand_alike.choose_spec hG Y short)⟩

/-- The whole table of the pseudorandom function looks uniform, if it is small. -/
theorem prf_alike {k : ℕ} : ∃ e, ∀ {A : Budget} {N w : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y], AtMost A.size j (len Y) →
      AtMost A.size k (2 ^ w) → law (prf G Y (w := w)) ∼[A, e] unif _ :=
  ⟨_, fun hG Y _ _ _ _ _ short few => table_alike.choose_spec (keyTree_generates.choose_spec.choose_spec hG Y short) few⟩

/-- Its value at `z` looks uniform to the holder of the key punctured at `z`. -/
theorem prf_punctured_alike {k : ℕ} : ∃ e, ∀ {A : Budget} {N w : ℕ} {G : Generator N}, SecureGenerator A G →
    ∀ (Y : Type) [Bits Y] [AddCommGroup Y] [LinearBits Y] [Coded (Idx Y)] [Finite Y], AtMost A.size j (len Y) →
      AtMost A.size k w → ∀ z : Str w, (law fun key => ((keyTree G Y).coPath key z, prf G Y key z)) ∼[A, e] unif _ :=
  ⟨_, fun hG Y _ _ _ _ _ short few => punctured_alike.choose_spec (keyTree_generates.choose_spec.choose_spec hG Y short) few⟩

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {N w : α → ℕ} {G : ∀ a, Generator (N a)} {Y : α → Type} [∀ a, Bits (Y a)]
  [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {k : ∀ a, Str (N a)}

@[ptime] theorem ptime_expand (hG : PTime e G) (hY : PSpace e Y) (hk : PTime e k) :
    PTime e fun a => expand (G a) (Y a) (k a) := by
  have := PTime.of_listed_fin hk.listed
  have := hY.idx
  simp only [expand, stream, advance, positionNumber]
  ptime

@[ptime] theorem ptime_prf {z : ∀ a, Str (w a)} (hG : PTime e G) (hY : PSpace e Y) (hk : PTime e k) (hz : PTime e z) :
    PTime e fun a => prf (G a) (Y a) (k a) (z a) := by
  have := PTime.of_listed_fin hk.listed
  have := PTime.of_listed_fin hz.listed
  simp only [prf, keyTree, TreeProgram.value, TreeProgram.walk]
  ptime

end PathHiding
