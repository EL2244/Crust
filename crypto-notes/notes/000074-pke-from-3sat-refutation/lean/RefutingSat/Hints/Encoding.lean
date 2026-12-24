import RefutingSat.Circuits.Bitwise
import Bridges.ThreeXors.Descriptions
import ThreeXors.Paper.StatementsInFull

/-!
# The encoding of circuits in the hint problem

*Three XORs* describes a circuit by a truth table for each pair of wires. We need two facts about this
encoding. One circuit of polynomial size evaluates all descriptions. Conversely, when public data are wired into a fixed
circuit, each bit of the resulting description is easy to compute from the data.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography
open ThreeXors.Paper (Description)

variable {n s t : ℕ}

/-! ## Evaluating a description -/

theorem easy_foldl {X : Type} [Bits X] {N d i : ℕ} {step : Fin i → F2 → X → F2} (small : i ≤ N)
    (easy : ∀ j v, Easy N d (step j v)) : Easy N (d + 3) fun x => Fin.foldl i (fun v j => step j v x) 0 :=
  (Easy.foldr (List.finRange i).reverse step 0 Finset.univ (le_budget (by simp)) (by simpa using small)
    (fun _ _ _ => Finset.mem_univ _) fun j _ => easy j).congr fun x => by
      rw [Fin.foldl_eq_finRange_foldl, List.foldr_reverse]

/-- One circuit of polynomial size evaluates all descriptions. -/
theorem cheap_wires (n s t : ℕ) : Cheap (n + s + t) 7 fun p : Description n s t × Str n => p.1.wire p.2 := by
  let State := (Description n s t × Str n) × Str (n + s + t)
  let next (i : Fin (n + s + t)) (q : State) : F2 := if h : i.val < n then q.1.2 ⟨i, h⟩
    else Fin.foldl i (fun v j => q.1.1 i (j.castLE i.2.le) v (q.2 (j.castLE i.2.le))) 0
  have table (i j v) : Easy (n + s + t) 1 fun q : State => q.1.1 i j v (q.2 j) :=
    Easy.bind (g := fun w (q : State) => q.1.1 i j v w) (.bit ((IsProj.apply j).comp IsProj.id.snd)) fun w =>
      .bit (by unfold State; fun_prop)
  have easy (i) : Easy (n + s + t) 4 (next i) := by
    by_cases h : i.val < n <;> simp only [next, h, dite_true, dite_false]
    · exact .bit ((IsProj.apply _).comp IsProj.id.fst.snd)
    · exact easy_foldl i.2.le fun j => table i (j.castLE i.2.le)
  refine HasCirc.congr (Cheap.loop (n := n + s + t) (d := 6)
    (state := fun r (p : Description n s t × Str n) i => if i.val < r then p.1.wire p.2 i else 0)
    (step := fun r q i => if i.val = r then next i q else q.2 i) le_rfl (.proj (.const fun _ => 0))
    (fun r _ => .pi (by simp) fun i => Easy.cheap ?_ (by simp [len_F2])) fun r _ p => funext fun i => ?_)
    fun p => funext fun i => (ite_eq_left i.2).symm
  · by_cases h : i.val = r <;> simp only [h, ite_true, ite_false]
    exacts [easy i, .bit ((IsProj.apply _).comp IsProj.id.snd)]
  · obtain rfl | h := eq_or_ne i.val r
    · simp only [ite_true, Nat.lt_succ_self, next, Fin.val_castLE, Fin.is_lt]
      rw [Description.wire]
    · simp only [h, ite_false, show i.val < r + 1 ↔ i.val < r by omega]

/-! ## Writing a description -/

variable {R : Type} [Bits R] {N d : ℕ}

/-- Wire `i` is a function of two earlier wires, and its truth table is easy to compute from the public data. -/
def IsGate (N d : ℕ) (val : ℕ → R × Str n → F2) (i : ℕ) : Prop :=
  ∃ (p q : ℕ) (op : R → F2 → F2 → F2), p < i ∧ q < i ∧ Easy N d op ∧ ∀ z, val i z = op z.1 (val p z) (val q z)

/-- If the truth tables of the gates are easy to compute from the public data, then so is each bit of the description. -/
theorem exists_description_of_gates {val : ℕ → R × Str n → F2} (input : ∀ (i : Fin n) z, val i z = z.2 i)
    (gate : ∀ i, n ≤ i → i < n + s + t → IsGate N d val i) :
    ∃ code : R → Description n s t, Bitwise N d code ∧ ∀ z i, (code z.1).wire z.2 i = val i z := by
  choose! p q op left right easy eq using gate
  let code (ρ : R) : Description n s t := fun i =>
    if n ≤ i.val then fun j => Bridges.chainStep (op i ρ) (p i) (q i) j else 0
  refine ⟨code, .pi fun i => Easy.bitwise ?_, fun z i => ?_⟩
  · by_cases h : n ≤ i.val <;> simp only [code, h, ite_true, ite_false]
    exacts [(easy i h i.2).map fun op (j : Fin _) => Bridges.chainStep op (p i) (q i) j, .const 0]
  induction i using WellFoundedLT.induction with | ind i earlier
  rw [Description.wire]
  split_ifs with h
  · exact (input ⟨i, h⟩ z).symm
  · rw [not_lt] at h
    simp only [fun j : Fin i => earlier (j.castLE i.2.le) j.2]
    simp only [code, ite_eq_left h, Fin.val_castLE]
    rw [Bridges.foldl_chainStep _ _ _ (val · z), ite_eq_left (max_lt (left i h i.2) (right i h i.2)), eq i h i.2]

/-- **Wiring in public data.** The map `g (ρ, ·)` has a description that is easy to compute from `ρ`. -/
theorem exists_description [NeZero n] {g : R × Str n → Str t} (circ : HasCirc g s) (N : ℕ) :
    ∃ code : R → Description n s t, Bitwise N 1 code ∧ ∀ ρ x, (code ρ).run x = g (ρ, x) := by
  obtain ⟨s', le, S', gates', out⟩ := circ
  obtain ⟨S, gates, sub⟩ := gates'.pad ⟨_, const_mem_inputs 0⟩ le
  obtain ⟨w, wires, step⟩ := gates.exists_seq
  have pos := NeZero.pos n
  let val (i : ℕ) (z : R × Str n) : F2 :=
    if h : i < n then z.2 ⟨i, h⟩ else if i < n + s then w (i - n) z
    else if h : i - (n + s) < t then g z ⟨_, h⟩ else 0
  have input (i : Fin n) (z) : val i z = z.2 i := dite_eq_left i.2
  have inner (k) (hk : k < s) (z) : val (n + k) z = w k z := by simp [val, hk]
  have output (o : Fin t) (z) : val (n + s + o) z = g z o := by simp [val, show ¬n + s + o < n by omega]
  -- A wire of the given circuit is a wire of the new one, or is known from the public data.
  have source (k) (hk : k ≤ s) (a) (ha : a ∈ inputs (R × Str n) ∪ w '' Set.Iio k) :
      ∃ (p : ℕ) (φ : R → F2 → F2), p < n + k ∧ Easy N 0 φ ∧ ∀ z, a z = φ z.1 (val p z) := by
    rcases ha with (⟨j | ⟨i, _⟩, rfl⟩ | ⟨c, rfl⟩) | ⟨j, hj, rfl⟩
    · exact ⟨0, _, by omega, (Easy.bit (IsProj.id.bit j)).map fun b _ => b, fun _ => rfl⟩
    · exact ⟨i, _, by omega, .const id, fun z => (input i z).symm⟩
    · exact ⟨0, _, by omega, .const fun _ => c, fun _ => rfl⟩
    · exact ⟨n + j, _, Nat.add_lt_add_left hj n, .const id, fun z => (inner j (Nat.lt_of_lt_of_le hj hk) z).symm⟩
  obtain ⟨code, easy, eq⟩ := exists_description_of_gates (s := s) (t := t) (N := N) (d := 1) input fun i lo hi => by
    by_cases h : i < n + s
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lo
      obtain ⟨op, a, ha, b, hb, e⟩ := step k (by omega)
      obtain ⟨p, φ, hp, easyφ, ea⟩ := source k (by omega) a ha
      obtain ⟨q, ψ, hq, easyψ, eb⟩ := source k (by omega) b hb
      exact ⟨p, q, _, hp, hq, easyφ.map₂ easyψ fun φ ψ u v => op (φ u) (ψ v), fun z => by
        simp only [inner k (by omega), e, ea, eb]⟩
    · obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      obtain ⟨p, φ, hp, easyφ, e⟩ := source s le_rfl _ (wires (sub (out ⟨⟨o, by omega⟩, ()⟩)))
      exact ⟨p, p, _, by omega, by omega, (easyφ.map fun φ u _ => φ u).mono,
        fun z => (output ⟨o, by omega⟩ z).trans (e z)⟩
  exact ⟨code, easy, fun ρ x => funext fun o => (eq (ρ, x) _).trans (output o _)⟩

end RefutingSat
