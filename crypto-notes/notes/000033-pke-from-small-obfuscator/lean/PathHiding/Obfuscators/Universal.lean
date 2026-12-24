import PathHiding.Netlists
import PathHiding.Obfuscators.Descriptions

/-!
# Descriptions and circuits are interchangeable (Lemma 7.4)

A description has a circuit of quadratic size, and a circuit has a description. A universal circuit runs any description,
and fixing its first input turns a description into a list of gates.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {ι ι' κ : Type} {l s t N : ℕ}

/-- **Lemma 7.4(a).** There is one gate for each pair of wires. -/
theorem Description.hasCirc_run (c : Description l s) : HasCirc c.run ((l + s + s) ^ 2) := by
  have chain (i : Fin (l + s + s)) (J : List (Fin i)) : HasCirc (fun q : Str l × Str (l + s + s) =>
      J.foldr (fun j v => c (i, j.castLE i.2.le, v, q.2 (j.castLE i.2.le))) 0) J.length := by
    induction J with
    | nil => exact (IsProj.const 0).hasCirc
    | cons j J ih =>
      exact ih.op (fun v b => c (i, j.castLE i.2.le, v, b))
        (((IsProj.apply (j.castLE i.2.le)).comp IsProj.id.snd).hasCirc (s := 0))
  have step (i : Fin (l + s + s)) : HasCirc (fun q : Str l × Str (l + s + s) => c.sweep q.1 q.2 i) (l + s + s) := by
    by_cases h : i.val < l
    · exact ((IsProj.apply (⟨i, h⟩ : Fin l)).comp IsProj.id.fst).hasCirc.congr fun _ => dite_eq_left h
    · exact ((chain i (List.finRange i).reverse).mono (by simp)).congr fun _ => by
        rw [sweep, dite_eq_right h, List.foldr_reverse]
  have wires := HasCirc.rank (v := c.wire) Fin.val step (fun _ x _ _ => c.sweep_congr x) fun x i => (c.sweep_wire x i).symm
  exact ((IsProj.pi fun o => IsProj.apply (Fin.natAdd (l + s) o)).comp_circ wires).mono (by simp [sq])

/-- Every function with a circuit of `s` gates has a description. -/
theorem Description.exists_of_hasCirc (hl : 0 < l) {f : Str l → Str s} (h : HasCirc f s) :
    ∃ c : Description l s, c.run = f := by
  have reorder : IsProj (Padding.read : Str s → Str s) := .pi fun i => by
    unfold Padding.read
    by_cases h : Padding.position i < s
    · simp only [dite_eq_left h]
      exact IsProj.apply _
    · simp only [dite_eq_right h]
      exact IsProj.const _
  obtain ⟨C, run⟩ := hasCirc_iff_gates.1 (reorder.comp_circ h)
  let C' : Netlist (Fin 0 ⊕ Fin l) (Fin s) := ⟨s, C.rename (fun i => .inr i.1) fun k => ⟨k, ()⟩⟩
  refine ⟨ofCircuit s C' 0, funext fun x => ?_⟩
  have outputs : C'.run (Sum.elim 0 x) = Padding.read (f x) :=
    (C.run_rename _ _ _).trans (funext fun k => congrFun (run x) ⟨k, ()⟩)
  have inverse : Function.LeftInverse Padding.read (Padding.write (ι := Fin s) s) := Padding.read_write (by simp)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 inverse.injective (f x)
  rw [run_ofCircuit hl (by simp [C']), outputs, ← hy, inverse y]

/-! ## Changing the inputs and the size of a circuit -/

/-- The wire `v` after each input has become an input or a constant. -/
def rewired (π : ι → ι' ⊕ F2) (v : ι ⊕ F2 ⊕ Fin t) : ι' ⊕ F2 ⊕ Fin t :=
  v.elim (fun i => (π i).elim (fun j => .inl j) fun c => .inr (.inl c)) fun v => .inr v

/-- The circuit `C`, in which the input `i` is replaced by the input or constant `π i`. -/
def rewire (π : ι → ι' ⊕ F2) (C : Gates ι κ t) : Gates ι' κ t :=
  ⟨C.op, fun g => rewired π (C.left g), fun g => rewired π (C.right g), fun k => rewired π (C.out k)⟩

theorem run_rewire (π : ι → ι' ⊕ F2) (C : Gates ι κ t) (x : ι' → F2) :
    (rewire π C).run x = C.run fun i => (π i).elim x id := by
  have wire (w : Str t) (v : ι ⊕ F2 ⊕ Fin t) :
      (rewired π v).elim x (Sum.elim id w) = v.elim (fun i => (π i).elim x id) (Sum.elim id w) := by
    rcases v with i | v
    · simp only [rewired, Sum.elim_inl]
      cases π i <;> rfl
    · rfl
  have value : (rewire π C).value x = C.value fun i => (π i).elim x id := Gates.value_unique _ _ fun g =>
    (C.value_eq _ g).trans (congrArg₂ (C.op g) (wire _ _).symm (wire _ _).symm)
  funext k
  rw [Gates.run_apply, Gates.run_apply, value]
  exact wire _ _

section
variable [Coded ι] [Finite ι] [Coded κ] [Finite κ]

/-- The circuit `C` with the same inputs, padded to `N` gates and `N` outputs. -/
def padGates (N : ℕ) (C : Gates ι κ t) : Gates ι (Fin N) N :=
  rewire (fun i : Fin N => ((allOf ι)[i.val]?).elim (.inr 0) fun j => .inl j) (Padding.circuit N C)

theorem run_padGates (inputs : Nat.card ι ≤ N) (gates : t ≤ N) (C : Gates ι κ t) (x : ι → F2) :
    (padGates N C).run x = Padding.write N (C.run x) := by
  rw [padGates, run_rewire]
  refine (congrArg _ (funext fun i => ?_)).trans
    ((Padding.run_circuit gates C (Padding.write N x)).trans (by rw [Padding.read_write inputs]))
  rw [Padding.write]
  cases (allOf ι)[i.val]? <;> rfl

end

section
variable {α : Type} {e : α → Tree} {ι ι' κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (ι' a)]
  [∀ a, Coded (κ a)] [∀ a, Finite (κ a)] {t N : α → ℕ} {C : ∀ a, Gates (ι a) (κ a) (t a)}

@[ptime] theorem ptime_rewire {π : ∀ a, ι a → ι' a ⊕ F2} (hπ : PTime e π) (hC : PTime e C) :
    PTime e fun a => rewire (π a) (C a) := by
  have gates := (ptime_op hC).listed
  have outputs := (ptime_outWire hC).listed
  have wires : PTime (ext e fun a => ι a ⊕ F2 ⊕ Fin (t a)) fun p => rewired (π p.1) p.2 := by
    unfold rewired
    ptime
  unfold rewire
  ptime

@[ptime] theorem ptime_padGates (hι : Listed e ι) (hN : PTime e N) (hC : PTime e C) :
    PTime e fun a => padGates (N a) (C a) :=
  ptime_rewire (by ptime) (Padding.ptime_circuit hι (ptime_outWire hC).listed (.of_listed_fin (ptime_op hC).listed) hN hC)

end

/-! ## The universal circuit -/

/-- A polynomial in the code of a pair of numbers is at most a power of their sum. -/
theorem exists_le_pow_of_pbound {w : ℕ × ℕ → ℕ} (h : PBound enc w) : ∃ c, ∀ l s, w (l, s) ≤ (l + s + 2) ^ c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨2 * c, fun l s => (hc (l, s)).trans ?_⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left (show (enc l).size + (enc s).size + 1 + 1 ≤ _ from ?_) c
  rw [size_enc_nat, size_enc_nat, sq, mul_add]
  omega

/-- For `a = (l, s)`, a circuit that runs any description is written in polynomial time. -/
theorem exists_universal : ∃ U : ∀ a : ℕ × ℕ, Netlist (Position a.1 a.2 ⊕ Fin a.1) (Fin a.2),
    PTime enc U ∧ ∀ a c x, (U a).run (Sum.elim c x) = Description.run c x := by
  have hl : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  obtain ⟨U, hU, run⟩ := exists_netlist (e := enc) (fun (a : ℕ × ℕ) (z : Position a.1 a.2 ⊕ Fin a.1 → F2) =>
    Description.run (fun p => z (.inl p)) fun i => z (.inr i)) (by ptime) (by ptime) (by ptime)
  exact ⟨U, hU, fun a c x => congrFun (run a) _⟩

/-- A description is turned in polynomial time into a circuit with `n` gates and `n` outputs, for a polynomial `n`. -/
theorem Description.exists_gates :
    ∃ (n : ℕ × ℕ → ℕ) (C : ∀ a, Description a.1 a.2 → Gates (Fin a.1) (Fin (n a)) (n a)), PTime enc n ∧
      PTime (ext enc fun a : ℕ × ℕ => Description a.1 a.2) (fun p => C p.1 p.2) ∧ (∀ a, a.2 ≤ n a) ∧
      ∀ a c x, (C a c).run x = Padding.write (n a) (Description.run c x) := by
  obtain ⟨U, hU, run⟩ := exists_universal
  have hl : PTime enc fun a : ℕ × ℕ => a.1 := PTime.self.fst
  have hs : PTime enc fun a : ℕ × ℕ => a.2 := PTime.self.snd
  have size : PTime enc fun a => (U a).1 := PTree.fst hU
  have gates : PTime enc fun a => (U a).2 := PTree.snd hU
  refine ⟨fun a => a.1 + (U a).1 + a.2,
    fun a c => padGates _ (rewire (fun v => v.elim (fun p => .inr (c p)) fun i => .inl i) (U a).2),
    by ptime, by ptime, fun _ => Nat.le_add_left .., fun a c x => ?_⟩
  rw [run_padGates (by simp; omega) (by dsimp only; omega), run_rewire, ← run]
  exact congrArg _ (congrArg _ (funext fun v => by cases v <;> rfl))

end PathHiding
