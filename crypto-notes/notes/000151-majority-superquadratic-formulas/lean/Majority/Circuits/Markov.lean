import Majority.Definitions.Circuits
import Majority.Background.MonotoneSize
import Shared.Complexity.Boolean.Compose

/-!
# Markov's circuits with log (n + 1) NOT gates

Each NOT gate negates one binary digit of the number of ones, from the highest to the lowest. The next digit is a
monotone function of the input and of the negated digits before it. Given all the negated digits, so is every function.
-/

namespace Majority
open Complexity Finset

variable {ι κ : Type}

/-- A formula is a circuit, if the gates include AND, OR and whatever negations it needs. -/
theorem exists_inSize {B : GateSet} (andOr : ∀ g, GateSet.monotone g → B g) (F : DeMorganFormula ι)
    (nots : F.IsMonotone ∨ B notGate) : ∃ size, InSize B F.eval size := by
  have apply {g : Gate} (hg : B g) (args : Fin g.arity → BoolFn ι) (h : ∀ a, ∃ s, InSize B (args a) s) {f : BoolFn ι}
      (eq : ∀ x, f x = g.fn (args · x)) : ∃ s, InSize B f s := by
    choose s hs using h
    exact ⟨_, ((InSizeDepth.gate hg).size.comp (MapInSize.pi (F := fun x a => args a x)
      fun a => (hs a).mono (le_sup (mem_univ a)))).congr eq⟩
  induction F with
  | const b => exact ⟨0, .const b⟩
  | lit i b =>
    cases b
    · exact apply (nots.resolve_left Bool.false_ne_true) (fun _ x => x i) (fun _ => ⟨0, .input i⟩) fun x => beq_false (x i)
    · exact ⟨0, (InSize.input i).congr fun x => beq_true (x i)⟩
  | and F G hF hG =>
    exact apply (andOr _ (.inl rfl)) ![F.eval, G.eval]
      (Fin.forall_fin_two.2 ⟨hF (nots.imp_left And.left), hG (nots.imp_left And.right)⟩)
      fun x => show (F.eval x && G.eval x) = decide (∀ a : Fin 2, ![F.eval, G.eval] a x = true) by simp [Fin.forall_fin_two]
  | or F G hF hG =>
    exact apply (andOr _ (.inr rfl)) ![F.eval, G.eval]
      (Fin.forall_fin_two.2 ⟨hF (nots.imp_left And.left), hG (nots.imp_left And.right)⟩)
      fun x => show (F.eval x || G.eval x) = decide (∃ a : Fin 2, ![F.eval, G.eval] a x = true) by simp [Fin.exists_fin_two]

namespace Markov

/-- One more NOT gate, applied to a monotone circuit `H`, supplies an input of the circuit `D`. -/
theorem exists_plugged (H : Circuit ι Unit) (D : Circuit (Option ι) κ) (hH : H.Over .monotone) (hD : D.Over andOrNot) :
    ∃ C : Circuit ι κ, C.Over andOrNot ∧ negations C ≤ negations D + 1 ∧
      ∀ x, C.eval x = D.eval fun i => i.elim (!H.eval x ()) x := by
  let V := Fin H.size ⊕ Option (Fin D.size)
  let early : Source ι H.size → ι ⊕ Bool ⊕ V
    | .input i => .inl i | .const b => .inr (.inl b) | .gate j => .inr (.inr (.inl j))
  let late : Source (Option ι) D.size → ι ⊕ Bool ⊕ V
    | .input (some i) => .inl i | .input none => .inr (.inr (.inr none)) | .const b => .inr (.inl b)
    | .gate j => .inr (.inr (.inr (some j)))
  let gate : V → Gate | .inl j => H.gate j | .inr none => notGate | .inr (some j) => D.gate j
  let arg : ∀ v, Fin (gate v).arity → ι ⊕ Bool ⊕ V
    | .inl j, a => early (H.arg j a) | .inr none, _ => early (H.out ()) | .inr (some j), a => late (D.arg j a)
  let level : V → ℕ | .inl j => j | .inr none => H.size | .inr (some j) => H.size + 1 + j
  let input (x : ι → Bool) (i : Option ι) : Bool := i.elim (!H.eval x ()) x
  let val (x : ι → Bool) : V → Bool
    | .inl j => H.value x j | .inr none => !H.eval x () | .inr (some j) => D.value (input x) j
  have read_early (x w) : (early w).elim x (Sum.elim id (val x)) = H.wire x w := by rcases w with _ | _ | _ <;> rfl
  have read_late (x w) : (late w).elim x (Sum.elim id (val x)) = D.wire (input x) w := by
    rcases w with (_ | _) | _ | _ <;> rfl
  obtain ⟨C, e, -, same, -, -, eval⟩ := Circuit.exists_of_graph gate arg (fun k => late (D.out k)) level
    (by
      rintro (j | _ | j) a u h
      · have := H.acyclic j a
        rcases e : H.arg j a with _ | _ | i <;> simp only [arg, e, early] at h <;> cases h
        exact this i e
      · rcases e : H.out () with _ | _ | i <;> simp only [arg, e, early] at h <;> cases h
        exact i.2
      · have := D.acyclic j a
        rcases e : D.arg j a with (_ | _) | _ | i <;> simp only [arg, e, late] at h <;> cases h
        · exact Nat.lt_add_right _ (Nat.lt_succ_self _)
        · exact Nat.add_lt_add_left (this i e) _)
    val (by
      rintro x (j | _ | j)
      · exact (H.value_eq x j).trans (congrArg _ (funext fun a => (read_early x _).symm))
      · exact congrArg (!·) ((H.eval_eq x ()).trans (read_early x _).symm)
      · exact (D.value_eq _ j).trans (congrArg _ (funext fun a => (read_late x _).symm)))
  refine ⟨C, fun j => ?_, ?_, fun x => funext fun k => by rw [eval, D.eval_eq]; exact read_late x _⟩
  · rw [same]
    rcases e j with j | _ | j
    exacts [.inl (hH j), .inr rfl, hD j]
  · let place : Option {j // D.gate j = notGate} → Fin C.size := fun o => e.symm (.inr (o.map Subtype.val))
    rw [negations, negations, ← Finite.card_option]
    refine Nat.card_le_card_of_surjective (fun o => ⟨place o, ?_⟩) fun ⟨j, hj⟩ => ?_
    · rw [same, Equiv.apply_symm_apply]
      rcases o with _ | o
      exacts [rfl, o.2]
    · obtain ⟨v, rfl⟩ := e.symm.surjective j
      rw [same, Equiv.apply_symm_apply] at hj
      rcases v with j | _ | j
      · rcases hH j with h | h <;> cases congrArg Gate.arity (h.symm.trans hj)
      exacts [⟨none, rfl⟩, ⟨some ⟨j, hj⟩, rfl⟩]

variable [Fintype κ]

/-- A map that is monotone on a set of inputs has a monotone circuit that is right on that set. -/
theorem exists_monotone [Fintype ι] {P : (ι → Bool) → Prop} {F : (ι → Bool) → κ → Bool}
    (mono : ∀ x y, P x → P y → x ≤ y → F x ≤ F y) : ∃ C : Circuit ι κ, C.Over .monotone ∧ ∀ x, P x → C.eval x = F x := by
  classical
  let G (y : ι → Bool) (k : κ) : Bool := ∃ x, P x ∧ x ≤ y ∧ F x k
  have one (k : κ) : ∃ s, InSize .monotone (G · k) s := by
    obtain ⟨E, monotone, computes⟩ := exists_monotoneFormula (f := (G · k)) fun y z le =>
      Bool.le_iff_imp.2 fun h => let ⟨x, hx, below, value⟩ := of_decide_eq_true h; decide_eq_true ⟨x, hx, below.trans le, value⟩
    exact computes ▸ exists_inSize (fun _ => id) E (.inl monotone)
  choose s hs using one
  obtain ⟨C, basis, -, eval⟩ := MapInSize.pi (F := G) fun k => (hs k).mono (le_sup (mem_univ k))
  refine ⟨C, basis, fun y hy => funext fun k => ?_⟩
  rw [eval, Bool.eq_iff_iff, decide_eq_true_iff]
  exact ⟨fun ⟨x, hx, le, value⟩ => Bool.le_iff_imp.1 (mono x y hx hy le k) value, fun value => ⟨y, hy, le_rfl, value⟩⟩

/-- Suppose that, on a set of inputs, the number `a` has m digits and grows with the input, and that `F` can fall
only where `a` grows. Then m NOT gates suffice. -/
theorem exists_circuit (m : ℕ) : ∀ {ι : Type} [Fintype ι] {P : (ι → Bool) → Prop} {a : (ι → Bool) → ℕ}
    {F : (ι → Bool) → κ → Bool}, (∀ x, a x < 2 ^ m) → (∀ x y, P x → P y → x ≤ y → a x ≤ a y) →
    (∀ x y, P x → P y → x ≤ y → a x = a y → F x ≤ F y) →
    ∃ C : Circuit ι κ, C.Over andOrNot ∧ negations C ≤ m ∧ ∀ x, P x → C.eval x = F x := by
  induction m with
  | zero =>
    intro ι _ P a F short _ falls
    obtain ⟨C, basis, eval⟩ := exists_monotone fun x y hx hy le =>
      falls x y hx hy le (by have := short x; have := short y; omega)
    refine ⟨C, fun j => .inl (basis j), (Nat.card_eq_zero.2 (.inl ⟨fun ⟨j, hj⟩ => ?_⟩)).le, eval⟩
    rcases basis j with h | h <;> cases congrArg Gate.arity (h.symm.trans hj)
  | succ m ih =>
    intro ι _ P a F short grows falls
    obtain ⟨H, hH, top⟩ := exists_monotone (P := P) (F := fun x (_ : Unit) => decide (2 ^ m ≤ a x)) fun x y hx hy le _ =>
      Bool.le_iff_imp.2 fun h => decide_eq_true ((of_decide_eq_true h).trans (grows x y hx hy le))
    let Q (x : Option ι → Bool) : Prop := P (x ∘ some) ∧ x none = decide (a (x ∘ some) < 2 ^ m)
    let rest (x : Option ι → Bool) : ℕ := if a (x ∘ some) < 2 ^ m then a (x ∘ some) else a (x ∘ some) - 2 ^ m
    have digit (x y) (hx : Q x) (hy : Q y) (le : x ≤ y) :
        a (x ∘ some) ≤ a (y ∘ some) ∧ (a (x ∘ some) < 2 ^ m → a (y ∘ some) < 2 ^ m) :=
      ⟨grows _ _ hx.1 hy.1 fun i => le _, by simpa [hx.2, hy.2, Bool.le_iff_imp] using le none⟩
    obtain ⟨D, hD, count, eval⟩ := ih (P := Q) (a := rest) (F := fun x => F (x ∘ some))
      (fun x => by have := short (x ∘ some); simp only [rest]; split_ifs <;> omega)
      (fun x y hx hy le => by have := digit x y hx hy le; simp only [rest]; split_ifs <;> omega)
      fun x y hx hy le same => falls _ _ hx.1 hy.1 (fun i => le _) (by
        have := digit x y hx hy le
        simp only [rest] at same
        split_ifs at same <;> omega)
    obtain ⟨C, basis, more, plugged⟩ := exists_plugged H D hH hD
    refine ⟨C, basis, by omega, fun x hx => (plugged x).trans (eval _ ⟨hx, ?_⟩)⟩
    change (!H.eval x ()) = decide (a x < 2 ^ m)
    simp only [top x hx, ← decide_not, not_le]

end Markov

/-- **Markov's upper bound.** Without a bound on the size, ⌈log (n + 1)⌉ NOT gates suffice for every map. -/
theorem exists_circuit_with_few_negations [Fintype κ] {n : ℕ} (F : (Fin n → Bool) → κ → Bool) :
    ∃ C : Circuit (Fin n) κ, C.Over andOrNot ∧ negations C ≤ Nat.clog 2 (n + 1) ∧ C.eval = F := by
  have subset {x y : Fin n → Bool} (le : x ≤ y) : ({i | x i} : Finset _) ⊆ ({i | y i} : Finset _) := fun i hi => by
    simpa using Bool.le_iff_imp.1 (le i) (by simpa using hi)
  obtain ⟨C, basis, count, eval⟩ := Markov.exists_circuit (Nat.clog 2 (n + 1)) (P := fun _ => True) (a := ones) (F := F)
    (fun x => (Nat.lt_succ_of_le (hammingNorm_le_card_fintype.trans (Fintype.card_fin n).le)).trans_le
      (Nat.le_pow_clog one_lt_two _))
    (fun x y _ _ le => by simpa only [ones_eq_card] using card_le_card (subset le))
    fun x y _ _ le same => by
      have equal := eq_of_subset_of_card_le (subset le) (by simpa only [ones_eq_card] using same.ge)
      obtain rfl : x = y := funext fun i => Bool.eq_iff_iff.2 (by simpa using Finset.ext_iff.1 equal i)
      exact le_rfl
  exact ⟨C, basis, count, funext fun x => eval x trivial⟩

end Majority
