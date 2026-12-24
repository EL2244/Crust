import QuantumIdealCipher.Equivalence.Evaluating

/-! # Polynomially many adaptive queries

Query number `i` adds its answer to register number `i`. The queries are made in order, the answers are copied out,
and the queries are made again in the opposite order. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum Complexity Function

section
variable {Y : Type} [AddCommGroup Y] {t : ℕ} (answer : Fin t → (Fin t → Y) → Y)

/-- The registers before number `i`, and zero in place of the others. -/
def initialPart (i : ℕ) (r : Fin t → Y) : Fin t → Y := fun j => if j < i then r j else 0

theorem initialPart_update (r : Fin t → Y) (i : Fin t) (y : Y) : initialPart i (update r i y) = initialPart i r :=
  funext fun _ => ite_congr rfl (fun lt => update_of_ne (Fin.ne_of_lt lt) ..) fun _ => rfl

/-- Query number `i`, which depends on the earlier registers. -/
def askInto (r : Fin t → Y) (i : Fin t) : Fin t → Y := update r i (r i + answer i (initialPart i r))

theorem foldl_askInto_reverse [Module F2 Y] (l : List (Fin t)) (r : Fin t → Y) :
    l.reverse.foldl (askInto answer) (l.foldl (askInto answer) r) = r := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons (l := l), ih]
    simp [askInto, initialPart_update, add_add_cancel_right]

theorem foldl_askInto {values : Fin t → Y} (solves : ∀ i, values i = answer i (initialPart i values)) :
    (List.finRange t).foldl (askInto answer) 0 = values := by
  have partway (k : ℕ) (le : k ≤ t) : ((List.finRange t).take k).foldl (askInto answer) 0 = initialPart k values := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have last : (List.finRange t)[k]? = some ⟨k, le⟩ := by simp [show k < t from le]
      rw [List.take_add_one, List.foldl_append, ih (by omega), last]
      refine update_eq_iff.2 ⟨?_, fun j other => ?_⟩
      · have again : initialPart k (initialPart k values) = initialPart k values :=
          funext fun j => by simp +contextual [initialPart]
        rw [again, ← solves ⟨k, le⟩]
        simp [initialPart]
      · have : j.val ≠ k := Fin.val_ne_of_ne other
        exact if_congr (by omega) rfl rfl
  rw [← List.take_of_length_le (List.length_finRange (n := t)).le, partway t le_rfl]
  exact funext fun j => ite_eq_left j.2

end

namespace IdealModel
variable {A : IdealModel} [∀ n, Coded (A.Point n)] [∀ n, Coded (A.Answer n)] [plain : A.Plain] {Z : ℕ → Type}
  [∀ n, Coded (Z n)] [∀ n, Fintype (Z n)] [∀ n, DecidableEq (Z n)] {t : ℕ → ℕ}
  (point : ∀ n, Z n → Fin (t n) → (Fin (t n) → A.Answer n) → A.Point n)

/-- The queries with the numbers in a list. -/
theorem inPlace_foldl_askInto {l : ∀ n, List (Fin (t n))} (hl : PTime enc l) (ht : PTime enc t) (hZ : Stored enc Z)
    (hpoint : PTime (ext (ext enc fun n => Fin (t n)) fun p => Z p.1 × (Fin (t p.1) → A.Answer p.1))
      fun p => point p.1.1 p.2.1 p.1.2 (initialPart p.1.2 p.2.2)) :
    A.InPlace fun n f (z : Z n × (Fin (t n) → A.Answer n)) =>
      (z.1, (l n).foldl (askInto fun i r => f (point n z.1 i r)) z.2) := by
  have answer := plain.answer.stored
  have add := plain.add
  let step (n) (i : Fin (t n)) (f : A.Point n → A.Answer n) := basisMap fun z : Z n × (Fin (t n) → A.Answer n) =>
    (z.1, askInto (fun i r => f (point n z.1 i r)) z.2 i)
  have each : EfficientOp (ext enc fun n => Fin (t n)) (fun _ f => queryGate f) False (fun p => step p.1 p.2)
      fun _ => 1 :=
    (EfficientOp.ask (plain.point.layout (n := Sigma.fst) (by ptime)) (plain.answer.layout (n := Sigma.fst) (by ptime))
      (by ptime) (fun p (z : Z p.1 × (Fin (t p.1) → A.Answer p.1)) => point p.1 z.1 p.2 (initialPart p.2 z.2))
      hpoint).recoded (i := fun p z => ((z.1, update z.2 p.2 0), z.2 p.2))
      (.of_inverse (fun p z => (z.1.1, update z.1.2 p.2 z.2)) (by simp)) (by ptime)
      fun _ _ _ => by simp [askInto, initialPart_update]
  have all := EfficientOp.loop (O := fun n (f : A.Point n → A.Answer n) => queryGate f) (q := fun _ _ => 1) (U := step)
    (by ptime) hl each
  refine ⟨_, all.congr (fun n f => ?_) fun _ => rfl⟩
  dsimp only
  induction l n with
  | nil => exact basisMap_id
  | cons i l ih => rw [List.foldr_cons, ← ih, basisMap_mul_basisMap]; rfl

/-- Each of the `values` is the answer at a point that is computed from the earlier ones. -/
theorem Evaluates.adaptive [∀ n, Module F2 (A.Answer n)]
    (values : ∀ n, (A.Point n → A.Answer n) → Z n → Fin (t n) → A.Answer n)
    (solves : ∀ n f z i, values n f z i = f (point n z i (initialPart i (values n f z))))
    (ht : PTime enc t := by model_polytime)
    (hZ : Stored enc Z := by model_polytime)
    (hpoint : PTime (ext (ext enc fun n => Fin (t n)) fun p => Z p.1 × (Fin (t p.1) → A.Answer p.1))
      fun p => point p.1.1 p.2.1 p.1.2 (initialPart p.1.2 p.2.2) := by model_polytime) : A.Evaluates values := by
  have add := plain.add
  have answer := plain.answer.stored
  have answers : Stored enc fun n => Fin (t n) → A.Answer n := by ptime
  have ask := inPlace_foldl_askInto point (l := fun n => List.finRange (t n)) (by ptime) ht hZ hpoint
  have copy := Evaluates.pure (A := A) (fun _ => Prod.snd) ((hZ.prod answers).prod answers)
  have erase := inPlace_foldl_askInto point (l := fun n => (List.finRange (t n)).reverse) (by ptime) ht hZ hpoint
  refine ((erase.beside answers).comp (InPlace.comp copy (ask.beside answers))).clean (hZ.prod answers) (by ptime)
    fun n f z => ?_
  dsimp only
  rw [foldl_askInto_reverse, foldl_askInto _ (solves n f z.1)]

end IdealModel
end QuantumIdealCipher
