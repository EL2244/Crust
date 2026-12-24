import WalkingOut.Oracle.Construction.Joined

/-!
# Elementary gates and composite queries simulate each other (Section 10.3)

A circuit of size `n` makes at most `n` composite queries, with cut-off `log n`. Conversely, a composite query with
cut-off `θ` is made of few gates of length about `2^θ`.
-/

noncomputable section
namespace WalkingOut.Oracle.Forests
open Complexity Cryptography Forest Function Shape
variable (F : Forests) {α β X Q R : Type} [Bits α] {m n : ℕ}

/-! ## From circuits to composite queries -/

/-- To run a circuit of size `n`, it is enough to answer the gates of at most `n` bits in the visible forests. The
helper function counts as local computation. -/
theorem byQueries_eval {O : X → Q → R} {T : Q → Prop} (forests : X → F.Config) (H : BitList → F2)
    (gates : ∀ ℓ (g : (F.shape ℓ).Gate), (F.shape ℓ).s ≤ n → g.word.length ≤ n →
      ByQueries O T 1 fun x => g.value (forests x ℓ))
    (C : Description α m n) (a : α) : ByQueries O T n fun x => C.eval (F.onStrings (forests x) H) a := by
  refine (((C.byQueries a).comp fun x => F.onStrings (forests x) H).trans (M := 1) ?_).mono (mul_one n).le
  rintro (_ | ⟨first, u⟩) short
  · exact .const 0
  obtain rfl | rfl := F2.eq_zero_or_one first
  · exact .const (H u)
  obtain junk | ⟨ℓ, g, visible, fits, value⟩ := F.elementary_cases (Nat.le_of_succ_le short)
  · exact (ByQueries.const 0).congr fun _ => junk _
  · exact (gates ℓ g visible fits).congr fun _ => value _

/-- **A circuit of size `n` makes at most `n` composite queries,** to the visible forests and with cut-off `log n`. -/
theorem gates_to_queries (Θ : ℕ) (H : BitList → F2) (C : Description α m n) (a : α) :
    ByQueries (fun x => answer (F.join n Θ x)) (CutOff (Nat.log 2 n)) n fun x => C.eval (F.onStrings x H) a :=
  F.byQueries_eval id H (fun ℓ g visible fits => ((g.byQueries fits).comp fun x : F.Config => x ℓ).trans (M := 1)
    fun _ low => (byQueries_component (i := (⟨ℓ, mem_visible.2 visible⟩ : F.visible n)) low).comp (F.join n Θ)) C a

/-- If all forests but the one of length `ℓ` are given, the circuit makes composite queries only to that one. -/
theorem gates_to_queries_at (ℓ : ℕ) (others : F.Config) (H : BitList → F2) (C : Description α m n) (a : α) :
    ByQueries answer (CutOff (Nat.log 2 n)) n
      fun x : (F.shape ℓ).forest.Config => C.eval (F.onStrings (update others ℓ x) H) a := by
  refine F.byQueries_eval (update others ℓ) H (fun ℓ' g _ fits => ?_) C a
  obtain rfl | ne := eq_or_ne ℓ' ℓ
  · simpa only [update_self] using g.byQueries fits
  · simpa only [update_of_ne ne] using ByQueries.const _

/-- A circuit of size `n` does not reach the forests of lengths above `n`. -/
theorem eval_congr {x y : F.Config} (same : ∀ ℓ < n + 1, x ℓ = y ℓ) (H : BitList → F2) (C : Description α m n) :
    C.eval (F.onStrings x H) = C.eval (F.onStrings y H) := by
  have joined : F.join n 0 x = F.join n 0 y :=
    funext fun j => congrFun (same _ (Nat.lt_succ_of_le ((F.le_s _).trans (mem_visible.1 j.1.1.2)))) _
  exact funext fun a => (F.gates_to_queries 0 H C a).eq_of_agree fun _ _ => by rw [joined]

/-- Nor does it reach the values of the helper function on longer strings. -/
theorem eval_trunc (x : F.Config) (H : BitList → F2) (C : Description α m n) :
    C.eval (F.onStrings x (trunc n H)) = C.eval (F.onStrings x H) :=
  funext fun a => (C.byQueries a).eq_of_agree fun
    | [], _ => rfl
    | _ :: _, short => by simp [onStrings, withHelper, trunc, Nat.le_of_succ_le short]

/-! ## From composite queries to gates -/

/-- A gate can be asked by a string of any sufficient length. -/
theorem byQueries_gate {ℓ L : ℕ} (g : (F.shape ℓ).Gate) (fits : (F.word g).length ≤ L) :
    ByQueries F.elementary (·.length = L) 1 fun x => g.value (x ℓ) :=
  (ByQueries.query (q := F.word g ++ List.replicate (L - (F.word g).length) 0) (by simp [fits])).congr
    fun x => (F.elementary_word_append x g _).symm

/-- A Child query takes one gate for each bit of the child. -/
theorem byQueries_child {Θ L : ℕ} (c : (F.joined n Θ).Cell) (long : 4 * n ≤ L) :
    ByQueries F.elementary (·.length = L) n fun x => answer (F.join n Θ x) (.inl c) := by
  obtain ⟨ℓ, c⟩ := c
  have visible := mem_visible.1 ℓ.2
  have bits := ByQueries.pi fun i => F.byQueries_gate (L := L) (.childBit c i) (by linarith [F.length_childBit_le c i])
  let reply (y : Str (F.shape ℓ).s) : (F.joined n Θ).Answer := (⟨ℓ, c.1.succ, .inr y⟩, fun _ => False)
  exact (bits.map reply).mono (by omega)

/-- A Height query takes one gate for each height up to its cut-off. -/
theorem byQueries_height {Θ L θ : ℕ} (h : (F.joined n Θ).Label) (long : 4 * n + 2 ^ θ ≤ L) :
    ByQueries F.elementary (·.length = L) (θ + 1) fun x => answer (F.join n Θ x) (.inr (h, θ)) := by
  obtain ⟨ℓ, h⟩ := h
  have tests := ByQueries.pi fun t : Fin (θ + 1) => F.byQueries_gate (L := L) (.heightLe h t) <| by
    linarith [F.length_heightLe_le h t, mem_visible.1 ℓ.2, Nat.pow_le_pow_right two_pos t.is_le, n.zero_le]
  let reply (y : Str (θ + 1)) : (F.joined n Θ).Answer := (⟨ℓ, h⟩, fun t => ∃ lt : t < θ + 1, y ⟨t, lt⟩ = 1)
  refine ((tests.map reply).mono (by omega)).congr fun x => ?_
  simp [reply, answer, answerWith, heightLe_component, Gate.value, show component (F.join n Θ x) ℓ = x ℓ from rfl]

/-- **A composite query with cut-off `θ` takes at most `n + θ + 1` gates,** of any one length `L ≥ 4n + 2^θ`. -/
theorem queries_to_gates [Nonempty β] {Θ N θ L : ℕ} {f : F.Config → β}
    (queries : ByQueries (fun x => answer (F.join n Θ x)) (CutOff θ) N f) (long : 4 * n + 2 ^ θ ≤ L) :
    ByQueries F.elementary (·.length = L) (N * (n + θ + 1)) f := by
  refine queries.trans ?_
  rintro (c | ⟨h, t⟩) low
  · exact (F.byQueries_child c (le_of_add_le_left long)).mono (by omega)
  · replace low : t ≤ θ := low
    exact (F.byQueries_height h (by linarith [Nat.pow_le_pow_right two_pos low])).mono (by omega)

end WalkingOut.Oracle.Forests
