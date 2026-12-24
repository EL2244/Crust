import EvaluationWithoutOT.Release.Oracle

/-! # An honest exchange of tags gives the right tile -/

noncomputable section
namespace EvaluationWithoutOT.Release
variable {Z : Type} (E : Release Z) {next next' : Word → ℕ} {k K : ℕ} {x : Word → ℕ} {inp : Role → ℕ} {w : Word}
  {j : Role}

/-- The word of length `k` in which each entry is `next` of the entries before it. -/
def grow (next : Word → ℕ) : ℕ → Word
  | 0 => []
  | k + 1 => grow next k ++ [next (grow next k)]

@[simp] theorem length_grow : (grow next k).length = k := by induction k <;> simp [grow, *]

theorem grow_prefix (le : k ≤ K) : grow next k <+: grow next K := by
  induction K, le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (List.prefix_append ..)

theorem take_grow (le : k ≤ K) : (grow next K).take k = grow next k := by
  simpa using (List.prefix_iff_eq_take.1 (grow_prefix (next := next) le)).symm

theorem getD_grow (lt : k < K) : (grow next K).getD k 0 = next (grow next k) := by
  obtain ⟨rest, e⟩ := grow_prefix (next := next) (k := k + 1) lt
  simp [← e, grow]

theorem grow_lt {A : ℕ} (h : ∀ w, next w < A) (k : ℕ) : ∀ m ∈ grow next k, m < A := by
  induction k with
  | zero => simp [grow]
  | succ k ih => exact List.forall_mem_append.2 ⟨ih, by simp [h]⟩

theorem grow_congr (h : ∀ u, u <+: grow next k → next' u = next u) : grow next' k = grow next k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have pre := grow_prefix (next := next) k.le_succ
    rw [grow, grow, ih fun u hu => h u (hu.trans pre), h _ pre]

/-- What a party sends after `w` if it reads the value `v`: first its masked input, and then its tags. -/
def send (input : ℕ) (w : Word) (v : ℕ) : ℕ := (if w.length < 2 then v ^^^ input else v) % 2 ^ E.B

theorem send_lt (input : ℕ) (w : Word) (v : ℕ) : E.send input w v < 2 ^ E.B := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The word that honest parties with the inputs `inp` produce in the session `x`. -/
def exchange (inp : Role → ℕ) (x : Word → ℕ) : Word :=
  grow (fun w => E.send (inp (turn w.length)) w (x w)) (2 * E.n + 2)

theorem complete_exchange (inp : Role → ℕ) (x : Word → ℕ) : E.Complete (E.exchange inp x) :=
  ⟨length_grow, grow_lt (fun _ => E.send_lt ..) _⟩

theorem authentic_exchange (small : ∀ u, x u < 2 ^ E.B) : E.Authentic j (E.exchange inp x) x := by
  refine ⟨E.complete_exchange inp x, fun i pos le => ?_⟩
  have := place_bounds j i
  rw [IsTag, exchange, take_grow (by omega), getD_grow (by omega), send, length_grow, ite_eq_right (by omega),
    Nat.mod_eq_of_lt (small _)]

/-- The first two entries of a word bind the parties to their inputs. -/
theorem report_of_start (small : ∀ u, x u < 2 ^ E.B) (fits : inp j < 2 ^ E.B)
    (start : E.stem E.n w = E.stem E.n (E.exchange inp x)) (authentic : E.Authentic j w x) :
    E.report j w x = some (inp j) := by
  have early : place j 0 < 2 := by have := place_bounds j 0; omega
  simp only [stem, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at start
  have before : w.take (place j 0) = (E.exchange inp x).take (place j 0) := by
    simpa only [List.take_take, Nat.min_eq_left early.le] using congrArg (List.take (place j 0)) start
  have entry : w.getD (place j 0) 0 = (E.exchange inp x).getD (place j 0) 0 := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt early] using
      congrArg (List.getD · (place j 0) 0) start
  rw [report, ite_eq_left authentic, before, entry, exchange, take_grow (by omega), getD_grow (by omega), send, length_grow,
    ite_eq_left early, turn_place, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (small _) fits), Nat.xor_xor_cancel_left]

theorem verdict_exchange (small : ∀ u, x u < 2 ^ E.B) (fits : ∀ j, inp j < 2 ^ E.B) :
    E.verdict (E.report · (E.exchange inp x) x) = .verdict true true (some (E.tile (inp false) (inp true))) := by
  simp only [fun j => E.report_of_start small (fits j) rfl (E.authentic_exchange small)]
  rfl

end EvaluationWithoutOT.Release
