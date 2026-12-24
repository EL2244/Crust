import Standards.Pseudocode.Lemmas

/-! Their loops over ranges as loops over the library's lists, and the passes of their `while` loops. -/
namespace Agree
open Standards

section
variable {m : Type → Type} [Monad m] {β : Type}

theorem range'_eq (a n s : Nat) (e) (he : ∀ i, a + s * i < e ↔ i < n) {μ I h} :
    List.range' a n s = loop a (· < e) (· + s) μ I h := by
  induction n generalizing a with
  | zero => rw [loop, dif_no (by simpa using he 0)]; rfl
  | succ n ih =>
    rw [loop, dif_yes (by simpa using he 0), List.range'_succ, ih _ fun i => by have := he (i + 1); grind]

theorem range_eq_loop (r : Std.Legacy.Range) {μ I h} :
    List.range' r.start r.size r.step = loop r.start (· < r.stop) (· + r.step) μ I h :=
  range'_eq _ _ _ _ fun i => by
    have := r.step_pos
    rw [Std.Legacy.Range.size, Nat.lt_iff_add_one_le (m := i), Nat.le_div_iff_mul_le this, Nat.succ_mul, Nat.mul_comm i]
    omega

/-- A range with any step. -/
theorem forIn'_loop (r : Std.Legacy.Range) {μ I h} (init : β) (f : (i : Nat) → i ∈ r → β → m (ForInStep β)) :
    forIn' r init f = forIn' (loop r.start (· < r.stop) (· + r.step) μ I h) init
      fun i hi => f i (Std.Legacy.Range.mem_of_mem_range' (range_eq_loop r ▸ hi)) :=
  (Std.Legacy.Range.forIn'_eq_forIn'_range' ..).trans (List.forIn'_congr (range_eq_loop r) rfl fun _ _ _ => rfl)

theorem forIn'_map {ι : Type} {l : List Nat} (l' : List ι) (e : ι → Nat) (h : l = l'.map e) (init : β)
    (f : (i : Nat) → i ∈ l → β → m (ForInStep β)) (g) (hg : ∀ i h, f (e i) h = g i) :
    forIn' l init f = forIn l' init g := by
  subst h
  induction l' generalizing init with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.forIn'_cons, List.forIn_cons, hg]
    exact bind_congr fun | .done _ => rfl | .yield _ => ih _ _ fun _ _ => hg ..

theorem forIn'_between {a e : Nat} (b : Nat) (h : e = b + 1) (init : β)
    (f : (i : Nat) → i ∈ [a:e] → β → m (ForInStep β)) :
    forIn' [a:e] init f = forIn (between a b) init
      fun i => f i.val ⟨i.2.1, h ▸ Nat.lt_succ_of_le i.2.2, Nat.mod_one _⟩ :=
  (Std.Legacy.Range.forIn'_eq_forIn'_range' ..).trans (forIn'_map _ Subtype.val
    (List.ext_getElem (by simp [between, Std.Legacy.Range.size, h]) (by simp [between])) _ _ _ fun _ _ => rfl)

theorem forIn'_finRange (n : Nat) (init : β) (f : (i : Nat) → i ∈ [0:n] → β → m (ForInStep β)) :
    forIn' [0:n] init f = forIn (List.finRange n) init fun i => f i.val ⟨Nat.zero_le _, i.isLt, Nat.mod_one _⟩ :=
  (Std.Legacy.Range.forIn'_eq_forIn'_range' ..).trans (forIn'_map _ Fin.val
    (List.ext_getElem (by simp [Std.Legacy.Range.size]) (by simp)) _ _ _ fun _ _ => rfl)

theorem forIn_finRange (n : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [0:n] init f = forIn (List.finRange n) init fun i => f i.val := forIn'_finRange n init fun i _ => f i
end

variable {α σ τ ι : Type} {n : Nat}

/-- A loop that writes each entry once. -/
theorem foldl_set (g : Fin n → α → α) (s : Vector α n) :
    (List.finRange n).foldl (fun v i => v.set i (g i v[i])) s = .ofFn fun i => g i s[i] := by
  have := foldl_finRange (fun t v => ∀ j (h : j < n), v[j] = if j < t then g ⟨j, h⟩ s[j] else s[j])
    (f := fun (v : Vector α n) (i : Fin n) => v.set i (g i v[i])) (s := s) (by simp) fun i v h j hj => by grind
  ext1 j hj; simpa [hj] using this j hj

/-- Their loop follows one of ours whose passes may not end, along a relation between the states. -/
theorem forIn_follows (R : τ → σ → Prop) (l : List ι) {f : ι → τ → Id (ForInStep τ)}
    {g : ι → σ → IfEnds (ForInStep σ)} {t s r} (h : forIn l s g = some r) (start : R t s)
    (step : ∀ i t s x, R t s → g i s = some x → ∃ t' s', f i t = pure (.yield t') ∧ x = .yield s' ∧ R t' s') :
    R (forIn l t f).run r := by
  induction l generalizing t s with
  | nil => exact Option.some.inj h ▸ start
  | cons i l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t', s', e', rfl, start⟩ := step i t s x start e
    rw [List.forIn_cons, e']; exact ih h start

/-- A pass of a `while` loop. -/
theorem while_yield {F : Unit → σ → Id (ForInStep σ)} {s s'} (h : F () s = pure (.yield s')) :
    forIn Lean.Loop.mk s F = forIn Lean.Loop.mk s' F := by
  show Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail, h]; rfl

/-- The end of a `while` loop. -/
theorem while_done {F : Unit → σ → Id (ForInStep σ)} {s s'} (h : F () s = pure (.done s')) :
    forIn Lean.Loop.mk s F = pure s' := by
  show Lean.Loop.forIn _ _ _ = _
  rw [Lean.Loop.forIn_eq_of_monadTail, h]; rfl

end Agree
