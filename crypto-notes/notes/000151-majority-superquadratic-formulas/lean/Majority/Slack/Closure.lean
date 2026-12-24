import Majority.Slack.Clean

/-!
# A clean gate does not leave 𝒦

Lemma 10.9. Six of the eight forms have peaks. If f is one of them, then g is forced to be 1 on so many fibres of f's
blocks that g is a function of those blocks too. What is left is a question about sets of at most eight fibres. We list
the fibres and the possible results for each form, as the paper does, and the kernel checks the list.
-/

namespace Majority.Slack
open Complexity

variable {k : ℕ} {φ : BoolFn (Fin k)}

/-- The fibre `v` is joined to a peak of `φ` by at most `n` sensitive edges. -/
def forced (φ : BoolFn (Fin k)) : (n : ℕ) → (v : Fin k → Bool) → Bool
  | 0, v => ∃ i j, Peak φ i j v
  | n + 1, v => forced φ n v ∨ ∃ j, φ (flipAt j v) ≠ φ v ∧ forced φ n (flipAt j v)

/-- Through every point of `T` there is a plane that meets `T` nowhere else. -/
def Thin (T : List (Fin k → Bool)) : Prop := ∀ t ∈ T, ∃ u, u ∉ T ∧ ∃ v, v ∉ T ∧ t + u + v ∉ T

/-- The case of the form `φ`. All fibres outside the thin set `T` are forced. And if a nonempty set `Z ⊆ T` could be the
set of zeros of g, in view of fact (A) and Lemma 10.8(b), then removing it from `φ` gives one of the `results`. -/
def Case (φ : BoolFn (Fin k)) (T : List (Fin k → Bool)) (results : List (BoolFn (Fin k))) : Prop :=
  (∀ v, v ∉ T → forced φ 2 v) ∧ Thin T ∧
  ∀ Z ∈ T.sublists, (∀ z ∈ Z, ∀ j, φ (flipAt j z) ≠ φ z → flipAt j z ∈ Z) → TwoPivotal (fun v => v ∉ Z) →
    Z.isEmpty ∨ ∃ r ∈ results, ∀ v, (φ v && v ∉ Z) = r v

/-- The case of `φ` has only simple results. -/
def Settled (φ : BoolFn (Fin k)) : Prop := ∃ T results, Case φ T results ∧ ∀ r ∈ results, Simple r

/-! ## From the cube to the fibres -/

section
variable {ι : Type} [DecidableEq ι] {π : (ι → Bool) → Fin k → Bool} {g : BoolFn ι}

/-- Facts (A) and (B): `g` is 1 on the forced fibres. -/
theorem Clean.of_forced (clean : Clean (fun x => φ (π x)) g) (full : ∀ j, ∃ i, InBlock π i j) {n : ℕ} {x : ι → Bool}
    (h : forced φ n (π x)) : g x = true := by
  choose r hr using full
  induction n generalizing x with
  | zero =>
    obtain ⟨i, j, peak⟩ := of_decide_eq_true h
    exact clean.peak (i := r i) (j := r j) (by simpa only [Peak, hr _ _] using peak)
  | succ n ih =>
    obtain h | ⟨j, sensitive, h⟩ := of_decide_eq_true h
    · exact ih h
    · rw [← hr j x] at sensitive h
      exact (clean.edge sensitive).symm.trans (ih h)

theorem TwoPivotal.of_comp (h : TwoPivotal fun x => φ (π x)) (full : ∀ j, ∃ i, InBlock π i j) : TwoPivotal φ := by
  have onto := surjective_of_inBlock full
  choose r hr using full
  simp only [TwoPivotal, onto.forall, ← hr _ _]
  exact fun x i hi j hj l hl => h x _ hi _ hj _ hl

variable [Fintype ι]

/-- Fact (C): if the zeros of a simple function lie in a thin set of fibres, then they are a union of fibres. -/
theorem factors_of_thin (hg : Simple g) (hπ : IsBlockMap π) (onto : Function.Surjective π) {T : List (Fin k → Bool)}
    (thin : Thin T) (zeros : ∀ x, g x = false → π x ∈ T) : Function.FactorsThrough g π := by
  suffices h : ∀ z w, π w = π z → g z = false → g w = false from fun x y e =>
    (by decide : ∀ a b : Bool, (a = false → b = false) → (b = false → a = false) → a = b) _ _ (h x y e.symm) (h y x e)
  intro z w same hz
  obtain ⟨u, hu, v, hv, huv⟩ := thin _ (zeros z hz)
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (onto u) (onto v)
  have back (a b : Fin k → Bool) : a + b + a = b := add_sub_cancel_left a b
  -- Of the seven candidates for another zero, only w lies over T.
  obtain ⟨y, candidate, hy⟩ := hg.exists_other_zero hz u v w
  have mem := zeros y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at candidate
  rcases candidate with e | e | e | e | e | e | e
  iterate 6 simp only [e, hπ.map_add_add, same, back, ← add_rotate (π z) (π u), hu, hv, huv] at mem
  exact e ▸ hy

theorem Settled.simple_and (settled : Settled φ) (hπ : IsBlockMap π) (full : ∀ j, ∃ i, InBlock π i j)
    (hf : Simple fun x => φ (π x)) (hg : Simple g) (clean : Clean (fun x => φ (π x)) g) : Simple fun x => φ (π x) && g x := by
  obtain ⟨T, results, ⟨outside, thin, check⟩, simple⟩ := settled
  have onto := surjective_of_inBlock full
  have zeros (x) (hx : g x = false) : π x ∈ T := by_contra fun h => by simp [clean.of_forced full (outside _ h)] at hx
  obtain ⟨ψ, rfl⟩ := (Function.factorsThrough_iff g).1 (factors_of_thin hg hπ onto thin zeros)
  obtain ⟨Z, sublist, rfl⟩ : ∃ Z ∈ T.sublists, ψ = fun v => decide (v ∉ Z) :=
    ⟨T.filter (!ψ ·), List.mem_sublists.2 List.filter_sublist, funext (onto.forall.2 fun x => by have := zeros x; grind)⟩
  have closed : ∀ z ∈ Z, ∀ j, φ (flipAt j z) ≠ φ z → flipAt j z ∈ Z := onto.forall.2 fun x hx j sensitive => by
    obtain ⟨i, hi⟩ := full j
    rw [← hi x] at sensitive ⊢
    simpa [hx] using clean.edge sensitive
  obtain empty | ⟨r, hr, e⟩ := check Z sublist closed (.of_comp hg.twoPivotal full)
  · simpa [List.isEmpty_iff.1 empty] using hf
  · simpa only [Function.comp, e] using (simple r hr).comp hπ

end

/-! ## The eight forms -/

scoped instance (T : List (Fin k → Bool)) : Decidable (Thin T) := by unfold Thin; infer_instance

set_option synthInstance.maxSize 512 in
scoped instance : Decidable (TwoPivotal φ) := by unfold TwoPivotal; dsimp only; infer_instance

set_option synthInstance.maxSize 512 in
scoped instance (T results) : Decidable (Case φ T results) := by unfold Case; infer_instance

/-- Fibres, written as strings of bits. -/
def fibres (l : List ℕ) : List (Fin k → Bool) := l.map fun n j => n.testBit j.rev

theorem form_cases {φ : DeMorganFormula (Fin k)} (h : φ ∈ forms k) : IsOr φ.eval ∨ k ≠ 1 ∧ Settled φ.eval := by
  have := arity_lt h
  interval_cases k <;> simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at h
  · -- a
    subst h
    exact .inl ⟨fun v => ![v 0, false], by decide +kernel, funext (by decide +kernel)⟩
  · rcases h with rfl | rfl
    · -- a ∨ b
      exact .inl ⟨fun v => v, by decide +kernel, funext (by decide +kernel)⟩
    · -- a ∧ b stays as it is.
      exact .inr ⟨by decide, fibres [0b00], [fun v => v 0 && v 1], by decide +kernel,
        List.forall_mem_singleton.2 (simple_by_form 1 fun v => v)⟩
  · refine .inr ⟨by decide, ?_⟩
    rcases h with rfl | rfl | rfl
    · -- a ∧ (b ∨ c) can become a ∧ (b ⊕ c).
      exact ⟨fibres [0b111, 0b011, 0b000], [fun v => v 0 && (v 1 ^^ v 2)], by decide +kernel,
        List.forall_mem_singleton.2 (simple_by_form 1 fun v => ![v 0, v 1 ^^ v 2])⟩
    · -- a ∨ (b ∧ c) can become the majority.
      exact ⟨fibres [0b000, 0b100, 0b111], [majority 3], by decide +kernel,
        List.forall_mem_singleton.2 (simple_by_form 2 fun v => v)⟩
    · -- The majority stays as it is.
      exact ⟨fibres [0b000, 0b111], [], by decide +kernel, nofun⟩
  · refine .inr ⟨by decide, ?_⟩
    rcases h with rfl | rfl
    · -- In (a ∨ b) ∧ (c ∨ d), either OR or both can become an XOR.
      refine ⟨fibres [0b0000, 0b1111, 0b1100, 0b1101, 0b1110, 0b0011, 0b0111, 0b1011],
        [fun v => (v 0 ^^ v 1) && (v 2 || v 3), fun v => (v 0 || v 1) && (v 2 ^^ v 3), fun v => (v 0 ^^ v 1) && (v 2 ^^ v 3)],
        by decide +kernel, ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨simple_by_form 0 fun v => ![v 0 ^^ v 1, v 2, v 3], simple_by_form 0 fun v => ![v 2 ^^ v 3, v 0, v 1],
        simple_by_form 1 fun v => ![v 0 ^^ v 1, v 2 ^^ v 3], nofun⟩
    · -- (a ∧ b) ∨ (c ∧ d) stays as it is.
      exact ⟨fibres [0b0000, 0b1111], [], by decide +kernel, nofun⟩

variable {ι : Type} [DecidableEq ι] [Fintype ι] {f g : BoolFn ι}

theorem Clean.isOr_or_simple_and (clean : Clean f g) (hf : Simple f) (hg : Simple g) : IsOr f ∨ Simple fun x => f x && g x := by
  obtain ⟨k, φ, hφ, π, hπ, full, rfl⟩ := hf.exists_nonempty_blocks
  obtain ⟨σ, hσ, e⟩ | ⟨hk, settled⟩ := form_cases hφ
  · exact .inl ⟨_, hσ.comp hπ, by rw [e]⟩
  · exact .inr (settled.simple_and hπ (full.resolve_left hk) hf hg clean)

/-- **Lemma 10.9.** The AND of a clean pair of simple functions is simple. -/
theorem Clean.simple_and (clean : Clean f g) (hf : Simple f) (hg : Simple g) : Simple fun x => f x && g x := by
  obtain f_or | done := clean.isOr_or_simple_and hf hg
  · obtain g_or | done := clean.symm.isOr_or_simple_and hg hf
    · exact f_or.simple_and g_or clean
    · simpa only [Bool.and_comm] using done
  · exact done

end Majority.Slack
