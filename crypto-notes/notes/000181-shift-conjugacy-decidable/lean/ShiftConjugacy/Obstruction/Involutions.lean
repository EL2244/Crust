import ShiftConjugacy.Obstruction.Readings
/-!
# The sign and gyration of an involution

An involution that commutes with the shift fixes some orbits, turns some by half a turn, and exchanges the others in
pairs. The turned orbits make up its gyration number, and the exchanged pairs its sign. Both numbers can be read off by
counting points, which is how `Swap` compares them.
-/
namespace ShiftConjugacy.SignGyration
open Finset Classical SymbolicDynamics.FullShift
variable {E L M : Type} [LinearOrder L] [AddCommGroup M]
variable {j : ℕ} {P : Finset (ℤ → E)} {f : (ℤ → E) → ℤ → L} {x : ℤ → E} {w : M} {τ : (ℤ → E) → ℤ → E}

/-- `τ` is an involution of `P` that commutes with the shift. -/
structure IsInvolution (P : Finset (ℤ → E)) (τ : (ℤ → E) → ℤ → E) : Prop where
  mem : ∀ {x}, x ∈ P → τ x ∈ P
  map_shift : ∀ i x, τ (shift i x) = shift i (τ x)
  twice : Function.Involutive τ

/-- `τ` takes `x` to another point of its orbit. -/
def Turned (τ : (ℤ → E) → ℤ → E) (x : ℤ → E) : Prop := τ x ≠ x ∧ ∃ i, τ x = shift i x

/-- That point is half a turn away. -/
theorem Turned.half (h : Turned τ x) (hτ : IsInvolution P τ) (hx : Period x j) :
    j = 2 * (j / 2) ∧ τ x = shift ((j / 2 : ℕ) : ℤ) x := by
  obtain ⟨ne, i, e⟩ := h
  obtain ⟨n, hn, e'⟩ := hx.exists_shift i
  rw [e'] at e
  have pos : n ≠ 0 := by rintro rfl; exact ne (by simpa using e)
  have : j ∣ n + n := hx.dvd_iff.1 (by rw [Nat.cast_add, shift_add, ← e, ← hτ.map_shift, ← e, hτ.twice])
  have := Nat.eq_of_dvd_of_lt_two_mul (by omega) this (by omega)
  exact ⟨by omega, by rw [e, show j / 2 = n by omega]⟩

/-- The number of orbits that are turned. -/
noncomputable def turns (j : ℕ) (P : Finset (ℤ → E)) (f : (ℤ → E) → ℤ → L) (τ : (ℤ → E) → ℤ → E) : ℕ :=
  #((bases j P f).filter (Turned τ))

/-- The number of pairs of orbits that are exchanged. -/
noncomputable def exchanges (j : ℕ) (P : Finset (ℤ → E)) (f : (ℤ → E) → ℤ → L) (τ : (ℤ → E) → ℤ → E) : ℕ :=
  #((bases j P f).filter fun x => necklace j (f x) < necklace j (f (τ x)))

/-! ## The involution on the orbits -/

/-- The base point of the orbit that `τ` takes `x` to. -/
def partner (j : ℕ) (f : (ℤ → E) → ℤ → L) (τ : (ℤ → E) → ℤ → E) (x : ℤ → E) : ℤ → E := base j f (τ x)

theorem apply_partner (hτ : IsInvolution P τ) : τ (partner j f τ x) = shift (start j (f (τ x)) : ℤ) x := by
  rw [partner, base, hτ.map_shift, hτ.twice]

variable (hf : Reads j P f) (hτ : IsInvolution P τ)
include hf hτ

section
variable (hx : x ∈ bases j P f)
include hx

theorem partner_mem : partner j f τ x ∈ bases j P f := hf.base_mem (hτ.mem (mem_of_mem_bases hx))

theorem partner_partner : partner j f τ (partner j f τ x) = x := by
  rw [partner, apply_partner hτ, hf.base_shift hx]

theorem necklace_partner : necklace j (f (partner j f τ x)) = necklace j (f (τ x)) :=
  hf.necklace_shift (hτ.mem (mem_of_mem_bases hx)) _

theorem necklace_apply_partner : necklace j (f (τ (partner j f τ x))) = necklace j (f x) := by
  rw [apply_partner hτ, hf.necklace_shift (mem_of_mem_bases hx)]

theorem partner_eq_self : partner j f τ x = x ↔ ∃ i, τ x = shift i x := by
  have hP := mem_of_mem_bases hx
  refine ⟨fun h => (hf.necklace_eq_iff hP (hτ.mem hP)).1 ?_, fun ⟨i, h⟩ => by rw [partner, h, hf.base_shift hx]⟩
  rw [← necklace_partner hf hτ hx, h]

/-- The way back undoes the turn of the way there. -/
theorem start_add_start_partner : (start j (f (τ x)) + start j (f (τ (partner j f τ x))) : ZMod j) = 0 := by
  simp [apply_partner hτ, hf.start_shift (mem_of_mem_bases hx), (mem_bases.1 hx).2]

end

theorem sum_partner {N : Type} [AddCommMonoid N] (φ : (ℤ → E) → N) :
    ∑ x ∈ bases j P f, φ x = ∑ x ∈ bases j P f, φ (partner j f τ x) :=
  (sum_nbij' (partner j f τ) (partner j f τ) (fun _ => partner_mem hf hτ) (fun _ => partner_mem hf hτ)
    (fun _ => partner_partner hf hτ) (fun _ => partner_partner hf hτ) fun _ _ => rfl).symm

/-! ## Gyration and sign -/

/-- The gyration number is half a turn for each turned orbit. -/
theorem gyration_involution : gyration j P f (f ∘ τ) = turns j P f τ • ((j / 2 : ℕ) : ZMod j) := by
  -- The two orbits of an exchanged pair cancel.
  have exchanged : ∑ x ∈ bases j P f, (if partner j f τ x = x then 0 else (start j (f (τ x)) : ZMod j)) = 0 := by
    refine sum_involution (fun x _ => partner j f τ x) (fun x hx => ?_) (fun x _ h e => h (ite_eq_left e))
      (fun _ => partner_mem hf hτ) fun _ => partner_partner hf hτ
    by_cases e : partner j f τ x = x
    · simp [e]
    · rw [ite_eq_right e, partner_partner hf hτ hx, ite_eq_right (Ne.symm e), start_add_start_partner hf hτ hx]
  have split (x) (hx : x ∈ bases j P f) : (start j ((f ∘ τ) x) : ZMod j) =
      (if Turned τ x then ((j / 2 : ℕ) : ZMod j) else 0) +
        if partner j f τ x = x then 0 else (start j (f (τ x)) : ZMod j) := by
    obtain ⟨hP, zero⟩ := mem_bases.1 hx
    have same_orbit := partner_eq_self hf hτ hx
    by_cases turned : Turned τ x
    · obtain ⟨even, half⟩ := turned.half hτ (hf.period hP)
      rw [ite_eq_left turned, ite_eq_left (same_orbit.2 turned.2), Function.comp, half, hf.start_shift hP, zero,
        Int.cast_natCast, add_zero, sub_eq_iff_eq_add, ← Nat.cast_add, ← two_mul, ← even, ZMod.natCast_self,
        Nat.cast_zero]
    · rw [ite_eq_right turned, zero_add]
      split_ifs with e
      · have fixed : τ x = x := not_not.1 fun ne => turned ⟨ne, same_orbit.1 e⟩
        rw [Function.comp, fixed, zero, Nat.cast_zero]
      · rfl
  rw [gyration, sum_congr rfl split, sum_add_distrib, exchanged, add_zero, turns, ← sum_const, sum_filter]

/-- The sign has one transposition for each exchanged pair. -/
theorem sign_involution (hw : w + w = 0) : sign j P f (f ∘ τ) w = exchanges j P f τ • w := by
  -- With y replaced by its partner, the condition on x and y becomes symmetric, and only the diagonal survives.
  let t x y := if necklace j (f x) < necklace j (f (τ y)) ∧ necklace j (f y) < necklace j (f (τ x)) then w else 0
  have symmetric : sign j P f (f ∘ τ) w = ∑ x ∈ bases j P f, ∑ y ∈ bases j P f, t x y :=
    sum_congr rfl fun x _ => (sum_partner hf hτ _).trans <| sum_congr rfl fun y hy => by
      simp only [t, Function.comp, necklace_partner hf hτ hy, necklace_apply_partner hf hτ hy]
  have diagonal : ∑ x ∈ bases j P f, ∑ y ∈ bases j P f, (t x y - if x = y then t x x else 0) = 0 :=
    sum_pairs_eq_zero (by simp) fun x _ y _ ne => by
      rw [ite_eq_right ne, ite_eq_right ne.symm, sub_zero, sub_zero, show t y x = t x y by simp only [t, and_comm]]
      simp only [t]
      split_ifs <;> simp [hw]
  simp only [sum_sub_distrib, sub_eq_zero] at diagonal
  rw [symmetric, diagonal, exchanges, ← sum_const, sum_filter]
  exact sum_congr rfl fun x hx => by simp [t, hx]

/-! ## Counting points -/

theorem card_turned : #(P.filter (Turned τ)) = j * turns j P f τ :=
  hf.card_filter _ fun x i ⟨ne, i', e⟩ =>
    ⟨by rwa [hτ.map_shift, Ne, shift_inj], i', by rw [hτ.map_shift, e, shift_comm]⟩

/-- A point that moves lies on a turned orbit, or on one of an exchanged pair. -/
theorem card_moved : #(P.filter fun x => τ x ≠ x) = j * (turns j P f τ + 2 * exchanges j P f τ) := by
  -- An exchanged pair can be counted by its later orbit as well as by its earlier one.
  have later : exchanges j P f τ = #((bases j P f).filter fun x => necklace j (f (τ x)) < necklace j (f x)) := by
    rw [exchanges, card_filter, card_filter]
    exact (sum_partner hf hτ _).trans <| sum_congr rfl fun y hy => by
      simp only [necklace_partner hf hτ hy, necklace_apply_partner hf hτ hy]
  rw [hf.card_filter _ fun x i ne => by rwa [hτ.map_shift, Ne, shift_inj], two_mul]
  nth_rewrite 2 [later]
  simp only [turns, exchanges, card_filter, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun x hx => ?_)
  have hP := mem_of_mem_bases hx
  have turned : Turned τ x ↔ τ x ≠ x ∧ necklace j (f x) = necklace j (f (τ x)) := by
    rw [hf.necklace_eq_iff hP (hτ.mem hP)]; rfl
  by_cases e : τ x = x
  · simp [turned, e]
  rcases lt_trichotomy (necklace j (f x)) (necklace j (f (τ x))) with h | h | h
  · rw [ite_eq_left e, ite_eq_right fun t => h.ne (turned.1 t).2, ite_eq_left h, ite_eq_right (lt_asymm h)]; rfl
  · rw [ite_eq_left e, ite_eq_left (turned.2 ⟨e, h⟩), h, ite_eq_right (lt_irrefl _)]; rfl
  · rw [ite_eq_left e, ite_eq_right fun t => h.ne' (turned.1 t).2, ite_eq_left h, ite_eq_right (lt_asymm h)]; rfl

/-- An orbit of odd length has no half turn. -/
theorem turns_of_odd (hj : ¬ 2 ∣ j) : turns j P f τ = 0 :=
  card_eq_zero.2 (filter_false_of_mem fun _ hx t => hj ⟨_, (t.half hτ (hf.period (mem_of_mem_bases hx))).1⟩)

end ShiftConjugacy.SignGyration
