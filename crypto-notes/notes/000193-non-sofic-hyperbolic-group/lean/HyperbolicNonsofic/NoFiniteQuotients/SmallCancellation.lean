import Mathlib

/-!
# Words that hardly overlap

Take words of five syllables in a free product, such that the factors of two neighbouring syllables identify the word
and the place in it. Then the words are a basis of a free group. Moreover they are independent in a strong sense. Each
word spells a path from each element, and any bounded values on these paths are the integrals of a bounded 1-cochain.

The paths lie in the Bass–Serre tree, which joins each element to its coset of each factor. The root is `1`, and the way
to it from any other element is through the factor of that element's last syllable. Both facts come from one
observation. A path first approaches the root and then recedes from it. So at all its vertices but one, the way to the
root is along the path.
-/

noncomputable section

namespace HyperbolicNonsofic

open Finset Monoid

variable {E ι J Q : Type} [Group E] [Group Q]

/-- The free product of copies of `E`, one for each index in `ι`. -/
abbrev FreePower (E ι : Type) [Group E] : Type := CoprodI fun _ : ι => E

/-- Each left coset of a subgroup is a copy of it. -/
theorem exists_coordinate {ψ : E →* Q} (injective : Function.Injective ψ) :
    ∃ r : Q → E, ∀ g a, r (g * ψ a) = r g * a := by
  choose r hr using fun g : Q => QuotientGroup.eq.1 (Quotient.out_eq (g : Q ⧸ ψ.range))
  refine ⟨r, fun g a => injective ?_⟩
  rw [map_mul, hr, hr, QuotientGroup.mk_mul_of_mem g (show ψ a ∈ ψ.range from ⟨a, rfl⟩), mul_assoc]

namespace FreePower

variable {g : FreePower E ι} {i i' a a' : ι} {x : E}

/-- The element `x` of the factor `i`. -/
abbrev of (i : ι) : E →* FreePower E ι := CoprodI.of (M := fun _ => E) (i := i)

open Classical in
/-- The factor of the last syllable, which is the way to the root. It is read off the reduced word of `g⁻¹`. -/
def last (g : FreePower E ι) : Option ι := (g⁻¹ • (.empty : CoprodI.Word fun _ : ι => E)).fstIdx

/-- In a coset of the factor `i`, all the elements but one have their last syllable in that factor. -/
theorem last_or_last_mul (g : FreePower E ι) (i : ι) (hx : x ≠ 1) : last g = i ∨ last (g * of i x) = i := by
  classical
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [last, mul_inv_rev, mul_smul, ← map_inv, ← CoprodI.Word.cons_eq_smul (h1 := h) (h2 := inv_ne_one.2 hx)]
  exact CoprodI.Word.fstIdx_cons ..

/-- The last syllable is in the factor `i`, and the one before it in the factor `a`. -/
def EndsWith (g : FreePower E ι) (a i : ι) : Prop := a ≠ i ∧ last g = i ∧ ∃ x, last (g * of i x) = a

theorem EndsWith.unique : EndsWith g a i → EndsWith g a' i' → a = a' ∧ i = i' := by
  rintro ⟨ne, hi, x, hx⟩ ⟨ne', hi', y, hy⟩
  obtain rfl : i = i' := by grind
  obtain rfl | differ := eq_or_ne x y
  · grind
  · simpa [mul_assoc, hx, hy, ne, ne'] using last_or_last_mul (g * of i x) i (mt inv_mul_eq_one.1 differ)

end FreePower

open FreePower

/-- A family of words. For `k < 5`, the syllable `k` of the word `j` is `letter j k` in the factor `factor j k`. No
two factors are neighbours more than once, in the same or the opposite order. -/
structure Words (E ι J : Type) [Group E] where
  factor : J → ℕ → ι
  letter : J → ℕ → E
  letter_ne_one : ∀ j k, letter j k ≠ 1
  same : ∀ {j j'}, ∀ k < 4, ∀ k' < 4, factor j k = factor j' k' → factor j (k + 1) = factor j' (k' + 1) →
    j = j' ∧ k = k'
  opposite : ∀ {j j'}, ∀ k < 4, ∀ k' < 4, factor j k = factor j' (k' + 1) → factor j (k + 1) ≠ factor j' k'

namespace Words

variable (w : Words E ι J)

/-- The first syllables of a word. -/
def initial (j : J) : ℕ → FreePower E ι
  | 0 => 1
  | k + 1 => initial j k * of (w.factor j k) (w.letter j k)

def word (j : J) : FreePower E ι := w.initial j 5

theorem factor_ne (j : J) (k : ℕ) (hk : k < 4 := by decide) : w.factor j k ≠ w.factor j (k + 1) :=
  fun e => w.opposite k hk k hk e e.symm

/-- At one end or the other of each step of a path, the way to the root is through the factor of that step. -/
theorem last_step (j : J) (g : FreePower E ι) (k : ℕ) :
    last (g * w.initial j k) = w.factor j k ∨ last (g * w.initial j (k + 1)) = w.factor j k := by
  simpa only [initial, mul_assoc] using last_or_last_mul (g * w.initial j k) (w.factor j k) (w.letter_ne_one j k)

/-! ## The words generate a free group -/

/-- A path begins with two steps towards the root, or ends with two steps away from it. -/
theorem endsWith (j : J) (g : FreePower E ι) :
    EndsWith g (w.factor j 1) (w.factor j 0) ∨ EndsWith (g * w.word j) (w.factor j 3) (w.factor j 4) := by
  have step := w.last_step j g
  obtain h | h : last (g * w.initial j 0) = w.factor j 0 ∧ last (g * w.initial j 1) = w.factor j 1 ∨
      last (g * w.initial j 5) = w.factor j 4 ∧ last (g * w.initial j 4) = w.factor j 3 := by
    have := step 0; have := step 1; have := step 2; have := step 3; have := step 4
    have := w.factor_ne j 0; have := w.factor_ne j 1; have := w.factor_ne j 2; have := w.factor_ne j 3
    grind
  · exact .inl ⟨(w.factor_ne j 0).symm, by simpa [initial] using h.1, w.letter j 0, by simpa [initial] using h.2⟩
  · exact .inr ⟨w.factor_ne j 3, h.1, (w.letter j 4)⁻¹, by simpa [word, initial, mul_assoc] using h.2⟩

/-- The ping-pong lemma applies, with each element sorted by the factors of its first two syllables, which are those of
the last two of its inverse. -/
theorem injective_lift [Nontrivial J] : Function.Injective (FreeGroup.lift w.word) := by
  refine FreeGroup.injective_lift_of_ping_pong w.word (α := FreePower E ι)
    (fun j => {g | EndsWith g⁻¹ (w.factor j 1) (w.factor j 0)})
    (fun j => {g | EndsWith g⁻¹ (w.factor j 3) (w.factor j 4)})
    (fun j => ⟨w.word j, (w.endsWith j _).resolve_right (by simp [EndsWith, last, CoprodI.Word.fstIdx])⟩) ?_ ?_ ?_ ?_ ?_
  · exact fun j j' ne => Set.disjoint_left.2 fun g h h' =>
      ne (w.same 0 (by decide) 0 (by decide) (EndsWith.unique h h').2 (EndsWith.unique h h').1).1
  · exact fun j j' ne => Set.disjoint_left.2 fun g h h' =>
      ne (w.same 3 (by decide) 3 (by decide) (EndsWith.unique h h').1 (EndsWith.unique h h').2).1
  · exact fun j j' => Set.disjoint_left.2 fun g h h' =>
      w.opposite 0 (by decide) 3 (by decide) (EndsWith.unique h h').2 (EndsWith.unique h h').1
  · rintro j _ ⟨g, hg, rfl⟩
    exact (w.endsWith j _).resolve_right (by simpa using hg)
  · rintro j _ ⟨g, hg, rfl⟩
    simpa using (w.endsWith j g⁻¹).resolve_left hg

/-! ## Prescribing integrals along the words -/

variable (ψ : FreePower E ι →* Q)

/-- The integral along the first `n` steps of the path that spells the word `j` from `g`, in a group that contains the
free product. The cochain has the value `θ i h` on the edge that leads to `h` from its coset of the factor `i`. So a
step in the factor `i` contributes the increment of `θ i`. -/
def integral (θ : ι → Q → ℝ) (j : J) (g : Q) (n : ℕ := 5) : ℝ :=
  ∑ k ∈ range n, (θ (w.factor j k) (g * ψ (w.initial j (k + 1))) - θ (w.factor j k) (g * ψ (w.initial j k)))

theorem integral_add (θ θ' : ι → Q → ℝ) (j : J) (g : Q) :
    w.integral ψ (θ + θ') j g = w.integral ψ θ j g + w.integral ψ θ' j g := by
  simp only [integral, ← sum_add_distrib, Pi.add_apply, add_sub_add_comm]

variable {c : J → Q → ℝ} {M : ℝ}

/-- A path that comes to `g` through the factor `a` and leaves through `b` turns the *corner* `(g, a, b)`. No two paths
turn the same corner, in either direction, so each can put a quarter of its value on each of its four corners. -/
theorem exists_corner_values (nonneg : 0 ≤ M) (bounded : ∀ j g, |c j g| ≤ M) : ∃ u : Q → ι → ι → ℝ,
    (∀ g a b, u g a b = -u g b a ∧ |u g a b| ≤ M / 4) ∧
      ∀ j g, ∀ k < 4, u (g * ψ (w.initial j (k + 1))) (w.factor j k) (w.factor j (k + 1)) = c j g / 4 := by
  let corner (x : J × Fin 4) := (w.factor x.1 x.2, w.factor x.1 (x.2 + 1))
  have injective : corner.Injective := fun x y e => by
    simpa only [Prod.ext_iff, Fin.ext_iff] using w.same _ x.2.2 _ y.2.2 congr($e.1) congr($e.2)
  let v := corner.extend (fun x g => c x.1 (g / ψ (w.initial x.1 (x.2 + 1))) / 4) 0
  have forward (x g) : v (corner x) g = c x.1 (g / ψ (w.initial x.1 (x.2 + 1))) / 4 := by
    simp only [v, injective.extend_apply]
  have backward (x) : v (corner x).swap = 0 := Function.extend_apply' _ _ _ fun ⟨y, e⟩ =>
    w.opposite _ y.2.2 _ x.2.2 congr($e.1) congr($e.2)
  have small (g p) : v p g = 0 ∨ v p.swap g = 0 ∧ |v p g| ≤ M / 4 := by
    obtain ⟨x, rfl⟩ | none := em (∃ x, corner x = p)
    · exact .inr ⟨congrFun (backward x) g, by rw [forward, abs_div, Nat.abs_ofNat]; grw [bounded]⟩
    · exact .inl (congrFun (Function.extend_apply' _ _ _ none) g)
  refine ⟨fun g a b => v (a, b) g - v (b, a) g, fun g a b => ⟨by ring, ?_⟩, fun j g k hk => ?_⟩
  · have := small g (a, b)
    have := small g (b, a)
    simp only [Prod.swap_prod_mk] at *
    grind
  · simpa [corner] using congr($(forward (j, ⟨k, hk⟩) (g * ψ (w.initial j (k + 1)))) -
      $(backward (j, ⟨k, hk⟩)) (g * ψ (w.initial j (k + 1))))

/-- The count for the next theorem, along one path. Its step `k` is in the factor `i k`. At its vertex `k`, the way to
the root is through the factor `way k` and the corners have the values `u k`. The error is the integral so far, less a
quarter of `c` for each corner passed. While the path approaches the root, the error is a single value of `u`. Once the
path recedes, the error stays within three quarters of `M`. -/
theorem error_along_path {i way : ℕ → ι} {u : ℕ → ι → ι → ℝ} {c : ℝ} (hc : |c| ≤ M)
    (small : ∀ k a b, u k a b = -u k b a ∧ |u k a b| ≤ M / 4) (step : ∀ k, way k = i k ∨ way (k + 1) = i k)
    (corner : ∀ k < 4, i k ≠ i (k + 1) ∧ u (k + 1) (i k) (i (k + 1)) = c / 4) (n : ℕ) (hn : n ≤ 4) :
    let error := ∑ k ∈ range (n + 1), (u (k + 1) (i k) (way (k + 1)) - u k (i k) (way k)) - n * (c / 4)
    error = u (n + 1) (i n) (way (n + 1)) ∨ way (n + 1) = i n ∧ |error| ≤ 3 / 4 * M := by
  induction n with
  | zero =>
    have := step 0; have := small 0 (i 0) (way 0); have := small 1 (i 0) (way 1)
    simp only [zero_add, sum_range_one, Nat.cast_zero] at *
    grind
  | succ n ih =>
    have := ih (by omega); have := step (n + 1); have := corner n hn
    have := small (n + 1) (i n) (way (n + 1)); have := small (n + 1) (i (n + 1)) (way (n + 1))
    have := small (n + 1 + 1) (i (n + 1)) (way (n + 1 + 1))
    rw [sum_range_succ, Nat.cast_succ, add_one_mul]
    clear ih small step corner
    grind (splits := 30)

variable {ψ} [Nonempty ι] (injective : Function.Injective ψ)
include injective

/-- At each vertex, give each factor the value of the corner between it and the way to the root. A path then collects
its own four quarters, except that where it is closest to the root it may lose one and pick up two others. -/
theorem exists_nearly_integral_eq (nonneg : 0 ≤ M) (bounded : ∀ j g, |c j g| ≤ M) :
    ∃ θ : ι → Q → ℝ, (∀ i g, |θ i g| ≤ M / 4) ∧ ∀ j g, |c j g - w.integral ψ θ j g| ≤ 3 / 4 * M := by
  obtain ⟨u, small, corner⟩ := w.exists_corner_values ψ nonneg bounded
  obtain ⟨way, step⟩ : ∃ way : Q → ι, ∀ j g k,
      way (g * ψ (w.initial j k)) = w.factor j k ∨ way (g * ψ (w.initial j (k + 1))) = w.factor j k := by
    obtain ⟨r, hr⟩ := exists_coordinate injective
    exact ⟨fun g => (last (r g)).getD (Classical.arbitrary ι), fun j g k => by
      obtain h | h := w.last_step j (r g) k <;> simp [hr, h]⟩
  refine ⟨fun i g => u g i (way g), fun _ _ => (small ..).2, fun j g => ?_⟩
  have := error_along_path (bounded j g) (fun k => small (g * ψ (w.initial j k))) (step j g)
    (fun k hk => ⟨w.factor_ne j k hk, corner j g k hk⟩) 4 le_rfl
  rw [abs_sub_comm, show c j g = (4 : ℕ) * (c j g / 4) by push_cast; ring]
  exact this.elim (fun e => (congrArg abs e).trans_le ((small ..).2.trans (by linarith))) And.right

/-- **Bounded values on the paths are the integrals of a bounded cochain.** Correct the error again and again, and take
a limit by compactness. -/
theorem exists_integral_eq (nonneg : 0 ≤ M) (bounded : ∀ j g, |c j g| ≤ M) :
    ∃ θ : ι → Q → ℝ, (∀ i g, |θ i g| ≤ M) ∧ ∀ j g, w.integral ψ θ j g = c j g := by
  have nearly (n : ℕ) : ∃ θ : ι → Q → ℝ, (∀ i g, |θ i g| ≤ M - (3 / 4) ^ n * M) ∧
      ∀ j g, |c j g - w.integral ψ θ j g| ≤ (3 / 4) ^ n * M := by
    induction n with
    | zero => exact ⟨0, by simpa [integral]⟩
    | succ n ih =>
      obtain ⟨θ, small, close⟩ := ih
      obtain ⟨θ', small', close'⟩ := w.exists_nearly_integral_eq injective (by positivity) close
      refine ⟨θ + θ', fun i g => (abs_add_le ..).trans ?_, fun j g => ?_⟩
      · rw [pow_succ]; linarith [small i g, small' i g]
      · rw [integral_add, ← sub_sub, pow_succ', mul_assoc]; exact close' j g
  choose θ small close using nearly
  have compact : IsCompact {θ : ι → Q → ℝ | ∀ i g, θ i g ∈ Set.Icc (-M) M} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  have continuous : Continuous fun θ j g => w.integral ψ θ j g := by unfold integral; fun_prop
  have limit : Filter.Tendsto (fun n j g => w.integral ψ (θ n) j g) .atTop (nhds c) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun g => tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (close n j g)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_const M
  obtain ⟨θ, small, integrals⟩ := (compact.image continuous).isClosed.mem_of_tendsto limit <| .of_forall fun n =>
    ⟨θ n, fun i g => abs_le.1 ((small n i g).trans (sub_le_self _ (by positivity))), rfl⟩
  exact ⟨θ, fun i g => abs_le.2 (small i g), congrFun₂ integrals⟩

end Words

end HyperbolicNonsofic
