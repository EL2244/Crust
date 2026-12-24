import LossyFunctions.Counts.Move
import LossyFunctions.Hybrids.Pseudorandom

/-!
# Correcting a count

Lemma 8.2. Swaps never change how often a value occurs. To change that by a little, the value is first given a much
larger, random number of extra occurrences in a secret part of a blank row. These drown out the difference.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {Z : Type} {a b v : ℕ}

theorem pr_eq_ncard (E : Str v → Prop) : (unif (Str v)).pr E = {x | E x}.ncard / 2 ^ v :=
  (pr_unif' E).trans (congrArg₂ _ rfl (by simp))

/-- Row `z` is divided into parts, and the first `length α` entries of each secret part `α` are the extra ones. -/
def extraEntries (z : Z) (secret : Str a → Prop) (length : Str a → Str b) (x : Z × Str v) : Prop :=
  x.1 = z ∧ secret (cut a b x.2).1 ∧ num (cut a b x.2).2 < num (length (cut a b x.2).1)

theorem ncard_extraEntries [Finite Z] (hv : v = a + b) (z : Z) {secret : Str a → Prop} (length : Str a → Str b)
    {α : Str a} (hα : secret α) : ∃ others, ∀ t : Str b,
      {x : Z × Str v | extraEntries z secret (fun α' => if α' = α then t else length α') x}.ncard = others + num t := by
  obtain ⟨e, he⟩ : ∃ e : Str v ≃ Str a × Str b, ∀ w, cut a b w = e w :=
    ⟨.ofBijective _ (cut_bijective hv), fun _ => rfl⟩
  refine ⟨{x : Z × Str v | (e x.2).1 ≠ α ∧ extraEntries z secret length x}.ncard, fun t => ?_⟩
  have part : {x : Z × Str v | (e x.2).1 = α ∧ x.1 = z ∧ num (e x.2).2 < num t}.ncard = num t := by
    rw [← Set.ncard_preimage_of_injective_subset_range (f := fun r => (z, e.symm (α, r)))
      (fun r r' h => by simpa using h) fun x h => ⟨(e x.2).2, by simp [← h.1, ← h.2.1]⟩]
    simpa using ncard_num_lt (num_lt t).le
  rw [← part, ← Set.ncard_union_eq (Set.disjoint_left.2 fun _ h h' => h.1 h'.1)]
  refine congrArg Set.ncard (Set.ext fun x => ?_)
  by_cases here : (e x.2).1 = α <;> simp [extraEntries, he, here, hα]

/-- Addition of `d`, modulo `2 ^ b`. -/
def addCyclic (d : ℕ) (x : Str b) : Str b := bin b (num x + d)

theorem law_addCyclic (d : ℕ) : law (addCyclic (b := b) d) = unif _ := by
  refine law_bijective (Finite.injective_iff_bijective.1 fun x x' e => num_injective ?_)
  have : (num x + d) % 2 ^ b = (num x' + d) % 2 ^ b := by simpa [addCyclic, num_bin_eq_mod] using congrArg num e
  have : num x % 2 ^ b = num x' % 2 ^ b := Nat.ModEq.add_right_cancel' d this
  rwa [Nat.mod_eq_of_lt (num_lt x), Nat.mod_eq_of_lt (num_lt x')] at this

/-- A sum that is at least `d` has not wrapped round. -/
theorem num_addCyclic {d : ℕ} {x : Str b} (h : ¬ num (addCyclic d x) < d) : num (addCyclic d x) = num x + d := by
  simp only [addCyclic, num_bin_eq_mod] at h ⊢
  refine Nat.mod_eq_of_lt (not_le.1 fun wraps => h ?_)
  rw [Nat.mod_eq_sub_mod wraps]
  have := num_lt x
  exact (Nat.mod_le _ _).trans_lt (by omega)

end

variable [Regime] [Attackers] {ℓ a t s : Scale} {b d v : Index → ℕ}

/-- **Flooding.** A uniform number hides a shift by a much smaller one. -/
theorem Near.ex_shift {φ ψ : ∀ i, Str (b i) → ℝ} (hφ : Estimable s φ) (hψ : Estimable s ψ)
    (slight : (fun i => (d i : ℝ) / 2 ^ b i) ~[ℓ] fun _ => 0)
    (h : ∀ x x' : ∀ i, Str (b i), (∀* i, num (x i) = num (x' i) + d i) →
      (fun i => φ i (x i)) ~[ℓ] fun i => ψ i (x' i)) :
    (fun i => (unif (Str (b i))).ex (φ i)) ~[ℓ] fun i => (unif (Str (b i))).ex (ψ i) := by
  have rarelyWraps : (fun i => (unif (Str (b i))).pr fun x => num (addCyclic (d i) x) < d i) ~[ℓ] fun _ => 0 := by
    refine slight.of_le (.of_forall fun i => ?_)
    have : {x : Str (b i) | num x < d i}.ncard ≤ d i :=
      (Set.ncard_le_ncard_of_injOn (t := Set.Iio (d i)) num (fun _ h => h) num_injective.injOn).trans_eq (by simp)
    rw [sub_zero, abs_of_nonneg (Law.pr_nonneg _ _), pr_unif_comp (law_addCyclic (d i)) (num · < d i), pr_eq_ncard]
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 this) (by positivity)
  obtain ⟨⟨B, hB, bound⟩, B', hB', bound'⟩ := And.intro hφ.bounded hψ.bounded
  refine (Near.ex_unless _ (φ := fun i x => φ i (addCyclic (d i) x)) (ψ := ψ) _ rarelyWraps (.of_poly (hB.add hB')) ?_
    fun x _ good => h _ _ (good.mono fun _ => num_addCyclic)).congr
    (fun i => (ex_unif_comp (law_addCyclic (d i)) _).symm) fun _ => rfl
  filter_upwards [bound, bound'] with i bound bound' x
  exact (_root_.abs_sub _ _).trans ((add_le_add (bound _) (bound' _)).trans_eq (Nat.cast_add _ _).symm)

variable [HasGenerator] {Z Y : Index → Type} [∀ i, Bits (Z i)] [∀ i, Data (Z i)] [∀ i, Bits (Y i)]

/-- **Step 1 of Lemma 8.2.** There is a random set `E ω r` of entries in row `z` that looks empty, although its size is
the uniform number `r` plus something independent of `r`. -/
theorem exists_unseen_entries (ℓa : ℓ ≪ a) (le : a ≤ s) (av : ∀* i, a i ≤ v i) (hZ : Short s Z) (hv : Poly s v)
    (z : ∀ i, Z i) : ∃ (κ : Index → ℕ) (E : ∀ i, Str (a i) × Str (κ i) → Str (v i - a i) → Z i × Str (v i) → Prop),
      (∀ ω : ∀ i, Str (a i) × Str (κ i), Small₂ s fun i => E i (ω i)) ∧ (∀ i ω r x, E i ω r x → x.1 = z i) ∧
      (∀* i, ∀ ω, ∃ others, ∀ r, {x | E i ω r x}.ncard = others + num r) ∧
      ∀ F : ∀ i, (Z i × Str (v i) → Prop) → ℝ, Observer s F →
        (fun i => F i fun _ => False) ~[ℓ] fun i => (unif _).ex fun ω => (unif _).ex fun r => F i (E i ω r) := by
  obtain ⟨G, hG, trigger⟩ := exists_trigger ℓa
  obtain ⟨κ, f, prf⟩ :=
    exists_prf (X := fun i => Str (a i)) (Y := fun i => Str (v i - a i)) (ℓa.trans_le le) (by small) (by small)
  have hf := prf.isSmall
  refine ⟨κ, fun i ω r => extraEntries (z i) (G i · = G i ω.1) fun α => if α = ω.1 then r else f i ω.2 α,
    fun ω => by small, fun _ _ _ _ h => h.1,
    av.mono fun i av ω => ncard_extraEntries (by omega) (z i) (secret := (G i · = G i ω.1)) (f i ω.2) rfl,
    fun F hF => ?_⟩
  simp only [ex_unif_pair]
  calc (fun i => F i fun _ => False)
    -- A part `α` becomes secret, with a pseudorandom number of extra entries.
    _ ~[ℓ] fun i => (unif (Str (κ i))).ex fun k => (unif (Str (a i))).ex fun α =>
        F i (extraEntries (z i) (G i · = G i α) (f i k)) :=
      .symm <| .ex_const _ fun k => .symm <| (trigger (fun i secret => F i (extraEntries (z i) secret (f i (k i))))
        fun p hp => (hF _ (by small)).mono le).congr
          (fun i => congrArg (F i) (funext fun x => by simp [extraEntries])) fun _ => rfl
    -- That number may as well be uniform.
    _ ~[ℓ] fun i => (unif (Str (a i))).ex fun α => (unif (Str (κ i))).ex fun k => (unif (Str (v i - a i))).ex fun r =>
        F i (extraEntries (z i) (G i · = G i α) fun α' => if α' = α then r else f i k α') :=
      .trans (.of_eq fun _ => Law.ex_comm _ _ _) <| .ex _ fun α =>
        (prf.resample (fun i length => F i (extraEntries (z i) (G i · = G i (α i)) length))
          (fun p hp => hF _ (by small)) α).congr (fun _ => rfl) (by simp only [← update_apply, implies_true])

/-- **Lemma 8.2.** If a row `z` is blank and unused, then an observer that is blind to swaps does not even see the exact
number of blank entries that are given the value `y`. -/
theorem near_of_close_count [∀ i, DecidableEq (Z i)] {F : ∀ i, (Z i × Str (v i) → Y i) → ℝ} (hF : Observer s F)
    (swaps : BlindToSwaps s F) (ℓt : ℓ ≪ t) (le : t ≤ s) (tv : ∀* i, t i ≤ v i) {h : ∀ i, Z i × Str (v i) → Y i}
    (hh : Small s h) (y blank : ∀ i, Y i) (z : ∀ i, Z i) (row : ∀* i, ∀ w, h i (z i, w) = blank i)
    {A B : ∀ i, Z i × Str (v i) → Prop} (hA : Small s A) (hB : Small s B)
    (free : ∀* i, ∀ x, A i x ∨ B i x → h i x = blank i ∧ x.1 ≠ z i)
    (close : ∀* i, |({x | A i x}.ncard : ℝ) - {x | B i x}.ncard| ≤ 2 ^ v i / 2 ^ t i) :
    (fun i => F i (withValue (h i) (y i) (A i))) ~[ℓ] fun i => F i (withValue (h i) (y i) (B i)) := by
  wlog fewer : ∀* i, {x | A i x}.ncard ≤ {x | B i x}.ncard generalizing A B
  · exact (this hB hA (free.mono fun i h x hx => h x hx.symm) (close.mono fun i h => by rwa [abs_sub_comm])
      (((large.em _).resolve_left fewer).mono fun _ h => (not_le.1 h).le)).symm
  obtain ⟨a, ℓa, below⟩ := ℓt.exists_between
  have av : ∀* i, a i ≤ v i := ((Scale.le_def.1 below.le).and tv).mono fun _ h => h.1.trans h.2
  have slight : (fun i => (({x | B i x}.ncard - {x | A i x}.ncard : ℕ) : ℝ) / 2 ^ (v i - a i)) ~[ℓ] fun _ => 0 := by
    refine .mono (.of_le_inv_two_pow (m := fun i => 2 ^ a i) below (by small) ?_) ℓa.le
    filter_upwards [close, fewer, av] with i close fewer av
    rwa [sub_zero, abs_div, Nat.cast_sub fewer, abs_sub_comm, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity),
      div_le_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' av]
  -- Step 1: in both tables, the value `y` is given to a set of extra entries.
  obtain ⟨κ, E, hE, inRow, size, unseen⟩ := exists_unseen_entries (s := s) ℓa (by small) av (by small) (by small) z
  have flood {A : ∀ i, Z i × Str (v i) → Prop} (hA : Small s A) :=
    unseen (fun i E => F i (withValue (h i) (y i) fun x => A i x ∨ E x)) fun p hp => hF _ (by small)
  simp only [or_false] at flood
  refine (flood hA).trans (.trans (.ex _ fun ω => ?_) (flood hB).symm)
  -- Step 2: a slightly larger number of extra entries makes up for the difference.
  specialize hE ω
  refine .ex_shift (s := s) (hF _ (by small)) (hF _ (by small)) slight fun r r' shift =>
    (swaps.near_of_same_count hh y blank (by small) (by small) ?_ ?_).mono (by small)
  · filter_upwards [free, row] with i free row
    rintro x ((old | extra) | old | extra)
    exacts [(free x (.inl old)).1, by rw [← row x.2, ← inRow _ _ _ x extra],
      (free x (.inr old)).1, by rw [← row x.2, ← inRow _ _ _ x extra]]
  · filter_upwards [free, shift, fewer, size] with i free shift fewer size
    obtain ⟨others, size⟩ := size (ω i)
    have apart {C : Z i × Str (v i) → Prop} (old : ∀ x, C x → A i x ∨ B i x) (r) :
        {x | C x ∨ E i (ω i) r x}.ncard = {x | C x}.ncard + (others + num r) :=
      (Set.ncard_union_eq (s := {x | C x}) (t := {x | E i (ω i) r x})
        (Set.disjoint_left.2 fun x h extra => (free x (old x h)).2 (inRow _ _ _ x extra))).trans (by rw [size])
    rw [apart fun _ => .inl, apart fun _ => .inr]
    omega

end LossyFunctions
