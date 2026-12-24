import ConstantNoise.Background.Parameters
import Shared.Probability.RandomSubsets

/-!
# The secret sets are uniform

A long enough stream nearly always contains every row. It then gives a set of exactly `w` rows, and by symmetry
all such sets are equally likely.
-/

noncomputable section
namespace ConstantNoise
open Finset

section Generic
open Classical
variable {n w C : ℕ}

/-- The rows that occur among the first `count` draws. A discarded draw is `none`. -/
def seenRows (u : ℕ → Option (Fin n)) (count : ℕ) : Finset (Fin n) := univ.filter fun r => ∃ i < count, u i = some r

/-- The first `w` distinct rows. -/
def firstRows (w : ℕ) (u : ℕ → Option (Fin n)) : Finset (Fin n) :=
  univ.filter fun r => ∃ count, r ∈ seenRows u count ∧ (seenRows u count).card ≤ w

theorem mem_seenRows {u : ℕ → Option (Fin n)} {count : ℕ} {r : Fin n} :
    r ∈ seenRows u count ↔ ∃ i < count, u i = some r := by simp [seenRows]

theorem firstRows_eq {u : ℕ → Option (Fin n)} {count : ℕ} (h : (seenRows u count).card = w) :
    firstRows w u = seenRows u count := by
  have mono {a b : ℕ} (le : a ≤ b) : seenRows u a ⊆ seenRows u b := fun r hr =>
    mem_seenRows.2 ((mem_seenRows.1 hr).imp fun _ h => ⟨h.1.trans_le le, h.2⟩)
  ext r
  simp only [firstRows, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨other, mem, few⟩ => ?_, fun mem => ⟨count, mem, h.le⟩⟩
  rcases le_total other count with le | le
  · exact mono le mem
  · rwa [eq_of_subset_of_card_le (mono le) (h ▸ few)]

/-- A draw adds at most one row, so no number of rows is skipped. -/
theorem exists_seenRows {u : ℕ → Option (Fin n)} (h : w ≤ (seenRows u C).card) : ∃ count ≤ C, (seenRows u count).card = w := by
  induction C with
  | zero => exact ⟨0, le_rfl, le_antisymm (by simp [seenRows]) h⟩
  | succ C ih =>
    by_cases early : w ≤ (seenRows u C).card
    · exact (ih early).imp fun _ h => ⟨by omega, h.2⟩
    · have step : seenRows u (C + 1) ⊆ seenRows u C ∪ (u C).toFinset := fun r hr => by
        rwa [mem_union, mem_seenRows, Option.mem_toFinset, Option.mem_def, ← Nat.exists_lt_succ_right (p := (u · = some r)),
          ← mem_seenRows]
      have one : (u C).toFinset.card ≤ 1 := by cases u C <;> simp
      have := (card_le_card step).trans (card_union_le _ _)
      exact ⟨C + 1, le_rfl, by omega⟩

/-- A finite stream, after which all draws are discarded. -/
def padded (v : Fin C → Option (Fin n)) (i : ℕ) : Option (Fin n) := if h : i < C then v ⟨i, h⟩ else none

def HasAllRows (v : Fin C → Option (Fin n)) : Prop := ∀ r, ∃ i, v i = some r

/-- Such a stream gives `w` rows, however it goes on. -/
theorem HasAllRows.determines {v : Fin C → Option (Fin n)} (all : HasAllRows v) (hw : w ≤ n) :
    (firstRows w (padded v)).card = w ∧ ∀ u : ℕ → Option (Fin n), (∀ i : Fin C, u i = v i) →
      firstRows w u = firstRows w (padded v) := by
  have full : seenRows (padded v) C = univ := eq_univ_of_forall fun r =>
    let ⟨i, e⟩ := all r
    mem_seenRows.2 ⟨i, i.2, by simp [padded, e]⟩
  obtain ⟨count, le, card⟩ := exists_seenRows (w := w) (C := C) (u := padded v) (by simpa [full] using hw)
  refine ⟨by rw [firstRows_eq card, card], fun u start => ?_⟩
  have same : seenRows u count = seenRows (padded v) count := by
    ext r
    simp only [mem_seenRows]
    exact exists_congr fun i => and_congr_right fun lt => by rw [padded, dite_eq_left (lt.trans_le le), ← start]
  rw [firstRows_eq card, firstRows_eq (same ▸ card), same]

theorem firstRows_perm (π : Equiv.Perm (Fin n)) (v : Fin C → Option (Fin n)) :
    firstRows w (padded fun i => (v i).map π) = (firstRows w (padded v)).map π.toEmbedding := by
  have seen (count) : seenRows (padded fun i => (v i).map π) count = (seenRows (padded v) count).map π.toEmbedding := by
    ext r
    obtain ⟨r, rfl⟩ := π.surjective r
    simp [mem_seenRows, padded]
  ext r
  obtain ⟨r, rfl⟩ := π.surjective r
  simp [firstRows, seen]

variable {draw : Law (Option (Fin n))} {p : ℝ} (fair : ∀ r, draw.mass (some r) = p)
include fair

theorem pr_not_hasAllRows : (draw.iid (Fin C)).pr (¬ HasAllRows ·) ≤ n * (1 - p) ^ C := by
  simp only [HasAllRows, not_forall, not_exists]
  refine (Law.pr_exists_le_card_mul_const _ (p := (1 - p) ^ C) fun r => ?_).trans (by rw [Fintype.card_fin])
  rw [draw.pr_iid_forall (¬ · = some r), Law.pr_not, ← Law.mass_def, fair, Fintype.card_fin]

/-- **Symmetry.** The law of the stream does not change when the rows are permuted, so the set is uniform. -/
theorem firstRows_uniform (hw : w ≤ n) (pos : 0 < (draw.iid (Fin C)).pr HasAllRows) :
    (((draw.iid (Fin C)).cond HasAllRows).map fun v => firstRows w (padded v)) = uniformSet n w := by
  set ρ := ((draw.iid (Fin C)).cond HasAllRows).map fun v => firstRows w (padded v) with hρ
  have size : ∀ x ∈ ρ.support, x.card = w := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := Law.mem_support_map.1 hx
    exact (((Law.mem_support_cond pos).1 hv).2.determines hw).1
  have equal (x y : Finset (Fin n)) (e : x.card = y.card) : ρ.mass y = ρ.mass x := by
    obtain ⟨π, rfl⟩ := Equiv.Perm.exists_map_finset_eq x y e
    have one : draw = draw.map (Option.map π) :=
      Law.eq_map_of_mass_equiv (Equiv.optionCongr π) fun a => by cases a; exacts [rfl, (fair _).trans (fair _).symm]
    have all : draw.iid (Fin C) = (draw.iid (Fin C)).map fun v i => (v i).map π := by
      rw [← Law.pi_map (fun _ => draw) fun _ => Option.map π, ← one]
    rw [hρ, Law.mass_map, Law.mass_map, Law.pr_cond pos, Law.pr_cond pos]
    congr 1
    conv_lhs => rw [all, Law.pr_map]
    refine Law.pr_congr _ fun v => and_congr ?_ (by rw [firstRows_perm, map_inj])
    rw [HasAllRows, ← π.forall_congr_right]
    simp [HasAllRows]
  -- All sets of `w` rows have the same mass, and no other set has any.
  have sets : ρ.support ⊆ univ.filter fun y : Finset (Fin n) => y.card = w := fun y hy => by simp [size y hy]
  rw [uniformSet, unif_cond _ (ρ.support_nonempty.mono sets)]
  exact Law.eq_unifOn_of_mass_eq _ sets fun x hx y hy => equal y x ((mem_filter.1 hy).2.trans (mem_filter.1 hx).2.symm)

end Generic

open Parameters

/-- The row that one integer of the stream gives. -/
def drawnRow (x : Str 32) : Option (Fin n) := if num x < 3130 * n then some (Fin.ofNat n (num x)) else none

theorem drawnRow_eq_some {x : Str 32} {r : Fin n} : drawnRow x = some r ↔ num x < 3130 * n ∧ num x % n = r := by
  simp [drawnRow, Fin.ext_iff]

theorem mass_drawnRow (r : Fin n) : (law drawnRow).mass (some r) = 3130 / 2 ^ 32 := by
  have hr := r.2.trans_eq n_eq
  have integers (x : Str 32) : drawnRow x = some r ↔ x ∈ (range 3130).image fun q => bin 32 (q * 1371904 + r) := by
    simp only [drawnRow_eq_some, mem_image, mem_range]
    generalize r.val = r at hr
    rw [n_eq]
    constructor
    · exact fun h => ⟨num x / 1371904, by omega, by rw [← h.2, Nat.div_add_mod', Complexity.bin_num]⟩
    · rintro ⟨q, hq, rfl⟩
      rw [Complexity.num_bin (by omega)]
      omega
  rw [Law.mass_def, pr_law, Law.pr_congr _ integers, pr_unif_mem, card_image_of_injOn, card_range, Fintype.card_fun, ZMod.card]
  · norm_num
  · intro a ha b hb e
    rw [mem_coe, mem_range] at ha hb
    have := Complexity.bin_injOn (by omega) (by omega) e
    omega

theorem readSet_eq (s : Tape) : readSet s = firstRows w fun i => drawnRow ((s.drop (32 * i)).take 32) := by
  ext r
  simp only [readSet, firstRows, mem_filter, mem_univ, true_and, mem_seenRows, drawnRow_eq_some]
  refine exists_congr fun count => and_congr_right fun _ => iff_of_eq (congrArg (card · ≤ w) (Finset.ext fun r => ?_))
  simp only [mem_filter, mem_univ, true_and, mem_seenRows, drawnRow_eq_some]

/-- The beginnings `v` of the streams give the sets `x`, however the streams go on. -/
def Yields {I : Type} {C : ℕ} (v : I × Fin L → Fin C → Str 32) (x : I → SecretSets) : Prop :=
  ∀ ν j s, ofBits s = v (ν, j) → readSet s = x ν j

/-- To bound a mean over long uniform streams, it is enough to do so for streams that give uniform sets. -/
theorem sets_are_uniform (I : Type) [Fintype I] {δ : ℝ} (pos : 0 < δ) :
    ∃ C, ∀ (g : (I × Fin L → Fin C → Str 32) → ℝ) (bound : (I → SecretSets) → ℝ), (∀ v, 0 ≤ g v) → (∀ v, g v ≤ 1) →
      (∀ v x, Yields v x → g v ≤ bound x) → (unif _).ex g ≤ (uniformSets.iid I).ex bound + δ := by
  obtain ⟨η, η_pos, η_le, total⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ Fintype.card (I × Fin L) * η ≤ δ := by
    generalize Fintype.card (I × Fin L) = m
    refine ⟨δ / (m + δ), by positivity, (div_le_one (by positivity)).2 (by simp), ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  -- A stream of `C` integers misses a row with probability below η.
  have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨C, small⟩ := exists_pow_lt_of_lt_one (div_pos η_pos n_pos) (show (1 - 3130 / 2 ^ 32 : ℝ) < 1 by norm_num)
  refine ⟨C, fun g bound lo hi le => ?_⟩
  let rows (v : Fin C → Str 32) (i : Fin C) := drawnRow (v i)
  have draws : (unif _).map rows = (law drawnRow).iid (Fin C) := law_pi_eq_pi fun _ : Fin C => drawnRow
  have rare := (pr_not_hasAllRows (C := C) mass_drawnRow).trans_lt ((lt_div_iff₀' n_pos).1 small)
  have likely : 0 < ((law drawnRow).iid (Fin C)).pr HasAllRows := by rw [Law.pr_not] at rare; linarith
  -- So we may condition on the event that no stream misses a row, and then the sets are exactly uniform.
  have uniform := firstRows_uniform mass_drawnRow w_le_n likely
  rw [← draws, Law.pr_map] at rare likely
  rw [← draws, Law.cond_map, Law.map_map] at uniform
  have close := ((close_cond (unif _) fun v => HasAllRows (rows v)).mono rare.le).iid (I × Fin L)
  rw [← unif_fun] at close
  refine (sub_le_iff_le_add'.1 (abs_le.1 (close.abs_ex_sub_le lo hi)).2).trans (add_le_add ?_ total)
  have sets : (uniformSets.iid I).ex bound = ((uniformSet n w).iid (I × Fin L)).ex fun x => bound fun ν j => x (ν, j) := by
    rw [Law.iid, Law.iid, Law.pi_uncurry, Law.ex_map, uniformSets]
  rw [sets, ← uniform, Law.iid, Law.iid, Law.pi_map, Law.ex_map]
  refine Law.ex_mono_support _ fun v hv => le v _ fun ν j s start => ?_
  rw [readSet_eq]
  refine (((Law.mem_support_cond likely).1 (Law.mem_support_pi.1 hv (ν, j))).2.determines w_le_n).2 _ fun i => ?_
  simp [rows, ← start, ofBits_array, mul_comm]

end ConstantNoise
