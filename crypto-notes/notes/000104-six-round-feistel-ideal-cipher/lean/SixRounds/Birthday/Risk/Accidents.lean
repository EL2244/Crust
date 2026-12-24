import SixRounds.Birthday.Risk.Parallel

/-!
# Parallel paths and crossings are rare

In expectation a new entry, read in one direction, completes at most `m² / |W|` paths of a given length that are parallel to an
old one, and its random point hits at most as many chains of length two. So the number of these *accidents* grows by
`O(m³ / |W|)` in all, and by Markov's inequality it rarely exceeds `q`. The paper counts these in Lemmas 22.2 and 22.3.
-/

noncomputable section
namespace SixRounds.Birthday.State
open Classical Network

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {l q t : ℕ} {s : State net}
  {C : Finset (Point r Tag W)} [Fintype K] [Finite Tag] [Finite W] [Fintype X]

/-- The number of doubled points and crossings so far. -/
def accidents (s : State net) : ℕ := {z | s.Doubled z}.ncard + s.crossings

namespace Random
variable [Nonempty W] {Ω : Type} [Finite Ω] [Nonempty Ω] {J : Finset (Fin r)} {B : Ω → List (Entry r Tag W)}
  (hB : s.Random C J B) (hs : s.Sparse q t)
include hB

omit [Finite Tag] in
/-- A bound for each slot gives a bound for the whole move. -/
theorem ex_ncard_slots {P : Ω → Bool → Vertex r K X → Prop} {x : ℝ} (new : ∀ ω d σ, P ω d σ → net.Open (B ω) d σ)
    (h : ∀ d j, ((unif Ω).ex fun ω => {σ | ahead (!d) σ = j ∧ P ω d σ}.ncard) ≤ x) :
    ((unif Ω).ex fun ω => {p : Bool × Vertex r K X | P ω p.1 p.2}.ncard) ≤ 2 * J.card * x := by
  have le (ω) : {p : Bool × Vertex r K X | P ω p.1 p.2}.ncard ≤
      ∑ a ∈ Finset.univ ×ˢ J, {σ | ahead (!a.1) σ = before a.1 a.2 ∧ P ω a.1 σ}.ncard := by
    refine le_trans ?_ (Finset.sum_le_sum fun a _ => Set.ncard_image_le (f := (a.1, ·)))
    refine (Finset.set_ncard_biUnion_le ..).trans' (Set.ncard_mono fun p hp => ?_)
    have o := new _ _ _ hp
    exact Set.mem_iUnion₂.2 ⟨(p.1, (net.point p.1 p.2).1), Finset.mem_product.2 ⟨Finset.mem_univ _, hB.round_mem o.2⟩,
      p.2, ⟨(slot_point (net := net) o.1 rfl).1.symm, hp⟩, rfl⟩
  refine (Law.ex_mono _ fun ω => Nat.cast_le.2 (le ω)).trans ?_
  simp only [Nat.cast_sum, Law.ex_sum]
  exact (Finset.sum_le_sum fun a _ => h _ _).trans (by simp)

include hs

/-- A new entry rarely completes a path that is parallel to an old one. -/
theorem ex_twinned (hl : 1 ≤ l) (d : Bool) (j : ℕ) :
    ((unif Ω).ex fun ω => {σ | ahead (!d) σ = j ∧ s.Twinned (B ω) l d σ}.ncard) ≤
      (net.size q * net.size q : ℕ) * chance W := by
  have behind {σ z} (h : s.ComesFrom d l σ z) : net.Open s.table (!d) σ := open_iff.2 (by have := h.1; omega)
  by_cases forward : net.Forward C d j
  · -- The entry before the new one and the first entry of the old path leave one possible answer.
    have thin := thin_points (net := net) hs.bounded
    have pairs := Set.ncard_prod.trans_le (Nat.mul_le_mul (thin (!d) (r - j)) (thin d (j - l)))
    refine le_trans (Law.ex_mono _ fun ω => Nat.cast_le.2 ?_) (ex_ncard_le _ pairs chance_nonneg fun p _ =>
      hB.pr_step_le (d := d) (j := j) (fun σ y => ahead (!d) σ = j ∧ net.point (!d) σ = p.1 ∧
        ∃ ν, s.Twin d l σ y ν ∧ net.point d ((net.move s.table !d)^[l] ν) = p.2) (fun _ _ => And.left) ?_ (absurd forward))
    · refine le_trans (ncard_le_mul
        (fun p => {σ | ahead (!d) σ = j ∧ net.Open (B ω) d σ ∧ 0 < ahead (!d) σ ∧ net.point (!d) σ = p.1})
        le_rfl ?_ fun p _ => Set.ncard_le_one_iff_subsingleton.2 fun σ ⟨level, o, pos, eq⟩ τ ⟨level', o', _, eq'⟩ =>
          net.eq_of_points o.1 pos o'.1 (o.same_point o' (hB.batch ω).rounds (level'.trans level.symm)) (eq.trans eq'.symm))
        (Nat.mul_one _).le
      rintro σ ⟨level, o, ν, twin⟩
      have ⟨_, same, _, _, z, a, b⟩ := twin
      obtain ⟨tip, first⟩ := hs.valid.iterate_move b.1
      have o' := open_of_tip_eq tip.symm (by omega)
      have := ahead_not d σ
      have := ahead_not d ((net.move s.table !d)^[l] ν)
      exact ⟨(_, _), ⟨⟨⟨slot_point (behind a).1 (by rw [Bool.not_not]; omega), (behind a).2⟩, slot_point o'.1 (by omega), o'.2⟩,
        σ, o, level, rfl, ν, twin, rfl⟩, level, o, (behind a).1, rfl⟩
    · rintro - σ y σ' y' ⟨-, back, ν, ⟨two, same, -, front, z, a, b⟩, first⟩
        ⟨-, back', ν', ⟨two', same', -, front', z', a', b'⟩, first'⟩ eq
      obtain rfl := net.eq_of_points (by omega) (behind a).1 (by omega) eq (back.trans back'.symm)
      have := (hs.valid.iterate_move b.1).2
      have := (hs.valid.iterate_move b'.1).2
      obtain rfl := b.eq b' hs.valid (net.eq_of_points (by omega) (b.pos hs.valid) (by omega) (first.trans first'.symm)
        (by rw [b.2.2, b'.2.2, ← a.2.2, a'.2.2]))
      exact net.word_next_injective two (congrArg (·.2.2) (front.trans front'.symm))
  · -- The old path leaves one possible entry.
    have w := net.width.resolve_right (forward ∘ .inl)
    refine le_trans (Law.ex_mono _ fun ω => Nat.cast_le.2 ?_)
      (ex_ncard_le _ (ncard_pairs (net := net) hs.bounded d j) chance_nonneg fun ν _ =>
      hB.pr_step_le (d := d) (j := j) (fun σ y => ahead (!d) σ = j ∧ s.Twin d l σ y ν) (fun _ _ => And.left) (absurd · forward)
        fun _ _ _ _ _ h h' => h.2.eq h'.2 hs.valid w)
    refine le_trans (ncard_le_mul
      (fun ν => {σ | net.Open (B ω) d σ ∧ ahead (!d) σ = j ∧ s.Twin d l σ (net.answer (B ω) (net.point d σ)) ν})
      le_rfl ?_ fun ν _ => Set.ncard_le_one_iff_subsingleton.2 fun σ ⟨o, level, h⟩ τ ⟨o', level', h'⟩ =>
        (h.eq h' hs.valid w (o.same_back o' (hB.batch ω).rounds (level'.trans level.symm))).1) (Nat.mul_one _).le
    rintro σ ⟨level, o, ν, twin⟩
    have ⟨_, same, o', _, z, _, b⟩ := twin
    exact ⟨ν, ⟨⟨by have := ahead_not d σ; have := ahead_not d ν; omega, o', behind b⟩, σ, o, level, twin⟩, o, level, twin⟩

/-- An entry at a chosen point can only make a twin, and an entry at a random point first has to hit the chain. -/
theorem ex_suspect (d : Bool) (j : ℕ) :
    ((unif Ω).ex fun ω => {σ | ahead (!d) σ = j ∧ s.Suspect C (B ω) d σ}.ncard) ≤
      (net.size q * net.size q : ℕ) * chance W := by
  by_cases chosen : ∃ z ∈ C, net.Slot d j z
  · obtain ⟨z, mem, slot⟩ := chosen
    refine (hB.ex_twinned hs (l := 2) (by omega) d j).trans'
      (Law.ex_mono _ fun ω => Nat.cast_le.2 (Set.ncard_mono fun σ ⟨level, h⟩ => ⟨level, h.resolve_left ?_⟩))
    rintro ⟨o, random, -⟩
    have slot' := slot_point (net := net) o.1 level
    exact random (point_unique (hB.batch ω).rounds ((hB.batch ω).chosen z mem).1 o.2 (slot.1.trans slot'.1.symm)
      (fun _ => slot.sign_eq slot') ▸ mem)
  · refine le_trans (Law.ex_mono _ fun ω => Nat.cast_le.2 (Set.ncard_mono ?_))
      (ex_ncard_le (fun σ ω => net.Open (B ω) d σ) (ncard_pair_ends hs.valid hs.bounded d j) chance_nonneg fun σ h => ?_)
    · rintro σ ⟨level, ⟨o, -, two⟩ | ⟨o, -, -, -, -, -, z, a, -⟩⟩
      exacts [⟨⟨level, two⟩, o⟩, ⟨⟨level, a.1⟩, o⟩]
    · exact pr_le_of_witness chance_nonneg fun _ _ o =>
        (Law.pr_mono _ fun _ => And.right).trans (hB.pr_point_le fun mem => chosen ⟨_, mem, slot_point o.1 h.1⟩)

/-- **Each new entry causes at most `8 m² / |W|` accidents in expectation.** -/
theorem ex_accidents : ∃ more : Ω → ℕ, ((unif Ω).ex fun ω => more ω) ≤ J.card * (8 * net.size q ^ 2 * chance W) ∧
    ∀ ω, s.Lucky C (B ω) → (s.add C (B ω)).accidents ≤ s.accidents + more ω := by
  let twins (ω) := {p : Bool × Vertex r K X | s.Twinned (B ω) 1 p.1 p.2}
  let suspects (ω) := {p : Bool × Vertex r K X | s.Suspect C (B ω) p.1 p.2}
  refine ⟨fun ω => (twins ω).ncard + 3 * (suspects ω).ncard, ?_, fun ω lucky => ?_⟩
  · have twinned := hB.ex_ncard_slots (P := fun ω => s.Twinned (B ω) 1) (fun _ _ _ => And.left) (hB.ex_twinned hs le_rfl)
    have suspect := hB.ex_ncard_slots (P := fun ω => s.Suspect C (B ω)) (fun _ _ _ h => h.elim And.left And.left)
      (hB.ex_suspect hs)
    simp only [twins, suspects, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Law.ex_add, Law.ex_const_mul] at twinned suspect ⊢
    linarith
  · have doubled := ncard_le_add (S := {z | (s.add C (B ω)).Doubled z}) (A := {z | s.Doubled z}) le_rfl (ncard_le_add
      (ncard_le_of_image (S := twins ω ∪ suspects ω) (fun p => net.point p.1 (net.move (B ω) p.1 p.2))
        (Set.ncard_union_le ..) le_rfl)
      (ncard_le_of_image (S := suspects ω) (fun p => net.point (!p.1) ((net.move s.table !p.1)^[2] p.2)) le_rfl le_rfl) le_rfl)
      fun _ => (hB.batch ω).doubled_cases hs.toSound lucky
    have crossed : (s.crossed C (B ω)).card ≤ (suspects ω).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_mono fun p hp => .inl (Finset.mem_filter.1 hp).2
    have : (s.add C (B ω)).crossings = s.crossings + (s.crossed C (B ω)).card := rfl
    simp only [accidents]
    omega

end Random
end SixRounds.Birthday.State
