import DepthHierarchy.Switching.Decoding
import Shared.Probability.Uniform
/-!
# Nobody can find a disguised row (Lemma 14.4, Steps 2 and 5)

Suppose that each filled uncolored row could equally well be any of `M` rows that look the same to the DNF. Then the `k` literals
of a term hit it with probability at most `k / M`, and the decoder rarely succeeds. But a long path lets the decoder succeed whenever
the patterns are right. So long paths are rare.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Classical
variable {V W Table Ω : Type} {M k h : ℕ}

/-- The probability that a random function has prescribed values on `U`. -/
theorem pr_agree [Finite Table] [NeZero M] (U : Finset Table) (u₀ : Table → Fin M) :
    (unif (Table → Fin M)).pr (fun u => ∀ X ∈ U, u X = u₀ X) = (1 / M) ^ U.card := by
  rw [unif_pi, Law.pr_pi_forall_mem _ U fun X m => m = u₀ X]
  simp only [pr_unif_eq, Fintype.card_fin, Finset.prod_const]

namespace Layout
variable {τ : CNF V} {F : DNF W}

/-- `ρ u` is a projection in which the uncolored row of each table `X` has the place `u X` among `M` rows. Its place is disguised
from the variable `w` if `w` is a fixed constant, or lies in one of those rows and shows the pattern `κ X` when its row is a decoy. -/
def Disguised (L : Layout τ W Table) (ρ : (Table → Fin M) → Projection W V) (κ : Table → Fin 10) (w : W) : Prop :=
  (∃ c, ∀ u, ρ u w = .const c) ∨
    ∃ m l, ∀ u, ρ u w = if u (L.home w) = m then .lit l else .const (L.bit w (κ (L.home w)))

variable {L : Layout τ W Table}

section
variable {ρ : (Table → Fin M) → Projection W V} {κ : Table → Fin 10} {w : W}

/-- What the decoder sees depends only on the rows that it has found. -/
theorem Disguised.fill_eq (disguised : L.Disguised ρ κ w) {U : Finset Table} {u u₀} (agree : ∀ X ∈ U, u X = u₀ X) :
    L.fill (ρ u) κ U w = L.fill (ρ u₀) κ U w := by
  rcases disguised with ⟨c, hc⟩ | ⟨m, l, hm⟩
  · simp only [fill, hc]
  · by_cases found : L.home w ∈ U
    · simp only [fill, hm, agree _ found]
    · by_cases here : u (L.home w) = m <;> by_cases here₀ : u₀ (L.home w) = m <;> simp [fill, hm, here, here₀, found]

/-- A variable lies in the uncolored row for only one of its places. -/
theorem Disguised.one_place [NeZero M] (disguised : L.Disguised ρ κ w) : ∃ m, ∀ u x, ρ u w = .lit x → u (L.home w) = m := by
  rcases disguised with ⟨c, hc⟩ | ⟨m, l, hm⟩
  · exact ⟨0, fun u x image => by simp [hc] at image⟩
  · exact ⟨m, fun u x image => by_contra fun elsewhere => by simp [hm, elsewhere] at image⟩

/-- Each step of the decoder is an answer 0, an answer 1 or a hit, and a hit has probability at most `k / M`. -/
theorem pr_finds_le [Finite Table] [NeZero M] (narrow : F.WidthAtMost k) (disguised : ∀ t ∈ F, ∀ l ∈ t, L.Disguised ρ κ l.1)
    (n g : ℕ) (U : Finset Table) (π : Set (Literal V)) (u₀ : Table → Fin M) :
    (unif (Table → Fin M)).pr (fun u => (∀ X ∈ U, u X = u₀ X) ∧ L.Finds (ρ u) κ F n g U π) ≤
      (1 / M) ^ U.card * (3 ^ n * (k / M) ^ g) := by
  have nothing (n : ℕ) (U : Finset Table) (π) (u₀ : Table → Fin M) :
      (unif (Table → Fin M)).pr (fun u => (∀ X ∈ U, u X = u₀ X) ∧ L.Finds (ρ u) κ F n 0 U π) ≤
        (1 / M) ^ U.card * (3 ^ n * (k / M) ^ 0) := by
    refine ((Law.pr_mono _ fun _ h => h.1).trans (pr_agree U u₀).le).trans (le_mul_of_one_le_right (by positivity) ?_)
    rw [pow_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  induction n generalizing g U π u₀ with
  | zero =>
    rcases g with _ | g
    · exact nothing _ _ _ _
    · exact (Law.pr_eq_zero _ fun _ h => Nat.succ_ne_zero g h.2).le.trans (by positivity)
  | succ n ih =>
    rcases g with _ | g
    · exact nothing _ _ _ _
    -- The rows found so far determine the first compatible term, and the next query.
    have same_first (u) (agree : ∀ X ∈ U, u X = u₀ X) :
        firstTerm τ (L.fill (ρ u) κ U) F π = firstTerm τ (L.fill (ρ u₀) κ U) F π :=
      firstTerm_congr fun t ht l hl => (disguised t ht l hl).fill_eq agree
    rcases first : firstTerm τ (L.fill (ρ u₀) κ U) F π with _ | t
    · refine (Law.pr_eq_zero _ ?_).le.trans (by positivity)
      rintro u ⟨agree, t, ht, -⟩
      simp [same_first u agree, first] at ht
    have disguised := disguised t (firstTerm_mem first)
    let Hit (l : Literal W) (u : Table → Fin M) := (∀ X ∈ U, u X = u₀ X) ∧ L.home l.1 ∉ U ∧ (∃ x, ρ u l.1 = .lit x) ∧
      L.Finds (ρ u) κ F n g (insert (L.home l.1) U) π
    let Answer (b : Bool) (u : Table → Fin M) := (∀ X ∈ U, u X = u₀ X) ∧
      L.Finds (ρ u) κ F n (g + 1) U ((nextQuery (L.fill (ρ u₀) κ U) π t).elim π fun y => insert (y, b) π)
    have hit : ∀ l ∈ t.toFinset, (unif (Table → Fin M)).pr (Hit l) ≤ (1 / M) ^ (U.card + 1) * (3 ^ n * (k / M) ^ g) := by
      intro l hl
      by_cases found : L.home l.1 ∈ U
      · exact (Law.pr_eq_zero _ fun _ h => h.2.1 found).le.trans (by positivity)
      obtain ⟨m, place⟩ := (disguised l (List.mem_toFinset.1 hl)).one_place
      rw [← Finset.card_insert_of_notMem found]
      refine (Law.pr_mono _ ?_).trans (ih g _ π fun X => if X ∈ U then u₀ X else m)
      rintro u ⟨agree, -, ⟨x, image⟩, finds⟩
      refine ⟨fun X hX => ?_, finds⟩
      rcases Finset.mem_insert.1 hX with rfl | hX
      · rw [ite_eq_right found, place u x image]
      · rw [ite_eq_left hX, agree X hX]
    have width : (t.toFinset.card : ℝ) ≤ k := Nat.cast_le.2 (t.toFinset_card_le.trans (narrow t (firstTerm_mem first)))
    calc _ ≤ (unif _).pr (fun u => ∃ l ∈ t.toFinset, Hit l u) + (unif _).pr (fun u => ∃ b, Answer b u) := by
          refine Law.pr_le_add _ ?_
          rintro u ⟨agree, t', ht', step⟩
          obtain rfl : t = t' := by simpa [same_first u agree, first] using ht'
          rcases step with ⟨X, hX, new, finds⟩ | ⟨y, b, query, finds⟩
          · obtain ⟨l, hl, image, rfl⟩ := mem_met.1 hX
            exact .inl ⟨l, List.mem_toFinset.2 hl, agree, new, image, finds⟩
          · rw [nextQuery_congr fun l hl => (disguised l hl).fill_eq agree] at query
            exact .inr ⟨b, agree, by rwa [query]⟩
      _ ≤ k * ((1 / M) ^ (U.card + 1) * (3 ^ n * (k / M) ^ g)) + Fintype.card Bool * ((1 / M) ^ U.card * (3 ^ n * (k / M) ^ (g + 1))) :=
          add_le_add ((Law.pr_exists_mem_le_card_mul _ _ hit).trans (mul_le_mul_of_nonneg_right width (by positivity)))
            (Law.pr_exists_le_card_mul_const _ fun b => ih _ _ _ _)
      _ = _ := by rw [Fintype.card_bool]; push_cast; ring

end

variable [Finite Table] [Finite Ω] [Nonempty Ω]

/-- The random projection `ρ` hides its uncolored rows from `F` among `M` decoys of any chosen patterns `κ`: there are symmetries of
the sample space that move these rows to any of `M` places, and disguise the place from every variable of `F`. -/
def Hides (L : Layout τ W Table) (ρ : Ω → Projection W V) (F : DNF W) (M : ℕ) : Prop :=
  ∀ κ, ∃ move : (Table → Fin M) → Ω ≃ Ω, ∀ ω, ∀ t ∈ F, ∀ l ∈ t, L.Disguised (fun u => ρ (move u ω)) κ l.1

variable {ρ : Ω → Projection W V}

/-- The decoder rarely succeeds. -/
theorem Hides.pr_finds_le [NeZero M] (hides : L.Hides ρ F M) (narrow : F.WidthAtMost k) (κ) (n g : ℕ) :
    (unif Ω).pr (fun ω => L.Finds (ρ ω) κ F n g ∅ ∅) ≤ 3 ^ n * (k / M) ^ g := by
  obtain ⟨move, disguised⟩ := hides κ
  calc _ = (unif (Table → Fin M)).ex fun u => (unif Ω).pr fun ω => L.Finds (ρ (move u ω)) κ F n g ∅ ∅ :=
        ((Law.ex_congr _ fun u => pr_unif_equiv (move u) fun ω => L.Finds (ρ ω) κ F n g ∅ ∅).trans (Law.ex_const _ _)).symm
    _ = (unif Ω).ex fun ω => (unif (Table → Fin M)).pr fun u => L.Finds (ρ (move u ω)) κ F n g ∅ ∅ := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ fun ω => by simpa using Layout.pr_finds_le narrow (disguised ω) n g ∅ ∅ 0

/-- If a path meets `g` tables, then the decoder succeeds for a fraction `10⁻ᵍ` of the patterns. -/
theorem Hides.pr_path_le [NeZero M] (hides : L.Hides ρ F M) (fits : ∀ ω, L.Fits (ρ ω)) (narrow : F.WidthAtMost k) (g : ℕ) :
    (unif Ω).pr (fun ω => ∃ ts, ts.length = h ∧ Path τ (ρ ω) F ∅ ts ∧ (L.met (ρ ω) ts.flatten).card = g) * (1 / 10) ^ g ≤
      3 ^ (h + g) * (k / M) ^ g := by
  calc _ ≤ (unif Ω).ex fun ω => (unif (Table → Fin 10)).pr fun κ => L.Finds (ρ ω) κ F (h + g) g ∅ ∅ := by
        rw [Law.pr, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun ω => ?_
        split
        next long =>
          obtain ⟨ts, rfl, p, rfl⟩ := long
          obtain ⟨β, decodes⟩ := finds_of_path (fits ω) p ∅
          refine le_trans ?_ (Law.pr_mono (E := fun κ => ∀ X ∈ L.met (ρ ω) ts.flatten, κ X = β X) _ fun κ right =>
            decodes κ (fun X hX _ => right X hX) _ ∅ (by simp) (by simp))
          rw [pr_agree]
          simp
        next => exact (zero_mul _).le.trans (Law.pr_nonneg _ _)
    _ = (unif (Table → Fin 10)).ex fun κ => (unif Ω).pr fun ω => L.Finds (ρ ω) κ F (h + g) g ∅ ∅ := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ fun κ => hides.pr_finds_le narrow κ _ _

/-- **A narrow DNF from which the uncolored rows are hidden has a shallow canonical tree.** -/
theorem Hides.pr_deep_le (hides : L.Hides ρ F M) (fits : ∀ ω, L.Fits (ρ ω)) (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hM : 2 ^ 14 * k ≤ M) : (unif Ω).pr (fun ω => Deep τ (ρ ω) F h) ≤ (1 / 2) ^ h := by
  have : NeZero M := ⟨by omega⟩
  have sparse : (k / M : ℝ) ≤ 1 / 2 ^ 14 := by
    have : (2 ^ 14 * k : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_iff₀ (Nat.cast_pos.2 (by omega))]
    linarith
  let E (g : ℕ) (ω : Ω) := ∃ ts, ts.length = h ∧ Path τ (ρ ω) F ∅ ts ∧ (L.met (ρ ω) ts.flatten).card = g
  have each (g : ℕ) : (unif Ω).pr (E g) ≤ (1 / 2) ^ h * (1 / 2) ^ g := by
    by_cases many : h ≤ g * 3
    · refine le_of_mul_le_mul_right ((hides.pr_path_le fits narrow g).trans ?_) (by positivity)
      calc (3 ^ (h + g) * (k / M) ^ g : ℝ) ≤ 3 ^ (4 * g) * (1 / 2 ^ 14) ^ g := by
            gcongr 3 ^ ?_ * ?_ ^ g
            exacts [by norm_num, by omega]
        _ ≤ (1 / 2) ^ (4 * g) * (1 / 10) ^ g := by
            rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) g
        _ ≤ _ := by
            rw [← pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    · refine (Law.pr_eq_zero _ ?_).le.trans (by positivity)
      rintro ω ⟨ts, rfl, p, rfl⟩
      exact many (length_le_met (fits ω) p)
  have := Fintype.ofFinite Table
  calc _ ≤ (unif Ω).pr fun ω => ∃ g ∈ Finset.range (Fintype.card Table), E (g + 1) ω := by
        refine Law.pr_mono _ fun ω ⟨ts, length, p⟩ => ?_
        have := length_le_met (fits ω) p
        have := (L.met (ρ ω) ts.flatten).card_le_univ
        exact ⟨(L.met (ρ ω) ts.flatten).card - 1, Finset.mem_range.2 (by omega), ts, length, p, by omega⟩
    _ ≤ ∑ g ∈ Finset.range (Fintype.card Table), (1 / 2 : ℝ) ^ h * (1 / 2) ^ (g + 1) :=
        (Law.pr_exists_mem_le _ _ _).trans (Finset.sum_le_sum fun g _ => each (g + 1))
    _ ≤ _ := by
        simp only [pow_succ, ← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_le_of_le_one_right (by positivity) (by linarith [sum_geometric_two_le (Fintype.card Table)])

end Layout
end DepthHierarchy.Switching
