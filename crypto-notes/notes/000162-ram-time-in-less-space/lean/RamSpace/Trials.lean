import RamSpace.Background.Numerals
import RamSpace.Estimates

/-!
# Section 7.3: trial bounds on the time

The length of the words depends on the running time, which the simulator does not know. So it tries one bound `2 ^ L` after
another in the same space, until a trial gives an answer.
-/

namespace RamSpace

open Complexity Context

open Classical in
/-- Let `gives b x L` mean that the trial `L` gives the answer `b`. If no trial is wrong, every long trial answers, and the trial
`L` takes the space for `2 ^ L` steps on words of `O(L)` bits, then the language is decided in space `O(t^(2/3) · log² t)`. -/
theorem mem_DSPACE_of_trials {K : Lang} {t : ℕ → ℕ} (long : ∀ n, n ≤ t n) (gives : Bool → List Bool → ℕ → Prop)
    (sound : ∀ b x L, x.length + 2 ≤ 2 ^ L → gives b x L → b = decide (x ∈ K))
    (complete : ∀ x L, t x.length + 2 ≤ 2 ^ L → gives (decide (x ∈ K)) x L)
    (small : ∀ b {ι : Type} {Γ : Context ι} {x : ι → List Bool} {L : ι → ℕ}, Γ.Reads x → Γ.Computes L → Γ.Fits L →
      (∀ i, (x i).length + 2 ≤ 2 ^ L i) → (∀ c c', Γ.Fits fun i => spaceBound (2 ^ L i - 1) (c + c' * L i)) →
      Γ.Decides fun i => gives b (x i) (L i)) :
    K ∈ DSPACE fun n => ⌈(t n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t n) ^ 2⌉₊ := by
  let Γ := initial (fun x => x) fun x => ⌈(t x.length : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (t x.length) ^ 2⌉₊
  -- There is room for the trials up to `⌈log(t + 2)⌉`.
  obtain ⟨last, lt, room⟩ : ∃ last : List Bool → ℕ, (∀ x, t x.length + 2 ≤ 2 ^ last x) ∧
      ∀ c c', Γ.Fits fun x => spaceBound (2 ^ last x - 1) (c + c' * last x) :=
    ⟨_, fun x => Nat.le_pow_clog one_lt_two _, fun c c' => (spaceBound_clog c c').imp fun _ h x => h (t x.length)⟩
  have fits : Γ.Fits last := (room 2 1).of_le fun x => le_trans (by omega) (le_spaceBound (by have := lt x; omega) (by omega))
  have hx : Γ.Reads fun x => x := fits.reads_input fun x => (long _).trans (le_of_add_le_left (lt x))
  have trial (b) {ι : Type} {Δ : Context ι} {φ : ι → List Bool} (e : Δ.Extends Γ φ) {i : ι → ℕ} (hi : Δ.Computes i)
      (le : ∀ a, i a ≤ last (φ a)) (enough : ∀ a, (φ a).length + 2 ≤ 2 ^ i a) : Δ.Decides fun a => gives b (φ a) (i a) :=
    small b (hx.pull e) hi ((fits.pull e).of_le le) enough fun c c' => ((room c c').pull e).of_le fun a =>
      spaceBound_le_spaceBound (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (le a)) 1) (by gcongr; exact le a)
  -- The first trial that answers is among them, and it is found by search.
  have answers (x) : x.length + 2 ≤ 2 ^ last x ∧ (gives true x (last x) ∨ gives false x (last x)) := by
    refine ⟨(Nat.add_le_add_right (long _) 2).trans (lt x), ?_⟩
    have := complete x _ (lt x)
    generalize decide (x ∈ K) = b at this
    cases b
    exacts [.inr this, .inl this]
  obtain ⟨L, early, first⟩ : ∃ L : List Bool → ℕ, (∀ x, L x ≤ last x) ∧
      ∀ x, ∀ i ≤ L x, x.length + 2 ≤ 2 ^ i ∧ (gives true x i ∨ gives false x i) ↔ i = L x :=
    have ends (x) : ∃ i, x.length + 2 ≤ 2 ^ i ∧ (gives true x i ∨ gives false x i) := ⟨_, answers x⟩
    ⟨fun x => Nat.find (ends x), fun x => Nat.find_le (answers x), fun x i le =>
      ⟨fun h => le.antisymm (Nat.find_le h), fun h => h ▸ Nat.find_spec (ends x)⟩⟩
  have hL : Γ.Computes L := by
    refine .least _ first (fits.of_le fun x => (natSize_le_self _).trans (early x)) ?_
    have index := (Computes.var (Γ := Γ) (β := fun x => Fin (L x + 1))).finVal
    have le (p : Σ x, Fin (L x + 1)) : p.2 ≤ last p.1 := (Nat.le_of_lt_succ p.2.2).trans (early _)
    have e := ((Extends.refl (Γ := Γ)).weaken (δ := fun x => Fin (L x + 1))).comap
      (Subtype.val (p := fun p => p.1.length + 2 ≤ 2 ^ p.2.val))
    exact ((hx.weaken.length.add (.const 2)).le (index.two_pow (fits.weaken.of_le le))).and_then
      ((trial true e (index.comap _) (fun _ => le _) (·.2)).or (trial false e (index.comap _) (fun _ => le _) (·.2)))
  have found (x) := (first x _ le_rfl).2 rfl
  refine Decides.mem_DSPACE ((trial true .refl hL early fun x => (found x).1).congr fun x => ⟨fun mem => ?_, fun yes => ?_⟩)
  · exact (found x).2.resolve_right fun no => by simpa [mem] using sound _ _ _ (found x).1 no
  · simpa using sound _ _ _ (found x).1 yes

end RamSpace
