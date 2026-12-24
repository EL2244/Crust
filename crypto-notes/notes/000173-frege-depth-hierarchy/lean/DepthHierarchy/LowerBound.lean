import DepthHierarchy.LowerBound.Defender
import DepthHierarchy.Adversary.Ordering
import DepthHierarchy.Switching
/-!
# The separating formulas can be defended against narrow gates (Lemma 15.3)

Undo the `d + 1` lifts, last first. Each projection turns one level into trees, and what is left is the ordering principle,
which has an adversary. The files `Sequent`, `Res` and `Frege` in the folder `LowerBound` show that a short refutation would catch
the resulting defender.
-/
namespace DepthHierarchy
open ProofSystems LK

/-- Renaming the variables is undone by a projection. -/
theorem ThreeCNF.Renamed.exists_projection {W : Type} {τ : ThreeCNF} {name : τ.Var → W} {Φ : CNF W} (R : τ.Renamed name Φ) :
    ∃ σ : Projection W τ.Var, σ.Preserves Φ τ.toCNF := by
  let σ : Projection W τ.Var := Function.extend name (fun v => .lit (v, true)) fun _ => .const true
  have named (π v b) : (name v, b) ∈ σ.pull π ↔ (v, b) ∈ π := by
    simp only [Projection.mem_pull, σ, R.injective.extend_apply, Image.Is, Bool.true_beq]
  refine ⟨σ, fun π hπ => ⟨?_, fun C hC => ?_⟩⟩
  · rintro ⟨w, b⟩
    by_cases h : ∃ v, name v = w
    · obtain ⟨v, rfl⟩ := h
      rw [negate_mk, named, named]
      exact hπ.one_value (v, b)
    · simp only [Projection.mem_pull, negate_mk, σ, Function.extend_apply' _ _ _ h, Image.Is]
      rintro rfl
      simp
  · obtain ⟨c, rfl⟩ := (R.mem_iff C).1 hC
    obtain ⟨l, hl, safe⟩ := hπ.safe _ (τ.clause_mem c)
    exact ⟨_, List.mem_map_of_mem hl, by rwa [negate_mk, named]⟩

/-- The union bound has room for `2^(n+1)` formulas. -/
private theorem union_bound_room {k n : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n) : 2 ^ (n + 1) * (k * (8 * n) * (8 * n)) < 2 ^ (8 * n) := by
  have small : n < 2 ^ n := Nat.lt_two_pow_self
  calc 2 ^ (n + 1) * (k * (8 * n) * (8 * n))
      ≤ 2 ^ (n + 1) * (2 ^ n * (8 * 2 ^ n) * (8 * n)) := by gcongr; omega
    _ < 2 ^ (n + 1) * (2 ^ n * (8 * 2 ^ n) * (8 * 2 ^ n)) := by gcongr
    _ = 2 ^ (4 * n + 7) := by ring
    _ ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Lemma 15.3.** -/
theorem separating_defensible {W : Type} {d k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {name} {Φ : CNF W}
    (R : (separating d k n).Renamed name Φ) : Defensible Φ (d + 1) k (2 ^ (n + 1)) (4 * n) := by
  intro 𝒟 few deep
  have room := union_bound_room hn hkn
  let h := 8 * n
  let D := k * h
  have hh : 1 ≤ h := by omega
  have hD : k ≤ D := Nat.le_mul_of_pos_right k hh
  have few := (Defender.layers_few (k := k)).trans few
  have narrow := fun g (_ : g ∈ (Defender.layers k 𝒟).gates) => Defender.layers_narrow (k := k) (𝒟 := 𝒟) g
  -- The bottom gates are trees of height `k`.
  obtain ⟨σ, hσ⟩ := R.exists_projection
  have E₀ := Evaluation.initial (C := Defender.layers k 𝒟) σ hσ (Defender.layers_shallow hk)
  -- The last lift has `k` shares, and undoing it turns the next level into trees of height `D`.
  have last := switches_few_shares (S := 2 ^ (n + 1)) (liftTimes (D * h) (2 ^ 14 * D) (OP (D * h)) d) hk hh le_rfl le_rfl
    ((Nat.mul_le_mul_left _ (hD.trans (Nat.le_mul_of_pos_right D hh))).trans_lt room)
  obtain ⟨E₁⟩ := E₀.extend few narrow (by rw [Nat.one_mul]; exact last) hD
  -- The other `d` lifts have `D h` shares, and take care of the other `d` levels.
  obtain ⟨E⟩ := E₁.descend few narrow (fun τ => by
    rw [Nat.one_mul]
    exact (switches_many_shares τ (hk.trans hD) hh le_rfl le_rfl room).mono (Nat.le_mul_of_pos_left h hk)) d
  -- The adversary for the ordering principle can answer `4 n` of the trees at a time.
  obtain ⟨H, S⟩ := OP.consistent (D * h)
  refine ⟨Defender.ofEvaluation E S ?_ (by rwa [Nat.add_comm])⟩
  exact (Nat.le_div_iff_mul_le (by omega)).2 (le_of_eq (by simp only [h]; ring))

end DepthHierarchy
