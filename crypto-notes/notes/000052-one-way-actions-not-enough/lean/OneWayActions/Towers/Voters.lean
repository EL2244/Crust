import OneWayActions.Towers.Nested
import OneWayActions.Votes.Oracle
import Shared.LinearAlgebra.Logb

/-!
# The voters of a family of towers

A query hashes the positions of all parameters at once, with independent keys (Section 6.2). It sees positions exactly for
those parameters whose towers are too low to resist it.
-/

noncomputable section
namespace OneWayActions
open Classical

/-- The level that a query of size `s` uses. With about `2 log s` bits, collisions are rare enough for shares of `1 / s`. -/
def levelOfSize (s : ℕ) : ℕ := 2 * Nat.clog 2 s + 14

theorem le_levelOfSize (s : ℕ) : 14 ≤ levelOfSize s := Nat.le_add_left _ _

theorem two_pow_levelOfSize (s : ℕ) : 2 ^ levelOfSize s = 2 ^ 14 * (2 ^ Nat.clog 2 s) ^ 2 := by
  rw [levelOfSize, pow_add, mul_comm, pow_mul']

theorem le_two_pow_levelOfSize (s : ℕ) : 2 ^ 14 * s ^ 2 ≤ 2 ^ levelOfSize s := by
  rw [two_pow_levelOfSize]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two s) 2)

theorem two_pow_levelOfSize_le {s : ℕ} (pos : 0 < s) : 2 ^ levelOfSize s ≤ 2 ^ 16 * s ^ 2 := by
  rw [two_pow_levelOfSize]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_clog_lt_mul one_lt_two pos).le 2)).trans_eq (by ring)

/-- At this level a tower speaks of all shares down to `1 / s`. -/
theorem inv_size_large {s : ℕ} (pos : 0 < s) : 10 ^ 4 ≤ (1 / s : ℝ) ^ 2 * 2 ^ levelOfSize s := by
  rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (pow_pos (Nat.cast_pos.2 pos) 2)]
  exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num)) (le_two_pow_levelOfSize s)

namespace RandomHash
variable {Ω : Type} (h : RandomHash Ω) (ω : h.Key)

/-- A chosen member of the class of `z`. -/
def rep (z : Ω) : Ω := (⟦z⟧ : Quotient (Setoid.ker (h.hash ω))).out

theorem hash_rep (z : Ω) : h.hash ω (h.rep ω z) = h.hash ω z := Setoid.ker_apply_mk_out z

theorem rep_eq_rep {z z' : Ω} : h.rep ω z = h.rep ω z' ↔ h.hash ω z = h.hash ω z' := Quotient.out_inj.trans Quotient.eq

end RandomHash

namespace Towers
variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω)

/-! ## The positions that fit into a query -/

/-- The parameters whose encodings fit into a query of size `s`. -/
def parameters (s : ℕ) : Finset ℕ := (Finset.range s).filter fun n => T.length n ≤ s

theorem mem_parameters {s n : ℕ} : n ∈ T.parameters s ↔ T.length n ≤ s := by
  rw [parameters, Finset.mem_filter, Finset.mem_range, length]
  omega

theorem card_parameters_le (s : ℕ) : (T.parameters s).card ≤ s := (Finset.card_filter_le _ _).trans_eq (Finset.card_range s)

/-- The positions of these parameters. -/
def positions (s : ℕ) : Finset (Σ n, Ω n) := (T.parameters s).sigma fun n => @Finset.univ (Ω n) (Fintype.ofFinite _)

/-- There are far fewer positions than strings of the length of their encodings. -/
theorem card_positions_le (n : ℕ) : (T.positions (T.length n)).card ≤ 2 ^ (Complexity.poly T.degree n + n) := by
  have mono {k l : ℕ} (le : k ≤ l) : Complexity.poly T.degree k ≤ Complexity.poly T.degree l :=
    Nat.add_le_add_right (Nat.pow_le_pow_left le _) _
  have earlier (k : ℕ) (mem : k ∈ T.parameters (T.length n)) : k ≤ n := by
    rw [mem_parameters, length, length] at mem
    have := @mono n k
    omega
  have few : (T.parameters (T.length n)).card ≤ 2 ^ n :=
    (Finset.card_le_card fun k mem => Finset.mem_range.2 ((earlier k mem).trans_lt Nat.lt_two_pow_self)).trans_eq
      (Finset.card_range _)
  rw [positions, Finset.card_sigma, pow_add, mul_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k mem => ?_).trans (Nat.mul_le_mul_right _ few)
  let := Fintype.ofFinite (Ω k)
  exact (Nat.card_eq_fintype_card (α := Ω k)).ge.trans
    ((T.card_le k).trans (Nat.pow_le_pow_right two_pos (mono (earlier k mem))))

/-! ## Their hashes -/

/-- The hash that a query of size `s` applies to the positions of the parameter `n`. -/
def hashAt (s n : ℕ) : RandomHash (Ω n) :=
  if levelOfSize s ≤ (T.tower n).height then (T.tower n).level (levelOfSize s) else .identity (Ω n)

theorem separates_hashAt (s n : ℕ) : (T.hashAt s n).Separates (1 / 2 ^ levelOfSize s) := by
  rw [hashAt]
  split_ifs with low
  · exact (T.tower n).separates _ low
  · exact RandomHash.separates_identity (by positivity)

/-- The hashes for two sizes are nested. The loss is at most `s`, since the parameter fits into a query of that size. -/
theorem nested_hashAt {s s' g n : ℕ} (fits : T.length n ≤ s) (gap : levelOfSize s + 3 * g ≤ levelOfSize s')
    (apart : 8 * (levelOfSize s + 1) ≤ levelOfSize s') : (T.hashAt s n).Nested (T.hashAt s' n) (levelOfSize s) g s := by
  by_cases low : levelOfSize s' ≤ (T.tower n).height
  · rw [hashAt, hashAt, ite_eq_left low, ite_eq_left (by omega)]
    exact RandomHash.Nested.mono ((T.tower n).nested _ _ g gap apart low) ((T.loss_le n).trans (by rw [length] at fits; omega))
  · rw [show T.hashAt s' n = _ from ite_eq_right low]
    exact RandomHash.nested_identity _

/-- A key for each of the parameters. -/
abbrev Keys (s : ℕ) : Type := ∀ n : T.parameters s, (T.hashAt s n).Key

/-- The keys are independent. -/
def keys (s : ℕ) : Law (T.Keys s) := Law.pi fun n => (T.hashAt s n).keys

/-- The hash function with the keys `ω`. It leaves alone the positions that do not fit into the query. -/
def hashWith {s : ℕ} (ω : T.Keys s) (z : Σ n, Ω n) : Σ n, Ω n :=
  ⟨z.1, if fits : z.1 ∈ T.parameters s then (T.hashAt s z.1).rep (ω ⟨z.1, fits⟩) z.2 else z.2⟩

theorem hashWith_eq_hashWith {s : ℕ} (ω : T.Keys s) (n : T.parameters s) {z z' : Ω n} :
    T.hashWith ω ⟨n, z⟩ = T.hashWith ω ⟨n, z'⟩ ↔ (T.hashAt s n).hash (ω n) z = (T.hashAt s n).hash (ω n) z' := by
  simp [hashWith, RandomHash.rep_eq_rep]

theorem hashWith_hashWith {s : ℕ} (ω : T.Keys s) (z : Σ n, Ω n) : T.hashWith ω (T.hashWith ω z) = T.hashWith ω z := by
  by_cases fits : z.1 ∈ T.parameters s <;> simp [hashWith, fits, RandomHash.rep_eq_rep, RandomHash.hash_rep]

/-- Collisions are rare within one parameter, and there are none between two. -/
theorem pr_hashWith_eq_le (s : ℕ) {z z' : Σ n, Ω n} (ne : z ≠ z') :
    ((T.keys s).pr fun ω => T.hashWith ω z = T.hashWith ω z') ≤ 1 / 2 ^ levelOfSize s := by
  obtain ⟨n, z⟩ := z
  obtain ⟨n', z'⟩ := z'
  by_cases hashed : n = n' ∧ n ∈ T.parameters s
  · obtain ⟨rfl, fits⟩ := hashed
    rw [Law.pr_congr _ fun ω => T.hashWith_eq_hashWith ω ⟨n, fits⟩]
    exact (Law.pr_pi_apply (fun n : T.parameters s => (T.hashAt s n).keys) ⟨n, fits⟩ _).trans_le
      (T.separates_hashAt s n z z' fun eq => ne (eq ▸ rfl))
  · refine (Law.pr_eq_zero _ fun ω same => ?_).trans_le (by positivity)
    obtain rfl : n = n' := congrArg Sigma.fst same
    exact ne (by simpa [hashWith, show n ∉ T.parameters s from fun fits => hashed ⟨rfl, fits⟩] using same)

/-- The positions and the voters of the oracle for the towers `T`. -/
@[reducible] def hashing : Hashing where
  Position := Σ n, Ω n
  length z := T.length z.1
  upTo := T.positions
  mem_upTo := by simp [positions, mem_parameters]
  sparse z := by
    refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (T.card_positions_le z.1)) 5).trans ?_
    rw [← pow_succ', ← pow_mul, length]
    exact Nat.pow_le_pow_right two_pos (by omega)
  voters s := (T.keys s).map T.hashWith
  length_hash s π mem z := by
    obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 mem
    rfl
  separates s pos z z' ne := (T.pr_hashWith_eq_le s ne).trans <| one_div_le_one_div_of_le (by positivity) <| by
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num)) (le_two_pow_levelOfSize s)

/-- On the positions of one parameter, a voter is that parameter's hash. -/
theorem voters_map {s n : ℕ} (fits : T.length n ≤ s) :
    (T.hashing.voters s).map (fun π (z : Ω n) => π ⟨n, z⟩) =
      (T.hashAt s n).keys.map fun ω z => (⟨n, (T.hashAt s n).rep ω z⟩ : Σ n, Ω n) := by
  have mem := T.mem_parameters.2 fits
  have marginal : (T.keys s).map (· ⟨n, mem⟩) = (T.hashAt s n).keys :=
    Law.pi_map_apply (fun n : T.parameters s => (T.hashAt s n).keys) ⟨n, mem⟩
  rw [← marginal]
  exact (T.keys s).map_congr fun ω => funext fun z => by simp [hashWith, mem]

end Towers
end OneWayActions
