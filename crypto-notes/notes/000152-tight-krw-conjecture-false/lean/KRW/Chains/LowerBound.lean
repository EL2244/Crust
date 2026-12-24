import KRW.Chains.Basic
import KRW.Chains.Khrapchenko
import KRW.Encryption.Security
import Shared.Complexity.Boolean.Spira

/-!
# A chain is as hard as a parity (Proposition 10.3)

A formula with `N² / 4` leaves can do without one share. A chain with one share missing can be simulated from its last ciphertext.
So the formula would break the encryption.
-/

noncomputable section

namespace KRW.Chain

open Complexity Finset Measure

variable {N l t : ℕ} {M : Measure}

/-- The share that an input bit belongs to. -/
def shareOf : ChainBit N l t → Option (Fin N)
  | .R i _ _ | .ν i => some i
  | _ => none

/-- A chain made from a ciphertext `(Y, Z)` and shares `σ` of zero. The matrix `Z` is added to every link from the `j`-th on. -/
def simulate (j : Fin N) (σ : Fin N → Share l t) (c : Ciphertext (Fin l) (Fin t)) : ChainBit N l t → Bool :=
  assemble c.1 σ fun i => mask c.1 (Fin.partialSum σ i.succ) + if j.val < i + 1 then c.2 else 0

/-- Outside share `j`, this is the consistent chain that has the unknown key and plaintext added to share `j`. -/
theorem simulate_eq (j : Fin N) (σ : Fin N → Share l t) (Y : Matrix (Fin l) (Fin t) F2) (s : Share l t) (v : ChainBit N l t)
    (hv : shareOf v ≠ some j) : ofShares Y (σ + Pi.single j s) v = simulate j σ (Y, mask Y s) v := by
  cases v with
  | Y => rfl
  | R i | ν i => simp [ofShares, simulate, assemble, show i ≠ j by simpa [shareOf] using hv]
  | Z i => simp only [ofShares, simulate, assemble, partialSum_add_single, Fin.val_succ, mask_add, apply_ite (mask Y), mask_zero]

theorem computes_simulate (hl : l ≤ t) (j : Fin N) (σ : Fin N → Share l t) : M.Computes (2 * lg t + 5) (simulate j σ) := by
  have hd : 0 ≤ 2 * lg t + 5 := by positivity
  have asBool {f : Ciphertext (Fin l) (Fin t) → F2} (h : M.Computes (2 * lg t + 5) f) :
      M.Computes (2 * lg t + 5) fun c => decide (f c = 1) := h.proj_comp _ (isProj_decide .id)
  refine .pi hd fun v => ?_
  cases v with
  | Y a c => exact asBool (((Computes.proj IsProj.id.fst).entry a c).mono hd)
  | R i r a => exact .const hd (decide ((σ i).1 r a = 1))
  | ν i => exact .const hd (decide ((σ i).2 = 1))
  | Z i r c =>
    have masked := (Computes.matMul (M := M) (α := Ciphertext (Fin l) (Fin t)) (b := lg t) (by simpa using lg_mono hl)
      (.const le_rfl (Fin.partialSum σ i.succ).1) (.proj IsProj.id.fst)).add_const ((Fin.partialSum σ i.succ).2 • 1)
    exact asBool (((masked.add ((Computes.proj (IsProj.ite (j.val < i + 1) IsProj.id.snd (.const 0))).mono masked.nonneg)).entry
      r c).mono (by linarith))

/-- A uniform consistent chain with the value `μ`. -/
def randomChain (N l t : ℕ) [NeZero N] (μ : F2) : Law (ChainBit N l t → Bool) :=
  (unif (Matrix (Fin t) (Fin l) F2 × Matrix (Fin l) (Fin t) F2)).bind fun ω => (sharing (Fin N) (ω.1, μ)).map (ofShares ω.2)

theorem chain_of_mem_randomChain [NeZero N] (μ : F2) (x : ChainBit N l t → Bool) (hx : x ∈ (randomChain N l t μ).support) :
    chain N l t x = decide (μ = 1) := by
  obtain ⟨ω, -, hx⟩ := Law.mem_support_bind.1 hx
  obtain ⟨σ, hσ, rfl⟩ := Law.mem_support_map.1 hx
  rw [chain_ofShares, sum_of_mem_sharing hσ]

/-- To a formula that ignores share `j`, a random chain looks exactly like one that is simulated from a random ciphertext. -/
theorem pr_randomChain [NeZero N] {G : DeMorganFormula (ChainBit N l t)} {j : Fin N}
    (h : DependsOn G.eval {v | shareOf v ≠ some j}) (μ : F2) : (randomChain N l t μ).pr (G.eval · = true) =
      ((unif (ZeroSum (Fin N) (Share l t))).bind fun σ => (encryption l t μ).map (simulate j σ.1)).pr (G.eval · = true) := by
  simp only [randomChain, encryption, sharing_eq j, Law.pr, Law.ex_bind, Law.ex_map, ex_law]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun σ => Law.pr_congr _ fun ω => Bool.eq_iff_iff.1 (h (simulate_eq j σ.1 ω.2 (ω.1, μ)))

/-- Spira's theorem: a formula can be rebalanced to a depth that is logarithmic in its size. -/
theorem decides_of_size_le {ι : Type} [Finite ι] {G : DeMorganFormula ι} {b : ℝ} (h : lg G.size ≤ b) :
    depth.Decides (4 * b + 4) (G.eval · = true) := by
  obtain ⟨F, -, shallow, same⟩ := InFormula.balance (f := G.eval) ⟨G, le_two_pow_ceil h, le_rfl, rfl⟩
  have shallow : (F.depth : ℝ) ≤ 4 * ⌈b⌉₊ := by exact_mod_cast shallow
  exact decides_iff_formula.2 ⟨F, same, shallow.trans (by linarith [Nat.ceil_lt_add_one ((lg_nonneg _).trans h)])⟩

/-- **Proposition 10.3.** If formulas of size `N²` cannot break the encryption, then a chain needs more than `N² / 4` leaves. -/
theorem _root_.KRW.chain_is_slow_to_open : ChainIsSlowToOpen := by
  obtain ⟨C, secure⟩ := encryption_indist
  refine ⟨C + 11, fun u t N ht hN deep => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have := Nat.two_pow_pos u
  by_contra! small
  obtain ⟨G, hG, size⟩ := exists_size_eq (chain N (2 ^ u) t)
  -- Remove one share from the formula, and keep an advantage of `1/2`.
  obtain ⟨j, G', size', ignores, advantage⟩ :=
    exists_remove_block (randomChain N (2 ^ u) t 1) (randomChain N (2 ^ u) t 0) shareOf G
    (fun x hx => by rw [hG, chain_of_mem_randomChain 1 x hx]; rfl) fun x hx => by rw [hG, chain_of_mem_randomChain 0 x hx]; rfl
  have half : √G.size / Fintype.card (Fin N) ≤ 1 / 2 := by
    have : 4 * (G.size : ℝ) ≤ N ^ 2 := by rw [size]; exact_mod_cast small
    rw [Fintype.card_fin, div_le_iff₀ (by positivity), Real.sqrt_le_left (by positivity)]
    linarith
  have shallow := decides_of_size_le (G := G') (b := 2 * lg N) (by simpa using lg_le_of_le_pow (show G'.size ≤ N ^ 2 by omega))
  -- On simulated chains, a formula that shallow has an advantage of at most `1/4`.
  have simulated := Indist.bind (unif (ZeroSum (Fin N) (Share (2 ^ u) t))) fun σ _ =>
    (secure .depth u t (by omega) (by omega)).map (computes_simulate (by omega) j σ.1)
  have quarter := simulated _ <| shallow.mono <| by
    rw [lg_mul (by omega) (by omega)] at deep
    push_cast at deep
    linarith [one_le_lg (show 2 ≤ t by omega), lg_nonneg N, mul_nonneg C.cast_nonneg (lg_nonneg N)]
  rw [pr_randomChain ignores, pr_randomChain ignores] at advantage
  linarith

end KRW.Chain
