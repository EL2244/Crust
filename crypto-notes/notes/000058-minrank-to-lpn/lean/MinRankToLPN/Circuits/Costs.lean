import PlainMinRank.Attackers.Circuits
import MinRankToLPN.Conventions.Robust
import Shared.Complexity.Circuit.Degree

/-!
# The cost of the reduction

Once its coins are fixed, each hybrid step is a polynomial map of constant degree from a challenge to an instance of LPN. Both have
polynomial length, so the map has a circuit of polynomial size, however large the objects in between may be. This is the only place
where gates are counted.
-/

noncomputable section
namespace MinRankToLPN
open Complexity Cryptography PlainMinRank

/-- After a map of constant degree, the attackers of `𝒟` are circuits of size `S` times a polynomial in `q` and in the length of their
input. -/
def Costs (𝒞 : Circuits) (𝒟 : Tests) (q S d : ℕ) : Prop :=
  ∀ D ∈ 𝒟.attackers, ∀ (X : Type) [Bits X] (f : X → ℕ → F2), ∀ k > 0, DegLE f k →
    𝒞.Accepts (S * (q * (len X + 2) ^ k) ^ d) fun x => D (f x)

variable {𝒞 : Circuits} {𝒟 : Tests} {q S T d d' : ℕ} {ε : ℝ}

theorem Costs.mono (h : Costs 𝒞 𝒟 q S d) (hq : 0 < q) (le : d ≤ d') : Costs 𝒞 𝒟 q S d' := fun D hD X _ f k pos hf =>
  (h D hD X f k pos hf).mono (Nat.mul_le_mul_left S (Nat.pow_le_pow_right (Nat.mul_pos hq (by positivity)) le))

/-- Classical and quantum circuits can both be run side by side. -/
theorem accepts_both {X : Type} [Bits X] {φ ψ : X → ℝ} (h : 𝒞.Accepts S φ) (h' : 𝒞.Accepts S ψ) :
    𝒞.Accepts (2 * S + 4 * len X + 15) fun x => φ x * ψ x := by
  rcases 𝒞 with _ | ⟨G, hG, advice⟩ <;> obtain ⟨D, hD, rfl⟩ := h <;> obtain ⟨D', hD', rfl⟩ := h'
  · exact ⟨_, (hD.mul hD').mono (by omega), funext fun x => by by_cases e : D x = 1 <;> simp [e, F2.mul_eq_one_iff]⟩
  · have gate : HasCirc (fun p : F2 × F2 => p.1 * p.2) 1 :=
      ⟨1, le_rfl, _, .gate (· * ·) .start (.inl ⟨.inl (), rfl⟩) (.inl ⟨.inr (), rfl⟩), fun _ => .inl rfl⟩
    refine ⟨_, ((hD.prod hG.contains hD').map hG.contains gate).mono (by simp only [len_prod, len_F2]; omega), funext fun x => ?_⟩
    simp only [Law.pr_map, F2.mul_eq_one_iff]
    exact (Law.pr_prod_and _ _ _ _).symm

theorem Costs.twice (h : Costs 𝒞 𝒟 q S d) (hS : 0 < S) (large : 10 ≤ q) : Costs 𝒞 (twice 𝒟) q S (d + 1) := by
  rintro D (hD | ⟨D, hD, D', hD', rfl⟩) X _ f k pos hf
  · exact h.mono (by omega) d.le_succ D hD X f k pos hf
  have part (σ : ℕ → ℕ) : DegLE (fun x n => f x (σ n)) k := hf.linearMap (LinearMap.funLeft F2 F2 σ)
  refine (accepts_both (h D hD X _ k pos (part _)) (h D' hD' X _ k pos (part _))).mono ?_
  have base : 10 * (len X + 2) ≤ q * (len X + 2) ^ k := Nat.mul_le_mul large (Nat.le_self_pow pos.ne' _)
  have : 0 < S * (q * (len X + 2) ^ k) ^ d := Nat.mul_pos hS (Nat.pow_pos (by omega))
  rw [pow_succ, ← mul_assoc S]
  generalize S * (q * (len X + 2) ^ k) ^ d = T at this
  exact le_trans (by nlinarith [Nat.mul_le_mul_right (len X) this, Nat.zero_le (len X)]) (Nat.mul_le_mul_left T base)

theorem Costs.afterDegree (h : Costs 𝒞 𝒟 q S d) (e : ℕ) : Costs 𝒞 (afterDegree e 𝒟) q S ((e + 1) * d) := by
  rintro _ ⟨D, hD, n, p, hp, rfl⟩ X _ f k pos hf
  have degree := (hp.mono e.le_succ).comp (f := fun x (i : Fin n) => f x i) fun j => hf.linearMap (LinearMap.proj j.1.val)
  refine (h D hD X _ _ (by positivity) degree).mono (Nat.mul_le_mul_left S ?_)
  rw [pow_mul _ (e + 1) d, mul_pow q _ (e + 1), pow_mul']
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_self_pow e.succ_ne_zero q)) d

variable {X : Type} [AddCommGroup X] [Bits X] [LinearBits X] {μ ν : Law X}

/-- What fools circuits fools these attackers. -/
theorem Costs.near (h : Costs 𝒞 𝒟 q S d) (hard : 𝒞.Indist μ ν T ε) (le : S * (q * (len X + 2)) ^ d ≤ T) : 𝒟.Near ε μ ν := by
  rintro D hD a ⟨ℓ, c, ha⟩
  have inputs : DegLE (fun x : X => bitsEquiv X x) 1 := degLE_pi.2 DegLE.bit
  have degree : DegLE a 1 := ((inputs.linearMap (F2.linearMap (ℓ.comp (bitsEquiv X).symm.toAddMonoidHom))).add (DegLE.const c)).congr
    fun x => by simp [ha]
  exact Circuits.indist_iff.1 hard _ ((h D hD X a 1 one_pos degree).mono (by rwa [pow_one]))

/-- Conversely, every circuit is such an attacker. -/
theorem indist_of_near (hS : 0 < S) (large : 10 ≤ q) (short : len X ≤ q ^ d) (h : ∀ 𝒟, Costs 𝒞 𝒟 q S (d + 3) → 𝒟.Near ε μ ν) :
    𝒞.Indist μ ν S ε := Circuits.indist_iff.2 fun φ hφ => by
  let place (i : Idx X) : ℕ := Fintype.equivFin _ i
  let read (y : ℕ → F2) : X := (bitsEquiv X).symm fun i => y (place i)
  let write : X →+ ℕ → F2 := .mk' (fun x n => ∑ i with place i = n, bit i x) fun x y => funext fun n => by
    simp only [LinearBits.bit_add, Finset.sum_add_distrib, Pi.add_apply]
  have inverse (x : X) : read (write x) = x := (bitsEquiv X).symm_apply_eq.2 <| funext fun i =>
    Finset.sum_eq_single_of_mem i (by simp) fun j hj ne =>
      (ne ((Fintype.equivFin _).injective (Fin.ext (Finset.mem_filter.1 hj).2))).elim
  let 𝒟 : Tests := ⟨{fun y => φ (read y)}, Set.singleton_nonempty _, by rintro _ rfl y; exact hφ.bounded _⟩
  suffices Costs 𝒞 𝒟 q S (d + 3) by simpa only [inverse] using h 𝒟 this _ rfl write ⟨write, 0, fun _ => (add_zero _).symm⟩
  rintro _ rfl Y _ f k pos hf
  have circuit : HasCirc (fun y => read (f y)) (len X * ((len Y + 1) ^ k * (k + 2))) := .of_bits fun i =>
    (hf.linearMap (LinearMap.proj (place i))).hasCirc.congr fun y => bit_bitsEquiv_symm i _
  refine (hφ.comp circuit).mono ?_
  have power : k + 1 ≤ (len Y + 2) ^ k := Nat.lt_pow_self (by omega)
  have monomials : (len Y + 1) ^ k ≤ (len Y + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  have base := Nat.mul_le_mul_right ((len Y + 2) ^ k) large
  have hq : q ≤ q * (len Y + 2) ^ k := Nat.le_mul_of_pos_right q (by omega)
  generalize q * (len Y + 2) ^ k = B at base hq
  have hX : len X ≤ B ^ d := short.trans (Nat.pow_le_pow_left hq d)
  have gates : len X * ((len Y + 1) ^ k * (k + 2)) ≤ B ^ (d + 2) :=
    (Nat.mul_le_mul hX (Nat.mul_le_mul (show _ ≤ B by omega) (show _ ≤ B by omega))).trans_eq (by ring)
  have : B ^ d ≤ B ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : S ≤ S * B ^ (d + 2) := Nat.le_mul_of_pos_right S (Nat.pow_pos (by omega))
  have : B ^ (d + 2) ≤ S * B ^ (d + 2) := Nat.le_mul_of_pos_left _ hS
  calc _ ≤ S * B ^ (d + 2) * 14 := by omega
    _ ≤ S * B ^ (d + 2) * B := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end MinRankToLPN
