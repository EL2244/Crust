import Proof.Weil.Zeros
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-! # An upper bound for the points that a power of Frobenius moves by a given rational map -/
namespace HashToGroup.Proof.Weil
open Polynomial

/-- A bound that holds from some index on holds for all indices with a larger constant. -/
theorem absorb {p : ℕ} (hp : 0 < p) (F G : ℕ → ℕ) (C j0 : ℕ) (h : ∀ j, j0 ≤ j → F j ≤ G j + C * p ^ j) :
    ∃ C', ∀ j, F j ≤ G j + C' * p ^ j := by
  refine ⟨C + ∑ i ∈ Finset.range j0, F i, fun j => ?_⟩
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp
  rcases le_or_gt j0 j with hj | hj
  · have := h j hj
    nlinarith [Nat.zero_le ((∑ i ∈ Finset.range j0, F i) * p ^ j)]
  · have h2 : F j ≤ ∑ i ∈ Finset.range j0, F i :=
      Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    have h3 : (∑ i ∈ Finset.range j0, F i) ≤ (∑ i ∈ Finset.range j0, F i) * p ^ j :=
      Nat.le_mul_of_pos_right _ h1
    nlinarith [Nat.zero_le (C * p ^ j)]

variable {K : Type*} [Field K] {g h : K[X]}

theorem one_mem_Lsp : (1 : R2 g h) ∈ Lsp g h 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem pow_mem_Lsp {n : ℕ} {u : R2 g h} (hu : u ∈ Lsp g h n) (k : ℕ) :
    u ^ k ∈ Lsp g h (k * (n + (g.natDegree + h.natDegree))) := by
  induction k with
  | zero => simpa using one_mem_Lsp
  | succ k ih =>
    rw [pow_succ]
    exact Lsp_mono (by ring_nf; omega) (mul_mem_Lsp ih hu)

/-- The four basis elements over `K[x]`. -/
noncomputable def bas (g h : K[X]) : Fin 4 → R2 g h := ![1, ry g h, rw g h, ry g h * rw g h]

/-- The counting inequality between the unknowns and the conditions. -/
theorem count_aux (c e s : ℕ) (hs : 16 * (c + e) + 32 ≤ s) :
    4 * (s / 8) + 2 * c < s ∧
    4 * (s * (s / 8 + c) + ((s / 4 + (3 * c + e + 4)) * (e + c) + 2 * e + 3 * c) + c + 1) <
      4 * (s / 8 + 1) * ((s / 4 + (3 * c + e + 4)) * 4) := by
  refine ⟨by omega, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l = s / 8 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = s / 4 := ⟨_, rfl⟩
  rw [← hl, ← hm]
  have h1 : s < 8 * (l + 1) := by omega
  have h2 : s < 4 * (m + 1) := by omega
  have h3 : 4 * m ≤ s := by omega
  have h4 : 8 * l ≤ s := by omega
  have a1 : s * l ≤ 4 * (m + 1) * l := Nat.mul_le_mul_right _ h2.le
  have a2 : s * c ≤ 8 * (l + 1) * c := Nat.mul_le_mul_right _ h1.le
  have h5 : m ≤ 2 * (l + 1) := by omega
  have a3 : m * (e + c) ≤ 2 * (l + 1) * (e + c) := Nat.mul_le_mul_right _ h5
  have h6 : e + c ≤ l + 1 := by omega
  have a4 : (3 * c + e + 4) * (e + c) ≤ (3 * c + e + 4) * (l + 1) := Nat.mul_le_mul_left _ h6
  have h7 : 2 * (e + c) ≤ l := by omega
  nlinarith [Nat.zero_le (l * c), Nat.zero_le (l * e)]

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem bombieri (G : Good g h) (X' Y' W' D : R2 g h) : ∃ C j0 : ℕ, ∀ (j : ℕ), j0 ≤ j →
    ∀ (S : Finset (K × K × K)),
    (∀ Z ∈ S, ∃ hZ : OnY g h Z, ev hZ D ≠ 0 ∧ Z.1 ^ p ^ (2 * j) * ev hZ D = ev hZ X' ∧
      Z.2.1 ^ p ^ (2 * j) * ev hZ D = ev hZ Y' ∧ Z.2.2 ^ p ^ (2 * j) * ev hZ D = ev hZ W') →
    S.card ≤ p ^ (2 * j) + C * p ^ j := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨e1, h1⟩ := exists_Lsp X'
  obtain ⟨e2, h2⟩ := exists_Lsp Y'
  obtain ⟨e3, h3⟩ := exists_Lsp W'
  obtain ⟨e4, h4⟩ := exists_Lsp D
  choose eb hb using fun t => exists_Lsp (bas g h t)
  obtain ⟨e, he⟩ : ∃ e, e = e1 + e2 + e3 + e4 + ∑ t, eb t := ⟨_, rfl⟩
  have hX : X' ∈ Lsp g h e := Lsp_mono (by omega) h1
  have hY : Y' ∈ Lsp g h e := Lsp_mono (by omega) h2
  have hW : W' ∈ Lsp g h e := Lsp_mono (by omega) h3
  have hD : D ∈ Lsp g h e := Lsp_mono (by omega) h4
  have hB : ∀ t, bas g h t ∈ Lsp g h e := fun t => by
    have : eb t ≤ ∑ t, eb t := Finset.single_le_sum (f := eb) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    exact Lsp_mono (by omega) (hb t)
  clear h1 h2 h3 h4 hb he
  obtain ⟨c, hc⟩ : ∃ c, c = g.natDegree + h.natDegree := ⟨_, rfl⟩
  refine ⟨4 * (3 * c + e + 4) + 4 * (e + c) + 4 * c + 1, 16 * (c + e) + 32, fun j hj S hS => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = p ^ j := ⟨_, rfl⟩
  have hq : p ^ (2 * j) = s * s := by rw [hs, two_mul, pow_add]
  have hsj : 16 * (c + e) + 32 ≤ s := by
    have := Nat.lt_pow_self (n := j) hp.one_lt
    omega
  obtain ⟨hl, hcount⟩ := count_aux c e s hsj
  obtain ⟨l, hl'⟩ : ∃ l, l = s / 8 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = s / 4 + (3 * c + e + 4) := ⟨_, rfl⟩
  rw [← hl'] at hl hcount
  rw [← hM] at hcount
  let b := Module.finBasisOfFinrankEq K (Lsp g h l) (finrank_Lsp l)
  let m : Fin (4 * (l + 1)) → R2 g h := fun a => (b a : R2 g h)
  have hm : ∀ a, m a ∈ Lsp g h l := fun a => (b a).2
  have hmi : LinearIndependent K m := b.linearIndependent.map' (Lsp g h l).subtype (Submodule.ker_subtype _)
  let tw : Fin 4 → R2 g h := ![D * D, Y' * D, W' * D, Y' * W']
  have htw : ∀ t, tw t ∈ Lsp g h (e + e + c) := fun t => by
    rw [hc]
    fin_cases t
    · exact mul_mem_Lsp hD hD
    · exact mul_mem_Lsp hY hD
    · exact mul_mem_Lsp hW hD
    · exact mul_mem_Lsp hY hW
  let Gf : Fin M → Fin 4 → R2 g h := fun i t => X' ^ (i : ℕ) * D ^ (M - i) * tw t
  have hG : ∀ i t, Gf i t ∈ Lsp g h (M * (e + c) + 2 * e + 3 * c) := fun i t => by
    have := mul_mem_Lsp (mul_mem_Lsp (pow_mem_Lsp hX i) (pow_mem_Lsp hD (M - i))) (htw t)
    rw [← hc] at this
    refine Lsp_mono (le_of_eq ?_) this
    have hi : (i : ℕ) * (e + c) + (M - i) * (e + c) = M * (e + c) := by
      rw [← add_mul]; congr 1; have := i.2; omega
    omega
  let v : Fin (4 * (l + 1)) × Fin M × Fin 4 →
      Lsp g h (s * (l + c) + (M * (e + c) + 2 * e + 3 * c) + c) := fun z =>
    ⟨m z.1 ^ s * Gf z.2.1 z.2.2, by
      have := mul_mem_Lsp (pow_mem_Lsp (hm z.1) s) (hG z.2.1 z.2.2)
      rwa [← hc] at this⟩
  have hdep : ¬ LinearIndependent K v := fun hv => by
    have := hv.fintype_card_le_finrank
    rw [finrank_Lsp] at this
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  obtain ⟨dd, hd0, z0, hz0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  have hd : ∑ z, dd z • (m z.1 ^ s * Gf z.2.1 z.2.2) = 0 := by
    have := congrArg (Lsp g h _).subtype hd0
    simpa [map_sum] using this
  have hqpos : 0 < p ^ (2 * j) := pow_pos hp.pos _
  choose cc hcc using fun z => IsAlgClosed.exists_pow_nat_eq (dd z) hqpos
  let u : Fin (4 * (l + 1)) → R2 g h := fun a => ∑ i : Fin M, ∑ t, cc (a, i, t) • (rx g h ^ (i : ℕ) * bas g h t)
  have hu : ∀ a, u a ∈ Lsp g h (M + e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (Lsp_mono (by have := i.2; omega) (rx_pow_mul_mem_Lsp i (hB t)))
  let Ψ : R2 g h := ∑ a, m a * u a ^ p ^ j
  have hΨ : Ψ ∈ Lsp g h (l + s * (M + e + c) + c) := Submodule.sum_mem _ fun a _ => by
    have := mul_mem_Lsp (hm a) (pow_mem_Lsp (hu a) s)
    rw [← hc] at this
    rwa [← hs]
  have hΨ0 : Ψ ≠ 0 := fun h0 => by
    have hz := indep_pow (j := j) G (by rw [← hc, ← hs]; exact hl) m u hm hmi h0 z0.1
    have := monomials_indep (fun i t => cc (z0.1, i, t)) hz
    have h2 : cc z0 = 0 := congrFun (congrFun this z0.2.1) z0.2.2
    apply hz0
    rw [← hcc z0, h2, zero_pow hqpos.ne']
  have hzero : ∀ Z ∈ S, ∃ hZ : OnY g h Z, ev hZ Ψ = 0 := fun Z hZS => by
    obtain ⟨hZ, hD0, hx, hy, hw⟩ := hS Z hZS
    refine ⟨hZ, ?_⟩
    have hmono : ∀ (i : Fin M) (t : Fin 4),
        ev hZ (rx g h ^ (i : ℕ) * bas g h t) ^ p ^ (2 * j) * ev hZ D ^ (M + 2) = ev hZ (Gf i t) := fun i t => by
      have ht : ev hZ (bas g h t) ^ p ^ (2 * j) * ev hZ D ^ 2 = ev hZ (tw t) := by
        fin_cases t
        · simp [bas, tw, pow_two]
        · simp only [bas, tw, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, ev_ry]
          rw [← hy]; ring
        · simp only [bas, tw, Fin.reduceFinMk, Matrix.cons_val, map_mul, ev_rw]
          rw [← hw]; ring
        · simp only [bas, tw, Fin.reduceFinMk, Matrix.cons_val, map_mul, ev_rw, ev_ry]
          rw [← hw, ← hy]; ring
      have hMi : M + 2 = (i : ℕ) + (M - i) + 2 := by have := i.2; omega
      simp only [Gf, map_mul, map_pow, ev_rx]
      rw [← ht, ← hx, hMi]
      ring
    have hev := congrArg (ev hZ) hd
    simp only [map_sum, map_smul, map_zero, smul_eq_mul, map_mul, map_pow] at hev
    have key : ev hZ Ψ ^ p ^ j * ev hZ D ^ (M + 2) = 0 := by
      rw [← hev]
      simp only [Ψ, map_sum, map_mul, map_pow]
      rw [sum_pow_char_pow, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_add, ← two_mul]
      simp only [u, map_sum, map_smul, smul_eq_mul]
      rw [sum_pow_char_pow, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_pow_char_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, hcc, ← hmono i t, hs]
      ring
    rcases mul_eq_zero.1 key with h0 | h0
    · exact pow_eq_zero_iff (pow_pos hp.pos j).ne' |>.1 h0
    · exact absurd (pow_eq_zero_iff (by omega) |>.1 h0) hD0
  have hcard := card_zeros_le G hΨ hΨ0 S hzero
  rw [← hc] at hcard
  rw [hq, ← hs]
  have b1 : 4 * (s / 4) ≤ s := by omega
  have b2 : s * (4 * (s / 4)) ≤ s * s := Nat.mul_le_mul_left _ b1
  have b3 : c ≤ c * s := Nat.le_mul_of_pos_right _ (by omega)
  rw [hM] at hcard
  nlinarith

end HashToGroup.Proof.Weil
