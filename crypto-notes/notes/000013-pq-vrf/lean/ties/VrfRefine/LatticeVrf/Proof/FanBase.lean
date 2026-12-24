import VrfRefine.LatticeVrf.Proof.Parts
import VrfRefine.LatticeVrf.Proof.Ct
import Vrf.Lattice.Proof.Moves.Parts
/-! # Small facts on arrays and words -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open Aeneas.Std.WP
theorem aset_get {T : Type} [Inhabited T] {N : Usize} (s : Std.Array T N) (i : Usize) (x : T) (hi : i.val < N.val) (u : ℕ) :
    (Std.Array.set s i x).val[u]! = if u = i.val then x else s.val[u]! := by
  have : i.val < s.val.length := by rw [s.property]; exact hi
  split_ifs with h
  · simp [h, List.getElem!_eq_getElem?_getD, List.getElem?_set_self this]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
theorem get_repeat {T : Type} [Inhabited T] (N : Usize) (x : T) {u : ℕ} (h : u < N.val) : (Array.repeat N x).val[u]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]
theorem get_snoc {T : Type} [Inhabited T] (l : List T) (x : T) (u : ℕ) : (l ++ [x])[u]! = if u = l.length then x else l[u]! := by
  rcases lt_trichotomy u l.length with h | h | h
  · rw [if_neg h.ne]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [h]
  · rw [if_neg h.ne']; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (show (l ++ [x]).length ≤ u by simp; omega),
      List.getElem?_eq_none h.le]
theorem icast_val {a b : IScalarTy} (x : IScalar a) (h : IScalar.min b ≤ x.val ∧ x.val ≤ IScalar.max b) : (IScalar.cast b x).val = x.val := by
  simpa [lift] using IScalar.cast_inBounds_spec b x h
theorem and64_low (x m : I64) {k : ℕ} (hk : k < 64) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ 64 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ 64 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 64 : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl
theorem forall_lt_succ {p : ℕ → Prop} {n : ℕ} : (∀ u < n + 1, p u) ↔ (∀ u < n, p u) ∧ p n := Nat.forall_lt_succ_right
theorem deg256 : ring.DEGREE.val = 256 := by simp [ring.DEGREE]
/-- Enters the body of a loop on a range. -/
macro "enter_body " f:ident e:ident : tactic => `(tactic| (unfold $f; rw [nextOf] at $e:ident; simp only [$e:ident, bind_tc_ok]))
/-- h(j, τ) as a sum. -/
theorem odds_eq (c : R) {τ m j : ℕ} (hm : 256 = τ * m) (hj : j < τ) :
    (odds c j τ : ℤ) = ∑ n ∈ Finset.range m, at' c (j + n * τ) % 2 := by
  have lt {n} (hn : n < m) : j + n * τ < 256 := by
    have : (n + 1) * τ ≤ 256 := by rw [hm, mul_comm]; exact Nat.mul_le_mul_left _ hn
    rw [add_mul] at this; omega
  have e : ∀ n ∈ Finset.range m, at' c (j + n * τ) % 2 = if at' c (j + n * τ) % 2 = 1 then 1 else 0 := fun n _ => by
    split_ifs <;> omega
  rw [Finset.sum_congr rfl e, Finset.sum_boole, odds, Nat.cast_inj]
  symm
  refine Finset.card_bij (fun n hn => ⟨j + n * τ, lt (by simp at hn; exact hn.1)⟩) ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn
    simpa [at', lt hn.1] using hn.2
  · intro a _ b _ h
    have : a * τ = b * τ := by simpa using h
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.mod_eq_of_lt hj] at hu
    have e : j + u.val / τ * τ = u.val := by rw [← hu.1]; exact Nat.mod_add_div' _ _
    refine ⟨u.val / τ, ?_, Fin.ext e⟩
    simp only [Finset.mem_filter, Finset.mem_range, e]
    exact ⟨Nat.div_lt_of_lt_mul (hm ▸ u.isLt), by simpa [at'] using hu.2⟩
theorem at_poly {ty} (c : Elt ty) {n : ℕ} (h : n < 256) : at' (poly c) n = (c.val[n]!).val := by simp only [at', dif_pos h]; rfl
end VrfRefine.LatticeVrf
