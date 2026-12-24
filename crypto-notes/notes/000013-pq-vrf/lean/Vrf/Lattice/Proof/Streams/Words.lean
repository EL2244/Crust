import Vrf.Lattice.Proof.Streams.Plan
import Vrf.Math.Streams.Swap
/-! # Words of a stream -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset Function
variable {L : ℕ}

theorem ofDigits_ofFn (b : ℕ) : ∀ {n : ℕ} (f : Fin n → ℕ), Nat.ofDigits b (List.ofFn f) = ∑ i, f i * b ^ i.val
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.ofFn_succ, Nat.ofDigits_cons, ofDigits_ofFn b, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
/-- A word is the number whose digits are its bytes. -/
theorem word_eq (s : Stream L) {start size : ℕ} (u : Fin size → Fin 256)
    (h : ∀ k : Fin size, ∃ l : start + k < L, s ⟨_, l⟩ = u k) : word s start size = finFunctionFinEquiv u := by
  rw [word, ofDigits_ofFn, finFunctionFinEquiv_apply]
  exact sum_congr rfl fun k _ => by obtain ⟨l, e⟩ := h k; rw [dif_pos l, e]
theorem word_lt (s : Stream L) (start size : ℕ) : word s start size < 256 ^ size := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := List.ofFn fun k : Fin size =>
    if h : start + k < L then (s ⟨start + k, h⟩).val else 0) (by norm_num) (by
      simp only [List.forall_mem_ofFn_iff]; intro k; split_ifs; exacts [Fin.isLt _, by norm_num])
  rwa [List.length_ofFn] at this
theorem word_congr {s s' : Stream L} {start size : ℕ} (h : ∀ k : Fin L, start ≤ k.val → k.val < start + size → s k = s' k) :
    word s start size = word s' start size := by
  unfold word
  congr 2; funext k
  split_ifs with l
  · rw [h ⟨_, l⟩ (by simp) (by simp)]
  · rfl
theorem byte_word (s : Stream L) {start size e : ℕ} (he : e < size) (l : start + e < L) (hs : start + size ≤ L) :
    Fin.ofNat 256 (word s start size / 256 ^ e) = s ⟨_, l⟩ := by
  rw [word_eq s (fun k => s ⟨start + k, by omega⟩) fun k => ⟨by omega, rfl⟩]
  exact Fin.ext ((finFunctionFinEquiv_symm_apply_val _ (⟨e, he⟩ : Fin size)).symm.trans (by rw [Equiv.symm_apply_apply]))
theorem word_of_bytes (s : Stream L) {start size x : ℕ} (hx : x < 256 ^ size)
    (h : ∀ e < size, ∃ l : start + e < L, s ⟨_, l⟩ = Fin.ofNat 256 (x / 256 ^ e)) : word s start size = x := by
  rw [word_eq s (finFunctionFinEquiv.symm ⟨x, hx⟩) fun k => by
    obtain ⟨l, e⟩ := h k k.isLt
    exact ⟨l, e.trans (Fin.ext (finFunctionFinEquiv_symm_apply_val ⟨x, hx⟩ k).symm)⟩, Equiv.apply_symm_apply]

theorem words : Words := by
  intro L n start size hL hd rest
  let e : (Σ i, Fin (size i)) → Fin L := fun x => ⟨start x.1 + x.2, by have := hL x.1; omega⟩
  have he : Injective e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h : start i + a = start j + b := congrArg Fin.val h
    obtain rfl : i = j := by_contra fun c => by have := hd c; omega
    exact congrArg _ (Fin.ext (by omega))
  refine (Swap.places e he).exact (read := fun _ u i => (finFunctionFinEquiv fun k => u ⟨i, k⟩).val) ?_ ?_ fun _ => ?_
  · intro s u; funext k
    simp only [rest, blank]
    split_ifs with c
    · rfl
    · exact extend_apply' _ _ _ fun ⟨x, hx⟩ => c ⟨x.1, by rw [← hx]; simp [e]⟩
  · intro s u; funext i
    exact word_eq _ _ fun k => ⟨_, he.extend_apply u s ⟨i, k⟩⟩
  · have : each n (fun i => anyWord (size i)) = (unif (∀ i, Fin (256 ^ size i))).map fun v i => (v i).val := by
      rw [← Subgaussian.pi_eq_each]; unfold anyWord; rw [Subgaussian.pi_map]
      congr 1; ext v; simp [Subgaussian.pi_apply, ENNReal.prod_inv_distrib fun _ _ _ _ _ => .inl (show (256 : ENNReal) ^ _ ≠ 0 by simp)]
    rw [this, ← unif_map_equiv ((Equiv.piCurry fun (i : Fin n) (_ : Fin (size i)) => Fin 256).trans
      (Equiv.piCongrRight fun _ => finFunctionFinEquiv)), PMF.map_comp]
    rfl
end Vrf.Lattice.Streams
