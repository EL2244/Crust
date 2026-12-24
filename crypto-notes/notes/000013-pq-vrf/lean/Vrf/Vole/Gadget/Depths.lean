import Vrf.Vole.Gadget.Main
import Vrf.Vole.Gadget.Proof.Stock
/-! # The tables are exact for all depths from 7 to 22

There are enough irreducible polynomials of each degree, so the search for moduli succeeds, and distinct ones are coprime. -/
namespace Vrf.Vole.Crt
open Polynomial Vrf.Math

/-- The word w serves a group of depth d. -/
def Serves (d w : ℕ) : Prop := irreducible w ∧ 2 ^ d ≤ w ∧ w < 2 ^ d + 200 ∧ w < 2 ^ (d + 1)
theorem Serves.log2 {d w} (h : Serves d w) : w.log2 = d :=
  (Nat.log2_eq_iff (by have := h.2.1; have := Nat.two_pow_pos d; omega)).2 ⟨h.2.1, h.2.2.2⟩
theorem count_mul_le (d : ℕ) (l : List ℕ) : l.count d * d ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.count_cons, List.sum_cons]; split <;> simp_all [add_mul] <;> omega
theorem moduli_serve (l : List ℕ) (hl : ∀ d ∈ l, 7 ≤ d ∧ d ≤ 22) (hs : l.sum ≤ 128) :
    List.Forall₂ Serves l (moduli l) ∧ (moduli l).Nodup := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.nil, .nil⟩
  | append_singleton l d ih =>
    obtain ⟨f, n⟩ := ih (fun x hx => hl x (by simp [hx])) (by simp at hs; omega)
    have hd := hl d (by simp)
    obtain ⟨nd, len, ok⟩ := stock_good d (List.mem_range'_1.2 (by omega))
    have few : ((moduli l).filter (·.log2 = d)).length = l.count d := by
      clear n; generalize moduli l = m at f
      clear hl hs ih
      induction f with
      | nil => rfl
      | cons a _ ih => rw [List.filter_cons, List.count_cons, a.log2]; split <;> simp_all
    obtain ⟨x, hx, new⟩ : ∃ x ∈ stock d, 2 ^ d + x ∉ moduli l := by
      by_contra! all
      have := (List.subperm_of_subset (l₂ := (moduli l).filter (·.log2 = d)) (nd.map (add_right_injective (2 ^ d))) fun w hw => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        have := ok x hx
        exact List.mem_filter.2 ⟨all x hx, decide_eq_true (Serves.log2 ⟨this.2.2, by omega, by omega, by omega⟩)⟩).length_le
      rw [List.length_map, len, few] at this
      have c := count_mul_le d (l ++ [d])
      simp only [List.count_append, List.count_singleton_self] at c
      exact absurd ((Nat.le_div_iff_mul_le (by omega)).2 (c.trans hs)) (by omega)
    have kx := ok x hx
    have e : moduli (l ++ [d]) = moduli l ++
        [((List.range' (2 ^ d) (2 ^ d)).find? fun w => !(moduli l).contains w && irreducible w).getD 0] := List.foldl_append ..
    rcases h : (List.range' (2 ^ d) (2 ^ d)).find? fun w => !(moduli l).contains w && irreducible w with _ | w
    · exact absurd (List.find?_eq_none.1 h (2 ^ d + x) (List.mem_range'_1.2 (by omega))) (by simp [new, kx.2.2])
    obtain ⟨p, m, least⟩ := List.find?_range'_eq_some.1 h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at p
    have m := List.mem_range'_1.1 m
    have le : w ≤ 2 ^ d + x := by_contra fun c => by simpa [new, kx.2.2] using least (2 ^ d + x) (by omega) (by omega)
    rw [e, h, Option.getD_some]
    exact ⟨List.rel_append f (.cons ⟨p.2, m.1, by omega, by omega⟩ .nil), List.nodup_append.2 ⟨n, by simp, by
      rintro a ha _ hb rfl; exact p.1 (List.mem_singleton.1 hb ▸ ha)⟩⟩
theorem coprime_words {v w : ℕ} (hv : 2 ≤ v) (hw : 2 ≤ w) (iv : irreducible v) (iw : irreducible w) (n : v ≠ w) :
    IsCoprime (poly v) (poly w) := (irreducible_poly hv iv).coprime_iff_not_dvd.2 fun d => n (poly_injective
  (eq_of_monic_of_associated (poly_isMonicOfDegree (by omega)).monic (poly_isMonicOfDegree (by omega)).monic
    ((irreducible_poly hv iv).associated_of_dvd (irreducible_poly hw iw) d)))
theorem exact_depths {τ : ℕ} (d : Fin τ → ℕ) (h : ∀ i, 7 ≤ d i ∧ d i ≤ 22) (lo : 8 ≤ ∑ i, d i) (hi : ∑ i, d i ≤ 128) :
    (ofDepths d).Exact ∧ Nat.card (ofDepths d).Chal = 2 ^ ∑ i, d i := by
  obtain ⟨f, n⟩ := moduli_serve (List.ofFn d) (List.forall_mem_ofFn_iff.2 h) (by rwa [List.sum_ofFn])
  have len : (moduli (List.ofFn d)).length = τ := by rw [← f.length_eq, List.length_ofFn]
  have s (i : Fin τ) : Serves (d i) ((moduli (List.ofFn d)).getD i 0) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simpa using f.get (i := i) (by simp) (by omega)
  have two (i : Fin τ) : 128 ≤ (moduli (List.ofFn d)).getD i.val 0 :=
    (Nat.pow_le_pow_right two_pos (h i).1).trans (s i).2.1
  have e (i) : d i - 1 + 1 = d i := by have := h i; omega
  have mo (i : Fin τ) : (poly ((moduli (List.ofFn d)).getD i.val 0)).IsMonicOfDegree (d i) :=
    (s i).log2 ▸ poly_isMonicOfDegree (by have := two i; omega)
  refine ⟨atPlaces_exact _ _ _ _ (fun i => (e i).symm ▸ mo i) (fun i j ne => ?_) (fun i k => ?_) (by simp only [e]) lo hi, ?_⟩
  · refine coprime_words (by have := two i; omega) (by have := two j; omega) (s i).1 (s j).1 fun q => ne (Fin.ext ?_)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at q
    exact n.getElem_inj_iff.1 q
  · rcases (by decide +kernel : ∀ k, (places k).modulus = 505 ∨ (places k).modulus ≠ 0 ∧ (places k).modulus.log2 < 7) k with q | q
    · rw [q]
      refine coprime_words (by have := two i; omega) (by omega) (s i).1 (by decide +kernel) fun q => ?_
      have a := (s i).log2; have b := (s i).2.2.1
      rw [q] at a b; rw [← a] at b; revert b; decide +kernel
    · refine (irreducible_poly (by have := two i; omega) (s i).1).coprime_iff_not_dvd.2 fun v => ?_
      have := natDegree_le_of_dvd v (poly_isMonicOfDegree q.1).monic.ne_zero
      rw [(mo i).natDegree_eq, (poly_isMonicOfDegree q.1).natDegree_eq] at this
      have := h i; omega
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]
    simp [e]
theorem sum_depth {τ b : ℕ} (h : 0 < τ) : ∑ i, depth τ b i = b := by
  have : ∑ i : Fin τ, (if i.val < b % τ then 1 else 0) = b % τ := by
    rw [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt, min_eq_right (Nat.mod_lt _ h).le]
  simp only [depth, Finset.sum_add_distrib, this]
  simp [Nat.div_add_mod]
theorem depths : Depths := by
  refine ⟨fun _ d h lo hi => (exact_depths d h lo hi).1, fun τ b h1 h2 lo hi => ?_⟩
  have p : 0 < τ := by omega
  have := exact_depths (depth τ b) (fun i => ?_) (by rwa [sum_depth p]) (by rwa [sum_depth p])
  · rwa [sum_depth p] at this
  have a : 7 ≤ b / τ := (Nat.le_div_iff_mul_le p).2 h1
  have c := Nat.div_add_mod b τ
  have : b / τ ≤ 22 := Nat.div_le_of_le_mul (by omega)
  unfold depth
  split
  · refine ⟨by omega, by_contra fun n => ?_⟩
    rw [show b / τ = 22 by omega] at c; omega
  · omega
end Vrf.Vole.Crt
