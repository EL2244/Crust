import BeyondAlekhnovich.Conventions.Sums
import BeyondAlekhnovich.Conventions.Votes

/-!
# Decryption by a polynomial of constant degree

Each bit of a long string is encrypted `N` times under one LPN key. A majority vote has degree `N` in the key and gets
nearly all bits right. Each of the few wrong bits is corrected by a product of `N` short unit vectors, which become part
of the seed.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Finset

/-- The polynomial `∑ v, u_v • C v`, homogeneous of degree `N` in the seed `u`. -/
def polynomial {κ V : Type} [Fintype κ] [AddCommGroup V] [Module F2 V] {N : ℕ} (C : (Fin N → κ) → V) (u : κ → F2) : V :=
  ∑ v, (∏ t, u (v t)) • C v

variable {O κ α : Type} {N q k : ℕ}

/-- With one more variable, which is set to 1, every function of degree at most `N` is such a polynomial, and its
coefficients depend linearly on the function. -/
theorem exists_coefficients [Fintype κ] (N : ℕ) (hk : Fintype.card κ + 1 = k) :
    ∃ (coeff : ((κ → F2) → F2) →ₗ[F2] (Fin N → Fin k) → F2) (seed : (κ → F2) → Fin k → F2),
      ∀ f, DegLE f N → ∀ u, f u = polynomial (coeff f) (seed u) := by
  classical
  let e : Option κ ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hk)
  let seed (u : κ → F2) (i : Fin k) : F2 := (e.symm i).elim 1 u
  let monomial (v : Fin N → Fin k) (u : κ → F2) : F2 := ∏ t, seed u (v t)
  obtain ⟨back, inverse⟩ := (Fintype.linearCombination F2 monomial).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨coeff, rfl⟩ := back.exists_extend
  refine ⟨coeff, seed, fun f hf u => ?_⟩
  have mem : f ∈ LinearMap.range (Fintype.linearCombination F2 monomial) := by
    obtain ⟨c, hc⟩ := hf.exists_tuple
    rw [show f = ∑ T : Fin N → Option κ, c T • monVal T from funext (by simp [hc]), Fintype.range_linearCombination]
    exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨fun t => e (T t), funext fun u => by simp [monomial, seed, monVal]⟩)
  have same : combine monomial (coeff f) = f := congrArg Subtype.val (LinearMap.congr_fun inverse ⟨f, mem⟩)
  exact (congrFun same u).symm.trans (by simp [combine, polynomial, monomial, mul_comm])

/-- A vector with at most `q` ones is a sum of `q` Kronecker products of `N` short vectors. -/
theorem exists_corrections [DecidableEq O] [DecidableEq α] (pos : 0 < N) (code : O ↪ (Fin N → α)) (B : Finset O)
    (few : #B ≤ q) :
    ∃ w : Fin q → Fin N → α → F2, ∀ o, ∑ l, ∏ t, w l t (code o t) = if o ∈ B then 1 else 0 := by
  induction B using Finset.induction_on generalizing q with
  | empty => exact ⟨0, by simp [pos.ne']⟩
  | insert b B new ih =>
    rw [card_insert_of_notMem new] at few
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le_succ few)
    refine ⟨Fin.cons (fun t x => if x = code b t then 1 else 0) w, fun o => ?_⟩
    have unit : (if o = b then 1 else 0) = ∏ t, if code o t = code b t then (1 : F2) else 0 :=
      F2.prod_eq_ite _ _ (by simp [← funext_iff, code.injective.eq_iff])
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hw, ← unit]
    by_cases h : o = b <;> simp [h, new]

variable [Fintype O]

/-- The errors `e` spoil at most `q` of the votes. -/
def FewSpoiledVotes (q : ℕ) (e : O × Fin N → F2) : Prop := #{o | N ≤ 2 * #{t | e (o, t) ≠ 0}} ≤ q

theorem pr_spoiled_le {η : ℝ} (hη : 0 ≤ η) (rare : Fintype.card O * (2 ^ N * η ^ ((N + 1) / 2)) ≤ 1 / 2) (q : ℕ) :
    ((bernoulliBits (O × Fin N) η).pr fun e => ¬FewSpoiledVotes q e) ≤ 1 / 2 ^ q := by
  rw [bernoulliBits, Law.iid, Law.pi_uncurry, Law.pr_map]
  exact le_trans (Law.pr_mono _ fun e h => Nat.le_of_not_le h) (pr_many_le (pr_half_wrong_le hη) univ rare q)

/-- The message `s` is a polynomial in a short seed, and the coefficients are an efficient function of the
ciphertext. -/
theorem exists_decoder [Fintype κ] (pos : 0 < N) (short : Fintype.card O ≤ q ^ N) (hk : Fintype.card κ + q * (N * q) + 1 = k) :
    ∃ M : (κ → O × Fin N → F2) × (O × Fin N → F2) → (Fin N → Fin k) → O → F2, DegLE M N ∧
      ∀ g key e (s : O → F2), FewSpoiledVotes q e → ∃ u, s = polynomial (M (g, combine g key + e + fun p => s p.1)) u := by
  classical
  obtain ⟨code⟩ : Nonempty (O ↪ (Fin N → Fin q)) := Function.Embedding.nonempty_of_card_le (by simpa using short)
  obtain ⟨coeff, seed, expand⟩ := exists_coefficients (κ := κ ⊕ Fin q × Fin N × Fin q) (k := k) N (by simpa using hk)
  let decode (c : (κ → O × Fin N → F2) × (O × Fin N → F2)) (o : O) (u : κ ⊕ Fin q × Fin N × Fin q → F2) : F2 :=
    (majority fun t => c.2 (o, t) + ∑ i, u (.inl i) * c.1 i (o, t)) + ∑ l, ∏ t, u (.inr (l, t, code o t))
  have voting : DegLE (majority (ι := Fin N)) N := .of_card_le (by simp) _
  have inCiphertext (o : O) : DegLE (fun c => decode c o) N :=
    degLE_pi.2 fun u => (voting.comp_affine (by fun_prop)).add (.const _)
  have inSeed (c) (o : O) : DegLE (decode c o) N := (voting.comp_affine (by fun_prop)).add
    (.sum _ fun l _ => (DegLE.prod univ (d := fun _ => 1) fun t _ => DegLE.apply _).mono (by simp))
  refine ⟨fun c v o => coeff (decode c o) v,
    degLE_pi.2 fun v => degLE_pi.2 fun o => degLE_pi.1 ((inCiphertext o).linearMap coeff) v, fun g key e s few => ?_⟩
  obtain ⟨w, corrects⟩ := exists_corrections pos code {o | (majority fun t => e (o, t) + s o) ≠ s o} <|
    le_trans (card_le_card fun o ho => mem_filter.2 ⟨mem_univ o, by_contra fun h => (mem_filter.1 ho).2 (majority_eq h _)⟩) few
  refine ⟨seed (Sum.elim key fun x => w x.1 x.2.1 x.2.2), funext fun o => ?_⟩
  have entry (c u) : polynomial (fun v o => coeff (decode c o) v) (seed u) o = decode c o u := by
    rw [expand _ (inSeed c o) u]
    simp only [polynomial, Finset.sum_apply, Pi.smul_apply]
  rw [entry]
  have decrypt (t : Fin N) : combine g key (o, t) + e (o, t) + s o + ∑ i, key i * g i (o, t) = e (o, t) + s o := by
    rw [show combine g key (o, t) = ∑ i, key i * g i (o, t) by simp [combine], add_assoc _ _ (s o), add_add_cancel_middle]
  simp only [decode, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, decrypt, corrects, mem_filter, mem_univ, true_and]
  generalize (majority fun t => e (o, t) + s o) = b
  generalize s o = b'
  revert b b'
  decide

end BeyondAlekhnovich
