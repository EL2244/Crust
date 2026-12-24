import ProofWarden.SealedOracleSoundness
import ProofWarden.AdaptiveZeroKnowledge
import CorrelatedAgreementBound
import ExceptionalChallengeCount
import JohnsonCounting

/-! Lemma 1, soundness for an arbitrary table with no hypothesis on the code beyond an arithmetic certificate, and the P1 signer parameters. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Polynomial
namespace WardenIop
open Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
variable {X : Type} [Fintype X] {n a b ng D : ℕ} (K : Circ F X a ng) (e : Ix X n a b ≃ Fin (D + 1))
local notation "W" => Ix X n a b → F

/-- the word as a polynomial; e gives the degree of each coordinate -/
def poly (q : W) : F[X] := ∑ i, C (q i) * Polynomial.X ^ (e i : ℕ)
lemma poly_eval (q : W) (x : F) : (poly e q).eval x = ev (fun i => e i) x q := by
  simp [poly, ev, eval_finset_sum, mul_comm]
lemma poly_deg (q : W) : (poly e q).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (e i).2)
lemma poly_coeff (q : W) (i) : (poly e q).coeff (e i) = q i := by
  simp [poly, coeff_X_pow, Fin.val_inj]
lemma poly_of (p : F[X]) (hp : p.natDegree ≤ D) : poly e (fun i => p.coeff (e i)) = p := by
  rw [poly, e.sum_comp fun j : Fin (D + 1) => C (p.coeff j) * Polynomial.X ^ (j : ℕ),
    Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * Polynomial.X ^ j)]
  exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

variable {Dm : Type} [Fintype Dm] (pt : Dm → F) (Uf Um : Dm → F)

lemma eq_of_agree (hpt : Function.Injective pt) (q q' : W) (S : Finset Dm) (hS : D < #S)
    (h : ∀ j ∈ S, ev (fun i => e i) (pt j) q = ev (fun i => e i) (pt j) q') : q = q' := by
  have : poly e q = poly e q' := eq_of_natDegree_lt_card_of_eval_eq' _ _ (S.image pt)
    (fun x hx => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hx; rw [poly_eval, poly_eval, h j hj])
    (by rw [card_image_of_injective _ hpt]; exact (max_le (poly_deg e q) (poly_deg e q')).trans_lt hS)
  funext i; rw [← poly_coeff e q, this, poly_coeff]

/-- the pairs that equal the table at A or more points -/
def tableList (A : ℕ) : Finset (W × W) :=
  univ.filter fun p => A ≤ #{j | ev (fun i => e i) (pt j) p.1 = Uf j ∧ ev (fun i => e i) (pt j) p.2 = Um j}

/-- Lemma 1(a), the Johnson bound -/
theorem list_bound (hpt : Function.Injective pt) (A : ℕ) (hA : D ≤ A) :
    (#(tableList e pt Uf Um A) : ℤ) * (A ^ 2 - Fintype.card Dm * D) ≤ Fintype.card Dm * (A - D) := by
  rcases (tableList e pt Uf Um A).eq_empty_or_nonempty with h | h
  · rw [h]; simp only [card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (by omega)
  have := h.to_subtype
  rw [← Fintype.card_coe]
  refine LeafProofGame.johnson (fun p : tableList e pt Uf Um A =>
    {j | ev (fun i => e i) (pt j) p.1.1 = Uf j ∧ ev (fun i => e i) (pt j) p.1.2 = Um j}) A D
    (fun p => (mem_filter.1 p.2).2) fun p p' hne => ?_
  by_contra hc
  refine hne (Subtype.ext (Prod.ext (eq_of_agree e pt hpt _ _ _ (not_le.1 hc) fun j hj => ?_)
    (eq_of_agree e pt hpt _ _ _ (not_le.1 hc) fun j hj => ?_))) <;>
  · simp only [mem_inter, mem_filter, mem_univ, true_and] at hj
    simp only [hj.1.1, hj.1.2, hj.2.1, hj.2.2]

/-- Lemma 1(b), outside the exceptional set of mutual correlated agreement -/
theorem list_member (hpt : Function.Injective pt) (A : ℕ) (hA : D < A) (l : F)
    (hl : ¬ ∃ p, CorrAgreeCount.Bad pt Um Uf D A l p) (q : W)
    (hq : A ≤ #{j | ev (fun i => e i) (pt j) q = Um j + l * Uf j}) :
    ∃ p ∈ tableList e pt Uf Um A, q = p.2 + l • p.1 ∧ ∀ j, ev (fun i => e i) (pt j) q = Um j + l * Uf j →
      ev (fun i => e i) (pt j) p.1 = Uf j ∧ ev (fun i => e i) (pt j) p.2 = Um j := by
  obtain ⟨p0, p1, d0, d1, h⟩ := not_not.1 fun hn =>
    hl ⟨poly e q, poly_deg e q, by simpa only [poly_eval] using hq, hn⟩
  have h' : ∀ j, ev (fun i => e i) (pt j) q = Um j + l * Uf j →
      ev (fun i => e i) (pt j) (fun i => p1.coeff (e i)) = Uf j ∧
      ev (fun i => e i) (pt j) (fun i => p0.coeff (e i)) = Um j := fun j hj => by
    rw [← poly_eval, ← poly_eval, poly_of e _ d0, poly_of e _ d1]
    exact (h j (by rwa [poly_eval])).symm
  refine ⟨(fun i => p1.coeff (e i), fun i => p0.coeff (e i)),
    mem_filter.2 ⟨mem_univ _, hq.trans (card_le_card fun j hj => ?_)⟩,
    eq_of_agree e pt hpt _ _ _ (hA.trans_le hq) fun j hj => ?_, h'⟩
  · exact mem_filter.2 ⟨mem_univ _, h' j (mem_filter.1 hj).2⟩
  · have hj := (mem_filter.1 hj).2
    rw [map_add, map_smul, (h' j hj).1, (h' j hj).2, hj]; rfl

/-- probability that the verifier accepts although q is not the fold of a valid member of the list, with canonical
messages, that equals the table wherever q agrees with it -/
def cheat (A t : ℕ) (P : Strat F) (Q : Ch F → W) : ℝ :=
  avgL (n+1) fun r => avgL n fun zs => avg fun zl => avg fun η => avgL a fun es =>
    avg fun lam => avgJ t fun J : Fin t → Dm =>
      let c : Ch F := ⟨r, zs, zl, η, es, lam⟩
      K.Accept (fun i => e i) c (fun j => pt (J j)) ⟨P.msg c, Q c, fun j => Uf (J j), fun j => Um (J j)⟩ ∧
      ¬ ∃ p ∈ tableList e pt Uf Um A, K.Valid p.1 ∧ K.Canon c (P.msg c) p.1 p.2 ∧ Q c = p.2 + lam • p.1 ∧
        ∀ j, ev (fun i => e i) (pt j) (Q c) = Um j + lam * Uf j →
          ev (fun i => e i) (pt j) p.1 = Uf j ∧ ev (fun i => e i) (pt j) p.2 = Um j

/-- Soundness for an arbitrary table, given only an arithmetic certificate for the code. -/
theorem table_soundness (hpt : Function.Injective pt) (A m B H : ℕ) (hA : D < A) (hn : A ≤ Fintype.card Dm)
    (hc : CorrAgreeCount.Cert (Fintype.card Dm) D A m B H) (t : ℕ) (P : Strat F) (Q : Ch F → W) :
    cheat K e pt Uf Um A t P Q
      ≤ #(tableList e pt Uf Um A) * (((n+1) + 2*n + 4 + (ng+3) + 2*a + 1) / Fintype.card F)
        + (CorrAgreeCount.bound (Fintype.card Dm) D A B H / Fintype.card F
          + (((A - 1 : ℕ) : ℝ) / Fintype.card Dm) ^ t) := by
  have : Nonempty Dm := Fintype.card_pos_iff.1 (by omega)
  have c0 : (0 : ℝ) < Fintype.card Dm := by exact_mod_cast Fintype.card_pos
  refine mca_fold_soundness K _ pt Uf Um _ _ _ (by positivity)
    (fun l => ∃ p, CorrAgreeCount.Bad pt Um Uf D A l p) ?_ (fun l hl q hq => ?_) t P Q
  · unfold avg ind
    rw [sum_boole]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) cpos.le
    exact CorrAgreeCount.bad_count hpt hA hn 2 m B H _ le_rfl hc.count _ fun z hz => (mem_filter.1 hz).2
  · rw [div_mul_cancel₀ _ c0.ne', Nat.cast_lt] at hq
    exact list_member e pt Uf Um hpt A hA l hl q (by omega)

/-- The P1 signer parameters: 2^256 field elements, 2^14 gates, 64 wires, 81 top coefficients, K = 193,
2,048 points, agreement on 661 of them, and 79 positions. The error is at most 2^-129. -/
theorem signer_soundness (hF : Fintype.card F = 2 ^ 256) (K : Circ F (Fin 64) 8 0)
    (e : Ix (Fin 64) 13 8 81 ≃ Fin (192 + 1)) (pt : Fin 2048 → F) (hpt : Function.Injective pt)
    (Uf Um : Fin 2048 → F) (P : Strat F) (Q : Ch F → Ix (Fin 64) 13 8 81 → F) :
    cheat K e pt Uf Um 661 79 P Q ≤ 1 / 2 ^ 129 := by
  have h1 := table_soundness K e pt Uf Um hpt 661 9 30 236 (by norm_num) (by simp)
    (by rw [Fintype.card_fin]; decide +kernel) 79 P Q
  have h2 := list_bound e pt Uf Um hpt 661 (by norm_num)
  rw [Fintype.card_fin] at h1 h2
  have h3 : (#(tableList e pt Uf Um 661) : ℝ) ≤ 21 := by
    have : #(tableList e pt Uf Um 661) ≤ 21 := by push_cast at h2; omega
    exact_mod_cast this
  rw [hF, show CorrAgreeCount.bound 2048 192 661 30 236 = 21588778 by decide +kernel] at h1
  refine h1.trans ((add_le_add_left (mul_le_mul_of_nonneg_right h3 (by positivity)) _).trans ?_)
  norm_num

/-! An instance: the field, the order of the coefficients, a circuit and a verifier. -/
abbrev F256 := GaloisField 2 256
instance : Fintype F256 := Fintype.ofFinite _

/-- one gate, which asks that bit 0 of wire 0 be 1 -/
def oneBit : Circ F256 (Fin 64) 8 0 where
  bs := Module.finBasisOfFinrankEq (ZMod 2) F256 (GaloisField.finrank 2 (by norm_num))
  M τ x i g := if τ = 0 ∧ x = 0 ∧ i = 0 ∧ g = 0 then 1 else 0
  c0 τ g := if τ ≠ 0 ∧ g = 0 then 1 else 0
  glue := Fin.elim0
  gv := Fin.elim0

lemma oneBit_sat (u : Fin 64 → F256) : oneBit.Sat 13 u ↔ oneBit.bs.repr (u 0) 0 = 1 := by
  have t : ∀ τ g, oneBit.tab τ u g = (if τ = 0 ∧ g = 0 then algebraMap (ZMod 2) F256 (oneBit.bs.repr (u 0) 0)
      else 0) + if τ ≠ 0 ∧ g = 0 then 1 else 0 := fun τ g => by
    simp only [Circ.tab, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [sum_eq_single 0, sum_eq_single 0] <;> simp +contextual [oneBit]
  simp only [Circ.Sat, t, IsEmpty.forall_iff, and_true]
  constructor
  · intro h
    have := h 0 (by norm_num)
    simp at this
    exact (algebraMap (ZMod 2) F256).injective (by simpa using this)
  · intro h g _
    by_cases hg : g = 0 <;> simp [hg, h]

/-- The hypotheses of signer_soundness and wi_all hold together, for a circuit with two witnesses and a non-witness. -/
theorem signer_instance : Fintype.card F256 = 2 ^ 256 ∧
    (∃ e : Ix (Fin 64) 13 8 81 ≃ Fin (192 + 1), ∀ i, (e (.top i) : ℕ) = 112 + i.val) ∧
    (∃ pt : Fin 2048 → F256, Function.Injective pt ∧ ∀ j, pt j ≠ 0) ∧
    (∃ Vf : Ver F256 (Fin 64) 13 8 81 79, ∀ v j, Vf.J v j ≠ 0) ∧
    ∃ c0 c1 c2 : Ix (Fin 64) 13 8 81 → F256,
      oneBit.Valid c0 ∧ oneBit.Valid c1 ∧ wires c0 ≠ wires c1 ∧ ¬ oneBit.Valid c2 := by
  have hF : Fintype.card F256 = 2 ^ 256 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 256 (by norm_num)
  have pb : ∀ u : Fin 64 → F256, Pairs (base u : Ix (Fin 64) 13 8 81 → F256) := fun u s => by simp [base]
  refine ⟨hF, ?_, ?_, ?_, base fun _ => oneBit.bs 0, base fun x => if x = 0 then oneBit.bs 0 else 0, base 0,
    ⟨(oneBit_sat _).2 (by simp [wires, base]), pb _⟩, ⟨(oneBit_sat _).2 (by simp [wires, base]), pb _⟩,
    fun h => ?_, fun h => ?_⟩
  · have e0 : Ix (Fin 64) 13 8 81 ≃ Fin (192 + 1) := Fintype.equivFinOfCardEq (by decide +kernel)
    obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair (f := fun i : Fin 81 => e0 (.top i))
      (g := fun i : Fin 81 => (⟨112 + i.val, by omega⟩ : Fin (192 + 1)))
      (fun i j h => by simpa using h) (fun i j h => by simpa [Fin.ext_iff] using h)
    exact ⟨e0.trans s, fun i => by rw [Equiv.trans_apply, hs]⟩
  · obtain ⟨f⟩ : Nonempty (Fin 2048 ↪ F256ˣ) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_units, hF, Fintype.card_fin]; norm_num)
    exact ⟨fun j => f j, Units.val_injective.comp f.injective, fun j => (f j).ne_zero⟩
  · exact ⟨⟨fun _ => ⟨List.replicate 14 0, List.replicate 13 0, 0, 0, List.replicate 8 0, 0⟩, fun _ _ => 1,
      fun _ => by simp [Ch.Len], fun _ _ _ _ => by simp⟩, fun _ _ => one_ne_zero⟩
  · exact oneBit.bs.ne_zero 0 (by simpa [wires, base] using congrFun h 1)
  · simpa [wires, base] using (oneBit_sat _).1 h.1
end
end WardenIop
#print axioms WardenIop.list_bound
#print axioms WardenIop.list_member
#print axioms WardenIop.table_soundness
#print axioms WardenIop.signer_soundness
#print axioms WardenIop.signer_instance
