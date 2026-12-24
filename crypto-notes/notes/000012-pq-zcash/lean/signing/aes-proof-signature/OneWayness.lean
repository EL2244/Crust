import CountingBasics
/-! One-wayness of z -> (E_z(c0), E_z(c1)) from PRP security at three fixed points. -/
open Finset
namespace AesProofSig

lemma pr_total {C D : Type*} [Fintype C] [Fintype D] [Nonempty C] (f : C → D) :
    ∑ y, pr (fun c => f c = y) = 1 := by
  classical
  have hc : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [pr_eq_sum, ← sum_div]
  rw [sum_comm]; simp [hc]

variable {Key Blk : Type} [Fintype Key] [Fintype Blk] [DecidableEq Blk]

/-- A uniform permutation agrees with a given one at n fixed points with (M - n)!/M!. -/
theorem pr_perm {n : ℕ} (c : Fin n ↪ Blk) (σ : Equiv.Perm Blk) :
    pr (fun π : Equiv.Perm Blk => ∀ i, π (c i) = σ (c i)) = 1 / ((Fintype.card Blk).descFactorial n : ℚ) := by
  have key : ∀ y : Fin n ↪ Blk, pr (fun π : Equiv.Perm Blk => c.trans π.toEmbedding = y) =
      pr (fun π : Equiv.Perm Blk => ∀ i, π (c i) = σ (c i)) := fun y => by
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (fun i => σ (c i)) y
      (σ.injective.comp c.injective) y.injective
    rw [← pr_equiv (Equiv.mulLeft τ)]
    congr 1; funext π
    simp only [Function.Embedding.ext_iff, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Equiv.coe_mulLeft, Equiv.Perm.mul_apply, ← hτ, EmbeddingLike.apply_eq_iff_eq]
  have tot := pr_total (fun π : Equiv.Perm Blk => c.trans π.toEmbedding)
  simp only [key, sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin] at tot
  exact eq_one_div_of_mul_eq_one_right tot

section ow
variable (E : Key → Equiv.Perm Blk) (c : Fin 3 ↪ Blk) (A : Blk × Blk → Key)
/-- D2 on the oracle O: the inverter's key matches O at c0, c1. -/
def D2 (O : Equiv.Perm Blk) : Prop :=
  E (A (O (c 0), O (c 1))) (c 0) = O (c 0) ∧ E (A (O (c 0), O (c 1))) (c 1) = O (c 1)
/-- D3: it also matches at c2. -/
def D3 (O : Equiv.Perm Blk) : Prop := D2 E c A O ∧ E (A (O (c 0), O (c 1))) (c 2) = O (c 2)

lemma ow_core (hM : 4 < Fintype.card Blk) (hK : Fintype.card Key = Fintype.card Blk ^ 2) :
    pr (D2 E c A) * (1 - 4 / Fintype.card Blk) ≤ pr (fun z => D3 E c A (E z)) - pr (D3 E c A) := by
  classical
  set S := univ.filter fun y : Blk × Blk => E (A y) (c 0) = y.1 ∧ E (A y) (c 1) = y.2
  obtain ⟨M, hM'⟩ : ∃ M, Fintype.card Blk = M + 5 := ⟨Fintype.card Blk - 5, by omega⟩
  have h2 : pr (D2 E c A) ≤ S.card * (1 / ((Fintype.card Blk).descFactorial 2 : ℚ)) := by
    refine (pr_mono fun π h => ?_).trans (pr_union S _ fun y _ =>
      (pr_perm ((Fin.castLEEmb (show 2 ≤ 3 by norm_num)).trans c) (E (A y))).le)
    refine ⟨(π (c 0), π (c 1)), mem_filter.2 ⟨mem_univ _, h⟩, fun i => ?_⟩
    fin_cases i
    · exact h.1.symm
    · exact h.2.symm
  have h3 : pr (D3 E c A) ≤ S.card * (1 / ((Fintype.card Blk).descFactorial 3 : ℚ)) := by
    refine (pr_mono fun π h => ?_).trans (pr_union S _ fun y _ => (pr_perm c (E (A y))).le)
    refine ⟨(π (c 0), π (c 1)), mem_filter.2 ⟨mem_univ _, h.1⟩, fun i => ?_⟩
    fin_cases i
    · exact h.1.1.symm
    · exact h.1.2.symm
    · exact h.2.symm
  have h1 : (S.card : ℚ) / Fintype.card Key ≤ pr (fun z => D3 E c A (E z)) := by
    rw [pr_eq_sum]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [sum_boole]
    refine Nat.cast_le.2 (card_le_card_of_injOn A (fun y hy => ?_) fun y hy y' hy' e => ?_)
    · obtain ⟨a, b⟩ := (mem_filter.1 (mem_coe.1 hy)).2
      rw [mem_coe, mem_filter]
      simp only [mem_univ, true_and, D3, D2, a, b, and_self]
    · obtain ⟨a, b⟩ := (mem_filter.1 (mem_coe.1 hy)).2
      obtain ⟨a', b'⟩ := (mem_filter.1 (mem_coe.1 hy')).2
      exact Prod.ext (by rw [← a, ← a', e]) (by rw [← b, ← b', e])
  rw [hK] at h1
  rw [hM'] at h1 h2 h3 ⊢
  have e2 : (((M + 5).descFactorial 2 : ℕ) : ℚ) = (M + 4) * (M + 5) := by simp [Nat.descFactorial]
  have e3 : (((M + 5).descFactorial 3 : ℕ) : ℚ) = (M + 3) * ((M + 4) * (M + 5)) := by simp [Nat.descFactorial]
  rw [e2] at h2; rw [e3] at h3
  push_cast at h1 ⊢
  have hm : (0:ℚ) ≤ M := by positivity
  have p : (0:ℚ) ≤ 1 - 4 / ((M:ℚ) + 5) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith
  refine (mul_le_mul_of_nonneg_right h2 p).trans (le_trans ?_ (sub_le_sub h1 h3))
  have : (S.card : ℚ) / (M + 5) ^ 2 - S.card * (1 / ((M + 3) * ((M + 4) * (M + 5)))) -
      S.card * (1 / ((M + 4) * (M + 5))) * (1 - 4 / (M + 5)) =
      S.card * (2 * M + 4) / ((M + 3) * (M + 4) * (M + 5) ^ 2) := by field_simp; ring
  have q : (0:ℚ) ≤ S.card * (2 * M + 4) / ((M + 3) * (M + 4) * (M + 5) ^ 2) := by positivity
  linarith
end ow

/-- One-wayness from PRP security, for an inverter A with coins in Omega; M blocks, M^2 keys. The left side is the chance
that A finds a preimage of F(z); the brackets are the signed advantages of D2 and D3 (cipher with a
uniform key against a uniform permutation). -/
theorem ow_prp {Ω : Type} [Fintype Ω] (E : Key → Equiv.Perm Blk) (c : Fin 3 ↪ Blk) (A : Ω → Blk × Blk → Key)
    (hM : 4 < Fintype.card Blk) (hK : Fintype.card Key = Fintype.card Blk ^ 2) :
    let F := fun z => (E z (c 0), E z (c 1))
    pr (fun p : Ω × Key => F (A p.1 (F p.2)) = F p.2) ≤
      (pr (fun p : Ω × Key => D2 E c (A p.1) (E p.2)) - pr (fun p : Ω × Equiv.Perm Blk => D2 E c (A p.1) p.2)) +
      (pr (fun p : Ω × Key => D3 E c (A p.1) (E p.2)) - pr (fun p : Ω × Equiv.Perm Blk => D3 E c (A p.1) p.2))
        / (1 - 4 / Fintype.card Blk) := by
  intro F
  have p : (0:ℚ) < 1 - 4 / (Fintype.card Blk : ℚ) := by
    have : (4:ℚ) < Fintype.card Blk := by exact_mod_cast hM
    rw [sub_pos, div_lt_one (by linarith)]; exact this
  have h1 : pr (fun p : Ω × Key => F (A p.1 (F p.2)) = F p.2) ≤ pr (fun p : Ω × Key => D2 E c (A p.1) (E p.2)) :=
    pr_mono fun p h => Prod.ext_iff.1 h
  have h2 : pr (fun p : Ω × Equiv.Perm Blk => D2 E c (A p.1) p.2) ≤
      (pr (fun p : Ω × Key => D3 E c (A p.1) (E p.2)) - pr (fun p : Ω × Equiv.Perm Blk => D3 E c (A p.1) p.2))
        / (1 - 4 / Fintype.card Blk) := by
    rw [le_div_iff₀ p, pr_prod fun ω => D2 E c (A ω), pr_prod fun ω => D3 E c (A ω),
      pr_prod fun ω z => D3 E c (A ω) (E z), ← sub_div, ← sum_sub_distrib, div_mul_eq_mul_div, sum_mul]
    exact div_le_div_of_nonneg_right (sum_le_sum fun ω _ => ow_core E c (A ω) hM hK) (by positivity)
  linarith

/-- Witness: the hypotheses hold for b-bit blocks and 2b-bit keys, b = 128. -/
example : 4 < Fintype.card (Fin 128 → Bool) ∧
    Fintype.card (Fin 256 → Bool) = Fintype.card (Fin 128 → Bool) ^ 2 := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
end AesProofSig
#print axioms AesProofSig.ow_prp
