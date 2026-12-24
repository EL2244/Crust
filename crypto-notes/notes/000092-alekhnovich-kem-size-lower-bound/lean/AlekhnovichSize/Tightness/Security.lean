import AlekhnovichSize.Definitions
import AlekhnovichSize.Background.Columns
import AlekhnovichSize.Background.Sparse
import AlekhnovichSize.Background.Systematic

/-!
# The exchange looks uniform

The recipient has `ℓ` vectors. If syndromes with `k + ℓ` bits look uniform, then so do both messages together with the sender's
table. First replace the public key by uniform strings. A syndrome of the sender's and its column of the table then form one longer
syndrome, which is replaced in turn.
-/

noncomputable section
namespace AlekhnovichSize.Tightness
open Complexity Cryptography Cryptography.Noise Finset Matrix

variable {n m r k ℓ ℓ' t S T : ℕ} {ε : ℝ}

/-- A uniform matrix with `r` rows and the syndrome of an error from `χ` look like a uniform pair. -/
def LooksUniform (r : ℕ) (χ : Law (Str n)) (T : ℕ) (ε : ℝ) : Prop := (syndromeDecoding r χ).map Prod.fst ≈[T, ε] unif _

local notation "Mat" r:max n:max => Matrix (Fin r) (Fin n) F2

/-! ## Deleting columns -/

private theorem ex_errorFree (le : t ≤ n) (φ : Str n → ℝ) :
    ((fixedWeight (n + m) t).ex fun e => if e ∘ Fin.natAdd n = 0 then φ (e ∘ Fin.castAdd m) else 0) =
      n.choose t / (n + m).choose t * (fixedWeight n t).ex φ := by
  have split : Function.Bijective fun p : Str n × Str m => Fin.append p.1 p.2 := (Fin.appendEquiv n m).bijective
  rw [Law.ex_eq_sum_mass, Law.ex_eq_sum_mass, ← split.sum_comp, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have weight : hammingNorm (Fin.append e (0 : Str m)) = hammingNorm e := by simp [hammingNorm_eq_sum, Fin.sum_univ_add]
  have pos : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos le).ne'
  simp only [Function.comp_def, Fin.append_left, Fin.append_right, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [mass_fixedWeight le, mass_fixedWeight (by omega), weight]
  split_ifs
  · field_simp
  · simp

/-- Delete `m` columns. If one of them had an error, then the syndrome is now uniform. -/
theorem LooksUniform.shorten (h : LooksUniform r (fixedWeight (n + m) t) T ε) (le : t ≤ n)
    (errorFree : (1 / 2 : ℝ) ≤ n.choose t / (n + m).choose t) : LooksUniform r (fixedWeight n t) T (2 * ε) := by
  intro D hD
  let φ (H : Mat r n) (s : Str r) : ℝ := if D (H, s) = 1 then 1 else 0
  let ideal := (unif _).ex fun H => (unif _).ex (φ H)
  have blocks (ψ : Mat r n → Mat r m → ℝ) : ((unif (Mat r (n + m))).ex fun H =>
      ψ (H.submatrix id (Fin.castAdd m)) (H.submatrix id (Fin.natAdd n))) = (unif _).ex fun H => (unif _).ex (ψ H) := by
    refine (ex_unif_comp (e := fun H : Mat r (n + m) => (H.submatrix id (Fin.castAdd m), H.submatrix id (Fin.natAdd n)))
      (law_additive (fun _ _ => rfl) fun B => ⟨of fun i => Fin.append (B.1 i) (B.2 i), ?_⟩) fun B => ψ B.1 B.2).trans
      (ex_unif_pair _)
    ext <;> simp
  have gain (e : Str (n + m)) : ((unif _).ex fun H => φ (submatrix H id (Fin.castAdd m)) (H *ᵥ e)) - ideal =
      if e ∘ Fin.natAdd n = 0 then ((unif _).ex fun H => φ H (H *ᵥ (e ∘ Fin.castAdd m))) - ideal else 0 := by
    have split (H : Mat r (n + m)) : H *ᵥ e = H.submatrix id (Fin.castAdd m) *ᵥ (e ∘ Fin.castAdd m) +
      H.submatrix id (Fin.natAdd n) *ᵥ (e ∘ Fin.natAdd n) := funext fun _ => Fin.sum_univ_add _
    simp only [split]
    rw [blocks fun H H' => φ H (H *ᵥ (e ∘ Fin.castAdd m) + H' *ᵥ (e ∘ Fin.natAdd n))]
    split_ifs with zero
    · simp only [zero, mulVec_zero, add_zero, Law.ex_const]
    · exact sub_eq_zero.2 <| Law.ex_congr _ fun H =>
        ex_unif_comp ((law_comp (Noise.law_mulVec zero) _).trans (law_add_left (H *ᵥ (e ∘ Fin.castAdd m)))) (φ H)
  have key := h _ (hD.comp_proj (f := fun p : Mat r (n + m) × Str r => (p.1.submatrix id (Fin.castAdd m), p.2)) (by fun_prop))
  simp only [Law.pr_eq, syndromeDecoding, Law.ex_map, Law.ex_bind, ex_unif_pair] at key ⊢
  rw [blocks fun H _ => (unif _).ex (φ H), Law.ex_comm] at key
  simp only [Law.ex_const] at key
  change |((fixedWeight (n + m) t).ex fun e => (unif _).ex fun H => φ (submatrix H id (Fin.castAdd m)) (H *ᵥ e)) - ideal| ≤ ε at key
  rw [← (fixedWeight (n + m) t).ex_const ideal, ← Law.ex_sub, Law.ex_congr _ gain,
    ex_errorFree le fun e => ((unif _).ex fun H => φ H (H *ᵥ e)) - ideal, Law.ex_sub, Law.ex_const, Law.ex_comm, abs_mul] at key
  have := (mul_le_mul_of_nonneg_right (errorFree.trans (le_abs_self _)) (abs_nonneg _)).trans key
  simp only [φ, ideal] at this
  linarith

/-! ## Using the extra rows -/

variable {χ : Law (Str n)}

theorem LooksUniform.split (h : LooksUniform (k + ℓ) χ T ε) :
    ((unif (Mat k n × Mat ℓ n)).bind fun H => χ.map fun f => (H, H.1 *ᵥ f, H.2 *ᵥ f)) ≈[T, ε] (unif _).prod (unif _) := by
  let rows (H : Mat (k + ℓ) n) := (H.submatrix (Fin.castAdd ℓ) id, H.submatrix (Fin.natAdd k) id)
  let bits (s : Str (k + ℓ)) := (fun i => s (Fin.castAdd ℓ i), fun i => s (Fin.natAdd k i))
  have hr : law rows = unif _ := law_additive (fun _ _ => rfl) fun B =>
    ⟨of (Fin.append (fun i => B.1 i) fun i => B.2 i), by ext <;> simp [rows]⟩
  have hb : law bits = unif _ := law_additive (fun _ _ => rfl) fun s => ⟨Fin.append s.1 s.2, by simp [bits]⟩
  have := Indist.map_proj h (f := fun p => (rows p.1, bits p.2)) (by fun_prop)
  rw [← unif_prod_unif] at this
  rwa [← hr, ← hb]

theorem LooksUniform.fewer (h : LooksUniform (k + ℓ) χ T ε) :
    ((unif (Mat k n)).bind fun H => χ.map fun f => (H, H *ᵥ f)) ≈[T, ε] (unif _).prod (unif _) := by
  intro D hD
  have ignore (H) := pr_unif_fst (Ξ := Fin ℓ → F2) fun s : Fin k → F2 => D (H, s) = 1
  simpa only [Law.pr_map, Law.pr_bind, Law.pr_prod, ignore, ex_unif_pair, Law.ex_const] using
    h.split (fun p => D (p.1.1, p.2.1)) (hD.comp_proj (by fun_prop))

/-- The error is hard to find, since it would predict the extra bits of the syndrome. -/
theorem LooksUniform.unpredictable (h : LooksUniform (k + ℓ) χ (10 * (n ^ 5 + T)) ε) (pos : 0 < ℓ) (le : ℓ ≤ n) :
    Unpredictable (syndromeDecoding k χ) T (2 * ε) := by
  intro find small
  have key := h.split (fun p => if p.1.2 *ᵥ find (p.1.1, p.2.1) = p.2.2 then 1 else 0) (by circuit [small])
  have real (g f : Str n) : ((unif (Mat ℓ n)).pr fun H => H *ᵥ g = H *ᵥ f) =
      (1 - 1 / 2 ^ ℓ) * (if g = f then 1 else 0) + 1 / 2 ^ ℓ := by
    split_ifs with eq
    · simp [eq]
    · simpa [mulVec_sub, sub_eq_zero] using pr_eq_of_unif (Noise.law_mulVec (ι := Fin ℓ) (sub_ne_zero.2 eq)) 0
  have ideal (s : Str ℓ) : (unif (Str ℓ)).pr (s = ·) = 1 / 2 ^ ℓ := by simpa [eq_comm] using pr_unif_eq s
  simp only [Law.pr_eq] at real ideal
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not] at key
  simp only [Law.pr_eq, Law.ex_map, Law.ex_bind, Law.ex_prod, ex_unif_pair, Law.ex_comm (unif (Mat ℓ n)) χ, real, ideal,
    Law.ex_add, Law.ex_const, Law.ex_const_mul, add_sub_cancel_right] at key
  have half : (1 / 2 ^ ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two pos.ne')
  have nonneg := (syndromeDecoding k χ).pr_nonneg fun p => find p.1 = p.2
  simp only [Law.pr_eq, syndromeDecoding, Law.ex_map, Law.ex_bind] at nonneg ⊢
  nlinarith [(le_abs_self _).trans key]

/-! ## The two steps -/

/-- The public key looks uniform. -/
theorem publicKey_looks_uniform (h : LooksUniform (k + ℓ) (fixedWeight (k + k) t) T ε) (pos : 0 < k) (few : ℓ ≤ k)
    (size : 100 * ((k + k) ^ 5 + S) + ℓ * (4 * (k + k) ^ 5) ≤ T) :
    letI P := Exchange.square k ℓ ℓ' t
    (P.recipientErrors.bind fun e => law fun A => (A, P.publicKey A e)) ≈[S, 4 * (ℓ * ε)] unif _ := by
  have columns := indist_columns (J := Fin ℓ) (S := 100 * ((k + k) ^ 5 + S)) (t := 4 * ((k + k) ^ 5 + 0)) (fun _ => h.fewer)
    (fun _ => by circuit) (by simpa using size)
  rw [← unif_fun, unif_prod_unif, Fintype.card_fin] at columns
  exact (indist_systematic ((Equiv.sumComm _ _).trans finSumFinEquiv) (z := fun _ => ()) (f := id) (ζ := .pure ())
    (ρ := (fixedWeight (k + k) t).iid (Fin ℓ)) (columns.map_proj (f := fun p => ((), p)) (by fun_prop)) (by omega)
    (by simp; omega)).map_proj IsProj.id.snd

/-- With a uniform public key, the sender's syndromes and its table look uniform. -/
theorem table_looks_uniform (h : LooksUniform (k + ℓ) (fixedWeight (k + k) t) T ε) (pos : 0 < k) (few : ℓ ≤ k ∧ ℓ' ≤ k)
    (size : 100 * ((k + k) ^ 5 + (S + 10 * (k + k) ^ 5)) + ℓ' * (4 * (k + k) ^ 5) ≤ T) :
    letI P := Exchange.square k ℓ ℓ' t
    (P.senderErrors.bind fun f => law fun p : P.Setup × _ => (p.1, p.2, P.syndromes p.1 f, P.sharedBits p.2 f))
      ≈[S, 4 * (ℓ' * ε)] unif _ := by
  let P := Exchange.square k ℓ ℓ' t
  have columns := indist_columns (J := Fin ℓ') (S := 100 * ((k + k) ^ 5 + (S + 10 * (k + k) ^ 5))) (t := 4 * ((k + k) ^ 5 + 0))
    (fun _ => h.split) (fun _ => by circuit) (by simpa using size)
  rw [← unif_fun, unif_prod_unif, Fintype.card_fin] at columns
  -- Set the extra rows and their bits aside, and bring the other rows into the form `(M | I)`.
  let aside : (Mat k (k + k) × Mat ℓ (k + k)) × (Fin ℓ' → Str k × Str ℓ) ≃
      (Mat ℓ (k + k) × (Fin ℓ' → Str ℓ)) × Mat k (k + k) × (Fin ℓ' → Str k) :=
    ⟨fun p => ((p.1.2, fun j => (p.2 j).2), p.1.1, fun j => (p.2 j).1), fun p => ((p.2.1, p.1.1), fun j => (p.2.2 j, p.1.2 j)),
      fun _ => rfl, fun _ => rfl⟩
  replace columns := columns.map_proj (f := aside) (by simp only [aside, Equiv.coe_fn_mk]; fun_prop)
  rw [unif_map, law_bijective aside.bijective, ← unif_prod_unif (Ξ := _ × _)] at columns
  have systematic := indist_systematic (J := Fin ℓ') (m := k) (r := k) (n := k + k) finSumFinEquiv
    (ρ := P.senderErrors.prod (unif (Mat ℓ (k + k))))
    (z := fun ω => (ω.2, fun j => ω.2 *ᵥ ω.1 j)) (f := Prod.fst) (ζ := unif _) (S := S + 10 * (k + k) ^ 5) (ε := ℓ' * ε) (by
      convert columns using 1
      refine Law.ext' fun φ => Law.ex_congr P.senderErrors fun f => ?_
      exact (Law.ex_comm ..).trans
        (ex_unif_pair fun H : Mat k (k + k) × Mat ℓ (k + k) => φ ((H.2, fun j => H.2 *ᵥ f j), H.1, fun j => H.1 *ᵥ f j)).symm)
    (by omega) (by simp; omega)
  -- Clear the back halves of the extra rows. Their front halves become the public key, and their bits the table.
  let key (H : Mat ℓ (k + k)) (M : Mat k k) : Mat ℓ k := H.submatrix id (Fin.castAdd k) + H.submatrix id (Fin.natAdd k) * M
  let clear (p : (Mat ℓ (k + k) × (Fin ℓ' → Str ℓ)) × Mat k k × (Fin ℓ' → Str k)) :
      Mat k k × (Fin ℓ → Str k) × (Fin ℓ' → Str k) × (Fin ℓ' → Str ℓ) :=
    (p.2.1ᵀ, key p.1.1 p.2.1, p.2.2, p.1.2 + fun j => p.1.1.submatrix id (Fin.natAdd k) *ᵥ p.2.2 j)
  have small : HasCirc clear (10 * ((k + k) ^ 5 + 0)) := by
    have hk : Fintype.card (Fin k) ≤ k + k := by simp
    have hℓ : Fintype.card (Fin ℓ) ≤ k + k := by simp; omega
    have hℓ' : Fintype.card (Fin ℓ') ≤ k + k := by simp; omega
    have p : Steps (k + k) 0 0 fun p : (Mat ℓ (k + k) × (Fin ℓ' → Str ℓ)) × Mat k k × (Fin ℓ' → Str k) => p := .wiring .id
    have back := p.fst.fst.submatrix (r := id) (c := Fin.natAdd k)
    exact (p.snd.fst.transpose.pair ((p.fst.fst.submatrix.addMatrix (back.mul p.snd.fst hℓ hk hk) hℓ hk).pair
      (p.snd.snd.pair (p.fst.snd.of.addMatrix (back.mulVecEach p.snd.snd hℓ hk hℓ').of hℓ' hℓ)))).le (by decide)
  have keys (ψ : Mat k k → (Fin ℓ → Str k) → ℝ) :
      ((unif _).ex fun H => (unif _).ex fun M => ψ Mᵀ (key H M)) = (unif _).ex fun A => (unif _).ex (ψ A) := by
    rw [Law.ex_comm, ← ex_unif_comp (law_bijective (Function.Involutive.bijective transpose_transpose)) fun A => (unif _).ex (ψ A)]
    refine Law.ex_congr _ fun M => ex_unif_comp (Ω := Mat ℓ k) (e := (key · M)) (law_additive (fun H H' => ?_) fun Y => ?_) _
    · simp only [key, submatrix_add, Pi.add_apply, Matrix.add_mul]
      abel
    · exact ⟨of fun i => Fin.append (Y i) 0, by ext; simp [key, Matrix.mul_apply, -Fin.natAdd_eq_addNat]⟩
  have table (H : Mat ℓ (k + k)) (M : Mat k k) (f : Str (k + k)) :
      H *ᵥ f + H.submatrix id (Fin.natAdd k) *ᵥ (P.back f + M *ᵥ P.front f) = key H M *ᵥ P.front f := by
    rw [show H *ᵥ f = H.submatrix id (Fin.castAdd k) *ᵥ P.front f + H.submatrix id (Fin.natAdd k) *ᵥ P.back f from
      funext fun _ => Fin.sum_univ_add _, mulVec_add, add_assoc, add_add_cancel_left, mulVec_mulVec, add_mulVec]
  convert systematic.map small le_rfl using 1 <;> refine Law.ext' fun φ => ?_
  · refine Law.ex_congr P.senderErrors fun f => ?_
    rw [ex_law, ex_unif_pair, ← keys]
    refine Law.ex_congr _ fun H => Law.ex_congr (unif _) fun M => ?_
    exact congrArg (fun V => φ (Mᵀ, key H M, P.syndromes Mᵀ f, V)) (funext fun j => (table H M (f j)).symm)
  · simp only [Law.ex_map, Law.ex_prod, ex_unif_pair]
    rw [← keys]
    refine Law.ex_congr _ fun H => ?_
    rw [Law.ex_comm (unif (Fin ℓ' → Str ℓ))]
    refine Law.ex_congr _ fun M => ?_
    rw [Law.ex_comm (unif (Fin ℓ' → Str ℓ))]
    exact Law.ex_congr _ fun a =>
      (ex_unif_comp (law_add_right fun j => H.submatrix id (Fin.natAdd k) *ᵥ a j) fun V => φ (Mᵀ, key H M, a, V)).symm

/-- The matrix, both messages and the sender's table look uniform together. -/
theorem exchange_looks_uniform (h : LooksUniform (k + ℓ) (fixedWeight (k + k) t) T ε) (pos : 0 < k) (few : ℓ ≤ ℓ' ∧ ℓ' ≤ k)
    (size : 100 * ((k + k) ^ 5 + (S + 10 * (k + k) ^ 5)) + ℓ' * (4 * (k + k) ^ 5) ≤ T) :
    letI P := Exchange.square k ℓ ℓ' t
    (P.senderErrors.bind fun f => P.recipientErrors.bind fun e => law fun A =>
      (A, P.publicKey A e, P.syndromes A f, P.sharedBits (P.publicKey A e) f)) ≈[S, 4 * ((ℓ + ℓ') * ε)] unif _ := by
  let P := Exchange.square k ℓ ℓ' t
  have sender (f : Fin ℓ' → Str (k + k)) : HasCirc
      (fun p : Mat k k × (Fin ℓ → Str k) => (p.1, p.2, P.syndromes p.1 f, P.sharedBits p.2 f)) (10 * ((k + k) ^ 5 + 0)) := by
    have hk : Fintype.card (Fin k) ≤ k + k := by simp
    have hℓ : Fintype.card (Fin ℓ) ≤ k + k := by simp; omega
    have hℓ' : Fintype.card (Fin ℓ') ≤ k + k := by simp; omega
    have p : Steps (k + k) 0 0 fun p : Mat k k × (Fin ℓ → Str k) => p := .wiring .id
    have fronts := p.rewire (IsProj.const fun j => P.front (f j))
    have backs := p.rewire (IsProj.const (of fun j => P.back (f j)))
    exact (p.fst.pair (p.snd.pair ((backs.addMatrix (p.fst.transpose.mulVecEach fronts hk hk hℓ').of hℓ' hk).pair
      (p.snd.of.mulVecEach fronts hℓ hk hℓ')))).le (by decide)
  have first := Indist.bind P.senderErrors fun f => (publicKey_looks_uniform (ℓ' := ℓ') h pos (few.1.trans few.2)
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ few.1) _) size)).map (sender f) le_rfl
  exact (first.trans (table_looks_uniform h pos ⟨few.1.trans few.2, few.2⟩ size)).mono le_rfl (by linarith)

end AlekhnovichSize.Tightness
