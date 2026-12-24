import ApproximateObfuscation.Extraction.Calls

/-!
# Asking for the nonce in shares (Section 4.2)

This is the idea of the paper. The three calls that produce a nonce have uniform arguments, whatever the instruction is. So the
nonce is almost always the correct one, which is a fresh uniform string, and an earlier error cannot leave a mark on it.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

variable {n : ℕ} {K : Type}

namespace Services

/-- The nonce for the query `v`, computed from the shares `share` and `share + v`. -/
def nonce (C : Services n K) (v share : Instruction n × Str n) : Str n := C.add (C.lab₁ share, C.lab₂ (share + v))

/-- **The procedure `Eval`** tries to encrypt the value of `q`. It attaches a random string `t` to `q`, asks for the nonce in
random shares, and shows the whole query only when it asks for the masked bit. -/
def eval (C : Services n K) (q : Instruction n) : Law (Ciphertext n) :=
  law fun ω : (Instruction n × Str n) × Str n => (C.nonce (q, ω.2) ω.1, C.hom (q, ω.2))

/-- The probability that the masked bit is wrong. -/
def homError (C : Services n K) (s : Secrets n) (q : Instruction n) : ℝ :=
  (unif (Str n)).pr fun t => C.hom (q, t) ≠ s.H (s.π₃ (s.M.hash (q, t))) + s.val q

end Services

/-- The string `t` makes the hash uniform. -/
theorem HashMatrix.law_hash (M : HashMatrix n) (q : Instruction n) : (law fun t => M.hash (q, t)) = unif (Str n) :=
  law_add_left (M.mulVec (bits q))

namespace Services.Accurate

variable [AddCommGroup K] {C : Services n K} {s : Secrets n} {k : K} {ε : ℝ} (h : C.Accurate s k ε) (q : Instruction n)
include h

/-- **Lemma 4.1.** For *every* instruction, the nonce is wrong with probability at most `3 ε`. -/
theorem pr_nonce_ne_le : ((unif ((Instruction n × Str n) × Str n)).pr fun ω =>
    C.nonce (q, ω.2) ω.1 ≠ s.π₃ (s.M.hash (q, ω.2))) ≤ 3 * ε := by
  let Ω := (Instruction n × Str n) × Str n
  let labels (ω : Ω) := (s.π₁ (s.M.hash ω.1), s.π₂ (s.M.hash (ω.1 + (q, ω.2))))
  -- Each share is uniform, and so is the pair of their correct labels.
  have first : (law fun ω : Ω => ω.1) = unif _ := law_fst id
  have second : (law fun ω : Ω => ω.1 + (q, ω.2)) = unif _ := by
    rw [law_prod']
    simp only [law_add_right, Law.bind_const]
  have both : law labels = unif _ := by
    refine law_pair_unif (X := fun v => s.π₁ (s.M.hash v)) (Y := fun v t => s.π₂ (s.M.hash (v + (q, t))))
      ((law_comp (law_prod_const s.M.law_hash) _).trans (law_bijective s.π₁.bijective)) fun v => ?_
    simp only [HashMatrix.hash_add]
    exact (law_comp (s.M.law_hash q) fun x => s.π₂ (s.M.hash v + x)).trans
      ((law_comp (law_add_left _) _).trans (law_bijective s.π₂.bijective))
  have lab₁ := (pr_unif_comp first _).trans_le h.lab₁
  have lab₂ := (pr_unif_comp second _).trans_le h.lab₂
  have add := (pr_unif_comp both _).trans_le h.add
  -- If the three calls are right on these arguments, then the nonce is right.
  refine ((Law.pr_le_add _ fun ω wrong => ?_).trans
    (add_le_add lab₁ ((Law.pr_or_le ..).trans (add_le_add lab₂ add)))).trans_eq (by ring)
  by_contra! right
  refine wrong ?_
  rw [nonce, right.1, right.2.1, right.2.2]
  exact (s.add_labels C.mask C.key _ _).trans (by rw [LinearBits.add_add_cancel_left])

/-- So the nonce is nearly uniform, whatever the instruction is. -/
theorem close_nonce : Close (3 * ε) ((C.eval q).map Prod.fst) (unif (Str n)) := by
  have correct : (law fun ω : (Instruction n × Str n) × Str n => s.π₃ (s.M.hash (q, ω.2))) = unif (Str n) :=
    (law_snd fun t => s.π₃ (s.M.hash (q, t))).trans ((law_comp (s.M.law_hash q) _).trans (law_bijective s.π₃.bijective))
  rw [← correct]
  exact (close_map_map _ (fun ω : (Instruction n × Str n) × Str n => C.nonce (q, ω.2) ω.1) _).mono (h.pr_nonce_ne_le q)

/-- The result encrypts the value of the instruction, unless the nonce or the masked bit is wrong. -/
theorem pr_eval_ne_le : (C.eval q).pr (s.decrypt · ≠ s.val q) ≤ 3 * ε + C.homError s q := by
  refine (Law.pr_le_add (unif _) fun ω wrong => ?_).trans (add_le_add (h.pr_nonce_ne_le q) (pr_unif_snd _).le)
  by_contra! right
  exact wrong (by simp only [Secrets.decrypt, right.1, right.2, LinearBits.add_add_cancel_middle])

theorem ex_homError_le : (unif (Instruction n)).ex (C.homError s) ≤ ε := (pr_unif_prod _).ge.trans h.hom

end Services.Accurate

end ApproximateObfuscation
