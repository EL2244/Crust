import ApproximateObfuscation.Extraction.Nonces

/-!
# One bit has no room for a mark (Section 4.3)

The call for the masked bit sees the whole instruction, which is made of the circuit's own earlier answers. But the six nonces
in it are nearly uniform, and the rest is only a few bits. However these are chosen, they multiply the chance of an error by a
constant. So a gate adds `O(ε)` new errors, while its two majorities square the old ones.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography Finset

/-- Suppose that a sample is nearly uniform but for a small part in `Z`, which may depend on the rest in any way. Then an event is
not much more than `|Z|` times as likely as it is for a uniform sample. -/
theorem ex_le_of_nearly_uniform {X N Z : Type} [Finite X] [Nonempty X] [Finite N] [Nonempty N] [Fintype Z] [Nonempty Z]
    (split : X ≃ N × Z) {μ : Law X} {δ : ℝ} (close : Close δ (μ.map fun x => (split x).1) (unif N)) {φ : X → ℝ}
    (nonneg : ∀ x, 0 ≤ φ x) (le_one : ∀ x, φ x ≤ 1) : μ.ex φ ≤ Fintype.card Z * (unif X).ex φ + δ := by
  let worst (r : N) : ℝ := min 1 (∑ z, φ (split.symm (r, z)))
  have swap := (abs_le.1 (close.abs_ex_sub_le (φ := worst) (fun _ => le_min zero_le_one (sum_nonneg fun _ _ => nonneg _))
    fun _ => min_le_left ..)).2
  have here : μ.ex φ ≤ (μ.map fun x => (split x).1).ex worst := μ.ex_mono fun x => le_min (le_one x) <| by
    simpa using single_le_sum (f := fun z => φ (split.symm ((split x).1, z))) (fun _ _ => nonneg _) (mem_univ (split x).2)
  have there : (unif N).ex worst ≤ Fintype.card Z * (unif X).ex φ := by
    rw [← ex_unif_equiv split.symm φ, ex_unif_pair, ← Law.ex_const_mul]
    exact Law.ex_mono _ fun r => (min_le_right ..).trans (sum_eq_card_mul_ex_unif _).le
  linarith

/-- A majority of three is wrong only if two of the votes are. -/
theorem pr_maj_ne_le {X : Type} {μ : Law X} {vote : X → F2} {b : F2} {β : ℝ} (h : μ.pr (vote · ≠ b) ≤ β) :
    ((μ.iid (Fin 3)).pr fun x => maj (fun j => vote (x j)) ≠ b) ≤ 3 * β ^ 2 := by
  have two : ∀ u v w b : F2, u * v + u * w + v * w ≠ b → ∃ j : Fin 3, ∀ i ≠ j, ![u, v, w] i ≠ b := by decide
  refine (Law.pr_mono _ fun x wrong => ?_).trans ((Law.pr_exists_le_card_mul_const _
    (E := fun (j : Fin 3) x => ∀ i ∈ univ.erase j, vote (x i) ≠ b) (p := β ^ 2) fun j => ?_).trans_eq (by simp))
  · refine (two _ _ _ _ wrong).imp fun j others i mem => ?_
    have := others i (ne_of_mem_erase mem)
    fin_cases i <;> exact this
  · rw [Law.pr_pi_forall_mem _ _ fun _ x => vote x ≠ b, prod_const, card_erase_of_mem (mem_univ j)]
    exact pow_le_pow_left₀ (Law.pr_nonneg _ _) h 2

variable {n : ℕ} {K : Type} [AddCommGroup K] {C : Services n K} {s : Secrets n} {k : K} {ε β : ℝ}

/-- A random instruction that asks for a given bit of a given hidden string. -/
def loadInstruction (request : Load n) : Law (Instruction n) := law fun unused : Apply n => (0, request, unused)

/-- A random instruction for the gate `op`, with three independent ciphertexts for each input. -/
def gateInstruction (op : F2 → F2 → F2) (left right : Law (Ciphertext n)) : Law (Instruction n) :=
  ((unif (Load n)).prod ((left.iid (Fin 3)).prod (right.iid (Fin 3)))).map fun p => (1, p.1, op, p.2)

/-- A source of ciphertexts carries the bit `b`: its nonces are nearly uniform, and it encrypts `b` except with probability
`β`. -/
structure Secrets.Carries (s : Secrets n) (ε β : ℝ) (source : Law (Ciphertext n)) (b : F2) : Prop where
  fresh : Close (3 * ε) (source.map Prod.fst) (unif (Str n))
  right : source.pr (s.decrypt · ≠ b) ≤ β

/-- An instruction is its long strings together with eleven further bits. -/
def Instruction.split : Instruction n ≃
    (Load n × (Fin 3 → Str n) × (Fin 3 → Str n)) × F2 × (F2 → F2 → F2) × (Fin 3 → F2) × (Fin 3 → F2) where
  toFun := fun (kind, load, op, c, c') => ((load, (c · |>.1), (c' · |>.1)), kind, op, (c · |>.2), (c' · |>.2))
  invFun := fun ((load, r, r'), kind, op, z, z') => (kind, load, op, fun j => (r j, z j), fun j => (r' j, z' j))
  left_inv _ := rfl
  right_inv _ := rfl

namespace Services.Accurate

/-- If the nonces of the inputs are fresh, then the masked bit of the result is rarely wrong. -/
theorem ex_homError_gate_le (h : C.Accurate s k ε) (op : F2 → F2 → F2) {left right : Law (Ciphertext n)}
    (hleft : Close (3 * ε) (left.map Prod.fst) (unif (Str n))) (hright : Close (3 * ε) (right.map Prod.fst) (unif (Str n))) :
    (gateInstruction op left right).ex (C.homError s) ≤ 2066 * ε := by
  have close := (Close.refl (unif (Load n))).prod ((hleft.iid (Fin 3)).prod (hright.iid (Fin 3)))
  simp only [← unif_fun, unif_prod_unif, Law.iid, Law.pi_map] at close
  have bound := ex_le_of_nearly_uniform Instruction.split (μ := gateInstruction op left right) close (φ := C.homError s)
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _
  rw [show Fintype.card (F2 × (F2 → F2 → F2) × (Fin 3 → F2) × (Fin 3 → F2)) = 2048 by simp] at bound
  simp only [Fintype.card_fin, Nat.cast_ofNat] at bound
  linarith [h.ex_homError_le]

/-- A random instruction is executed wrongly if its value is wrong, or the nonce, or the masked bit. -/
theorem pr_bind_eval_ne_le (h : C.Accurate s k ε) (μ : Law (Instruction n)) (b : F2) :
    (μ.bind C.eval).pr (s.decrypt · ≠ b) ≤ μ.pr (s.val · ≠ b) + (3 * ε + μ.ex (C.homError s)) := by
  rw [Law.pr_bind, μ.pr_eq, ← μ.ex_const (3 * ε), ← Law.ex_add, ← Law.ex_add]
  refine μ.ex_mono fun q => ?_
  have errs := h.pr_eval_ne_le q
  split_ifs with wrong
  · exact le_add_of_le_of_nonneg (Law.pr_le_one _ _) ((Law.pr_nonneg _ _).trans errs)
  · rwa [zero_add, ← not_not.1 wrong]

/-- **Bad entries do not multiply:** a gate takes the error `β` to `O(ε) + 6 β²`. -/
theorem pr_gate_ne_le (h : C.Accurate s k ε) (op : F2 → F2 → F2) {left right : Law (Ciphertext n)} {b b' : F2}
    (hleft : s.Carries ε β left b) (hright : s.Carries ε β right b') :
    ((gateInstruction op left right).bind C.eval).pr (s.decrypt · ≠ op b b') ≤ 2069 * ε + 6 * β ^ 2 := by
  have outvoted : (gateInstruction op left right).pr (s.val · ≠ op b b') ≤ 3 * β ^ 2 + 3 * β ^ 2 := by
    rw [gateInstruction, Law.pr_map, Law.pr_prod]
    have first := pr_maj_ne_le hleft.right
    have second := pr_maj_ne_le hright.right
    rw [← Law.prod_map_fst (left.iid (Fin 3)) (right.iid (Fin 3)), Law.pr_map] at first
    rw [← Law.prod_map_snd (left.iid (Fin 3)) (right.iid (Fin 3)), Law.pr_map] at second
    refine Law.ex_le_const _ fun _ => (Law.pr_le_add _ fun c wrong => ?_).trans (add_le_add first second)
    by_contra! right
    exact wrong (by simp [Secrets.val, right.1, right.2])
  linarith [h.pr_bind_eval_ne_le (gateInstruction op left right) (op b b'), h.ex_homError_gate_le op hleft.fresh hright.fresh]

/-- The circuit may aim its errors at one bit of the hidden string. Still, for most indices `σ` every bit is mostly loaded
right. -/
theorem pr_load_le (h : C.Accurate s k ε) :
    ((unif (Str n)).pr fun σ => ∃ i : Position n,
      3 * ε + 1 / 48 < ((loadInstruction (σ, i)).bind C.eval).pr (s.decrypt · ≠ bitAt (s.π₄ σ) i)) ≤
      96 * Nat.card (Position n) * ε := by
  classical
  let η (request : Load n) : ℝ := (loadInstruction request).ex (C.homError s)
  have nonneg (request) : 0 ≤ η request := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  have mean : (unif (Load n)).ex η ≤ 2 * ε := by
    have all := h.ex_homError_le
    rw [ex_unif_pair, ex_unif_F2, ex_unif_pair] at all
    have := (unif (Load n × Apply n)).ex_nonneg (fun q => C.homError s (1, q)) fun _ => Law.pr_nonneg _ _
    change ((unif (Load n)).ex η + _) / 2 ≤ ε at all
    linarith
  refine (Law.pr_mono _ fun σ some => ?_).trans ((Law.pr_gt_le _ (φ := fun σ => ∑ i, η (σ, i))
    (fun _ => sum_nonneg fun _ _ => nonneg _) (c := 1 / 48) (by norm_num)).trans ?_)
  · obtain ⟨i, often⟩ := some
    have errs := h.pr_bind_eval_ne_le (loadInstruction (σ, i)) (bitAt (s.π₄ σ) i)
    rw [show (loadInstruction (σ, i)).pr (s.val · ≠ bitAt (s.π₄ σ) i) = 0 by simp [loadInstruction, Secrets.val]] at errs
    exact lt_of_lt_of_le (b := η (σ, i)) (by linarith)
      (single_le_sum (f := fun i => η (σ, i)) (fun _ _ => nonneg _) (mem_univ i))
  · simp only [sum_eq_card_mul_ex_unif, Law.ex_const_mul, ← ex_unif_pair, Nat.card_eq_fintype_card]
    linarith [mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg (α := ℝ) (Fintype.card (Position n)))]

end Services.Accurate

end ApproximateObfuscation
