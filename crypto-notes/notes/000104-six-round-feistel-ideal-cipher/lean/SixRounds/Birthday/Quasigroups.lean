import SixRounds.Birthday.Instances

/-!
# Quasigroups in place of the group

This is Remark 9.6. Ten Feistel rounds are a network for any quasigroup operations, so the analysis applies as it stands.
-/

noncomputable section
namespace SixRounds.Birthday
open Cryptography Network

variable {K W : Type} {op : Fin 10 × K × W → W → Equiv.Perm W} (latin : ∀ z x, Function.Bijective fun y => op z y x)

/-- The answer at `z` that takes the word `x` to a given word. -/
def answerFor (z : Fin 10 × K × W) (x : W) : W ≃ W := (Equiv.ofBijective _ (latin z x)).symm

@[simp] theorem op_answerFor (z : Fin 10 × K × W) (x x' : W) : op z (answerFor latin z x x') x = x' :=
  (Equiv.ofBijective _ (latin z x)).apply_symm_apply x'

@[simp] theorem symm_op_answerFor (z : Fin 10 × K × W) (x x' : W) : (op z (answerFor latin z x x')).symm x' = x :=
  (Equiv.symm_apply_eq _).2 (op_answerFor latin z x x').symm

@[simp] theorem answerFor_op (z : Fin 10 × K × W) (x y : W) : answerFor latin z x (op z y x) = y :=
  (Equiv.ofBijective _ (latin z x)).symm_apply_apply y

@[simp] theorem answerFor_symm_op (z : Fin 10 × K × W) (x' y : W) : answerFor latin z ((op z y).symm x') x' = y := by
  simpa using answerFor_op latin z ((op z y).symm x') y

/-- Ten rounds with quasigroups. Only `next` and `solve` differ from `feistelNetwork`. -/
def quasiFeistelNetwork [Nonempty W] : Network 10 K K W (W × W) where
  w := 2
  sign _ := true
  flip e := e
  point d σ := (nextRound d σ.1, σ.2.1, if d then σ.2.2.2 else σ.2.2.1)
  next d σ y := (nextLevel d σ.1, σ.2.1, if d then (σ.2.2.2, op (nextRound d σ.1, σ.2.1, σ.2.2.2) y σ.2.2.1)
    else ((op (nextRound d σ.1, σ.2.1, σ.2.2.1) y).symm σ.2.2.2, σ.2.2.1))
  between z z' := (z'.1.castSucc, z.2.1, z.2.2, z'.2.2)
  solve d σ x :=
    letI i := nextRound d σ.1
    letI j := nextRound d (nextLevel d σ.1)
    if d then [answerFor latin (i, σ.2.1, σ.2.2.2) σ.2.2.1 x.1, answerFor latin (j, σ.2.1, x.1) σ.2.2.2 x.2]
    else [answerFor latin (i, σ.2.1, σ.2.2.1) x.2 σ.2.2.2, answerFor latin (j, σ.2.1, x.2) x.1 σ.2.2.1]
  rounds := rfl
  width := .inr rfl
  card_block := by rw [Nat.card_prod, sq]
  flip_flip _ := rfl
  round_flip _ := rfl
  flip_eq _ _ := rfl
  sign_eq _ _ := rfl
  tag_point _ _ _ := rfl
  sign_injective := nofun
  sign_flip := nofun
  sign_point := nofun
  flip_injective := nofun
  eq_of_key := nofun
  round_point {d σ} := by revert d σ; apply ahead_cases <;> intro i k x <;> simp [before, ahead] <;> omega
  ahead_next {d σ} := by revert d σ; apply ahead_cases <;> intro i k x y <;> simp [ahead] <;> omega
  key_next _ _ _ := rfl
  point_next {d σ} := by revert d σ; apply ahead_cases <;> simp
  next_next {d σ} := by revert d σ; apply ahead_cases <;> simp
  between_point {σ} h _ := Prod.ext (Fin.ext (by simp [ahead, nextRound] at h ⊢; omega)) rfl
  word_next_injective {d σ} _ y y' h := by
    cases d
    · exact (answerFor_symm_op latin _ σ.2.2.2 y).symm.trans
        ((congrArg (answerFor latin _ · σ.2.2.2) h).trans (answerFor_symm_op latin _ σ.2.2.2 y'))
    · exact (latin _ _).1 h
  pr_point_start k d z := by
    have : Finite W := .prod_left W
    cases d
    · exact (Law.pr_mono _ fun _ => congrArg (·.2.2)).trans ((pr_unif_fst (Ξ := W) (· = z.2.2)).trans (mass_unif' _)).le
    · exact (Law.pr_mono _ fun _ => congrArg (·.2.2)).trans ((pr_unif_snd (Ξ := W) (· = z.2.2)).trans (mass_unif' _)).le
  length_solve d _ _ := by cases d <;> rfl
  walk_solve {d σ} _ x := by cases d <;> simp
  solve_walk {d σ} _ ys h := match ys, h with | [y, y'], _ => by cases d <;> simp

/-- This network is the cipher `quasiFeistel op` with random round functions. -/
theorem quasiFeistelNetwork_describes [Finite K] [Finite W] [Nonempty W] :
    (quasiFeistelNetwork latin).Describes (quasiFeistel op) (randomOracle _ _) where
  flip _ _ _ := rfl
  cipher F _ k d x := by
    let net := quasiFeistelNetwork latin
    cases d
    · have := iterate_eq_foldr (f := fun σ => net.next false σ (F (net.point false σ))) (fun i x => (i, k, x))
        (fun i x => ((op (i, k, x.1) (F (i, k, x.1))).symm x.2, x.1)) (fun i x => by simp [net, quasiFeistelNetwork]) x
      exact (congrArg (·.2.2) this).symm
    · have := iterate_eq_foldl (f := fun σ => net.next true σ (F (net.point true σ))) (fun i x => (i, k, x))
        (fun x i => (x.2, op (i, k, x.2) (F (i, k, x.2)) x.1)) (fun i x => by simp [net, quasiFeistelNetwork]) x
      exact (congrArg (·.2.2) this).symm
  likely := likely_randomOracle _

end SixRounds.Birthday
