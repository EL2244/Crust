import ManyRounds.Cipher.Rounds
import ManyRounds.Hint.Generator.Sorting
import Foundations.Prob.Guess

/-! # The cipher with a key of uniform bits

We obtain each S-box by sorting random tags. At least half of the time all tags are distinct, and then the key is
uniform. -/

noncomputable section
namespace ManyRounds.Generator
open Pke Finset Function Classical

variable {D u r : ℕ} (C : Design D u)

/-- A tag for every entry of every S-box. Any long enough strings would do as tags, and we take states. -/
abbrev Tags (r : ℕ) : Type := Fin r × Cell D × Word C.K → State D C.K

def wordOfBits : (Fin (2 * u) → F2) ≃ Word C.K :=
  Fintype.equivOfCardEq (by rw [C.card_word, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]; rfl)

/-- The cipher, with arbitrary tables as its S-boxes. -/
def withTables (S : Fin r → Cell D → Word C.K → Word C.K) (plaintext : State D C.K) : State D C.K :=
  Fin.foldl r (init := plaintext) fun x j =>
    let y := fun β => S j β (x β)
    if j.val + 1 < r then C.mix j y else y

def sampled (tags : Tags C r) : State D C.K → State D C.K :=
  withTables C fun j β => sort (wordOfBits C) fun σ => tags (j, β, σ)

theorem ex_comp_of_uniform {Ω : Type} [Finite Ω] [Nonempty Ω] {e : Ω → Ω} (h : law e = unif Ω) (φ : Ω → ℝ) :
    ((unif Ω).ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  (Law.ex_map (unif Ω) e φ).symm.trans (by rw [unif_map, h])

/-- Whatever happens under a uniform key happens at least half as often under a sampled one. -/
theorem ex_cipher_le_ex_sampled (birthday : 2 * (r * (D ^ 2 * 4 ^ u)) ^ 2 ≤ Fintype.card (State D C.K))
    {φ : (State D C.K → State D C.K) → ℝ} (nonneg : ∀ E, 0 ≤ φ E) :
    ((unif _).ex fun key => φ (C.cipher r key)) ≤ 2 * (unif (Tags C r)).ex fun tags => φ (sampled C tags) := by
  let Key := Fin r → Cell D → Equiv.Perm (Word C.K)
  -- Shuffle the tags of each S-box by a uniform permutation.
  let shuffle (key : Key) (i : Fin r × Cell D × Word C.K) := (i.1, i.2.1, key i.1 i.2.1 i.2.2)
  have uniform (key : Key) : ((unif (Tags C r)).ex fun tags => φ (sampled C fun i => tags (shuffle key i))) =
      (unif (Tags C r)).ex fun tags => φ (sampled C tags) :=
    ex_comp_of_uniform (e := fun (tags : Tags C r) i => tags (shuffle key i)) (law_restrict (e := shuffle key)
      (LeftInverse.injective (g := shuffle fun j β => (key j β).symm) fun i => by simp [shuffle]))
      fun tags => φ (sampled C tags)
  have distinct {tags : Tags C r} (h : Injective tags) :
      ((unif Key).ex fun key => φ (sampled C fun i => tags (shuffle key i))) =
        (unif Key).ex fun key => φ (C.cipher r key) := by
    let sorted : Key := fun j β => Equiv.ofBijective _ (Finite.injective_iff_bijective.1
      (sort_injective (wordOfBits C) (tags := fun σ => tags (j, β, σ)) fun _ _ same => congrArg (·.2.2) (h same)))
    refine Eq.trans ?_ (ex_comp_of_uniform (law_bijective (Group.mulLeft_bijective sorted)) fun key => φ (C.cipher r key))
    exact congrArg (unif Key).ex (funext fun key => congrArg (fun S => φ (withTables C S))
      (funext fun j => funext fun β => funext (sort_comp (wordOfBits C) (fun σ => tags (j, β, σ)) (key j β))))
  have often : 1 / 2 ≤ (unif (Tags C r)).pr Injective := by
    have collide := pr_not_injective (ι := Fin r × Cell D × Word C.K) (A := State D C.K)
    rw [Law.pr_not, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Design.card_cell, C.card_word] at collide
    have : ((r * (D ^ 2 * 4 ^ u) : ℕ) : ℝ) ^ 2 / Fintype.card (State D C.K) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) two_pos, one_mul, mul_comm]
      exact_mod_cast birthday
    linarith
  have mean : 0 ≤ (unif Key).ex fun key => φ (C.cipher r key) := Law.const_le_ex _ fun _ => nonneg _
  have lower : ((unif Key).ex fun key => φ (C.cipher r key)) * (unif (Tags C r)).pr Injective ≤
      (unif (Tags C r)).ex fun tags => (unif Key).ex fun key => φ (sampled C fun i => tags (shuffle key i)) := by
    rw [Law.pr_eq, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun tags => ?_
    split
    · next h => rw [distinct h, mul_one]
    · rw [mul_zero]; exact Law.const_le_ex _ fun _ => nonneg _
  rw [Law.ex_comm] at lower
  simp only [uniform, Law.ex_const] at lower
  have := (mul_le_mul_of_nonneg_left often mean).trans lower
  show ((unif Key).ex fun key => φ (C.cipher r key)) ≤ _
  linarith

theorem hasCirc_foldl {α β : Type} [Bits α] [Bits β] {s : ℕ} {step : α → β → Fin r → β}
    (h : ∀ j, HasCirc (fun p : α × β => step p.1 p.2 j) s) :
    HasCirc (fun p : α × β => Fin.foldl r (step p.1) p.2) (r * s) := by
  induction r with
  | zero => exact IsProj.id.snd.hasCirc.congr fun _ => Fin.foldl_zero ..
  | succ r ih =>
    exact (((h (Fin.last r)).comp ((IsProj.id.fst.hasCirc (s := 0)).prodMk
      (ih (step := fun a x j => step a x j.castSucc) fun j => h j.castSucc))).congr fun _ => Fin.foldl_succ_last ..).mono
      (by rw [Nat.succ_mul]; omega)

theorem sampled_size {B : ℕ} (two : 2 ≤ B) (rounds : r ≤ B) (cells : Fintype.card (Cell D) ≤ B)
    (words : Fintype.card (Word C.K) ≤ B) (states : Fintype.card (State D C.K) ≤ B) :
    HasCirc (fun p : Tags C r × State D C.K => sampled C p.1 p.2) (B ^ 15) := by
  have wordLength : len (Word C.K) ≤ B := Nat.lt_two_pow_self.le.trans (card_eq_two_pow_len.symm.trans_le words)
  have stateLength : len (State D C.K) ≤ B := Nat.lt_two_pow_self.le.trans (card_eq_two_pow_len.symm.trans_le states)
  have box (j : Fin r) (β : Cell D) := HasCirc.lookup (a := fun p : Tags C r × State D C.K => p.2 β)
    ((sort_size (wordOfBits C) two words wordLength states stateLength).comp_proj
      (f := fun (p : Tags C r × State D C.K) σ => p.1 (j, β, σ)) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))
  have round (j : Fin r) := (HasCirc.table fun y : State D C.K => if j.val + 1 < r then C.mix j y else y).comp
    (HasCirc.pi_const (box j))
  refine (hasCirc_foldl (step := fun (tags : Tags C r) (x : State D C.K) j =>
    let y := fun β => sort (wordOfBits C) (fun σ => tags (j, β, σ)) (x β)
    if j.val + 1 < r then C.mix j y else y) round).mono ?_
  monomial_bound two

end ManyRounds.Generator
