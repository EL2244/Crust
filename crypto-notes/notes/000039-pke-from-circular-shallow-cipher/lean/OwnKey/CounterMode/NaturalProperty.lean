import OwnKey.Background.Addition
import OwnKey.Scheme.Requirements

/-! # A natural property breaks counter mode

One bit of each of 2^μ consecutive pads forms the truth table of a shallow function, because addition is shallow. So a
natural property rejects these bits of an encryption of zeros. If the message is uniform, then so are these bits, and
the property accepts at least half of the time. This is Case 1 in the proof of Theorem 1.1, and it never asks for an
encryption of the key. -/

namespace OwnKey
open Complexity Cryptography

variable {m n μ d e Z : ℕ}

/-- A bit of the pad is a shallow function of the number of the block. -/
theorem hasDepth_pad {f : Str n → F2} (shallow : HasDepth f d) (r : Str n) :
    HasDepth (fun p : Str μ => f (r ⊞ₙ bin n (num p + 1))) (2 * n.log2 + 4 + d) := by
  have number : IsProj fun p : Str μ => bin n (num p) := .pi fun i => by
    simp only [bin, binDigit_num]
    split_ifs <;> fun_prop
  refine (shallow.comp (hasDepth_addMod (.const (r ⊞ₙ bin n 1)) number)).congr fun p =>
    congrArg f (residue_injective ?_)
  simp only [residue_addMod, residue_bin, Nat.cast_add]
  ring

/-- If the adversary can afford a message of 2^μ blocks, then there is no natural property on μ variables. -/
theorem CircularSecure.no_natural_property {E : Key m n → Str n → Str n} (secure : CircularSecure E Z (1 / 3))
    {j : Fin n} (shallow : ∀ k, HasDepth (fun x => E k x j) d) (fits : 2 ^ μ * (n + 2) ≤ Z)
    (deep_enough : 2 * n.log2 + 4 + d ≤ e) : ¬NaturalProperty μ e := by
  rintro ⟨D, small, accepts, rejects⟩
  -- The j-th bits of the pads form a shallow table, which D rejects.
  let pads : Law (Str μ → F2) :=
    (unif _).bind fun k => law fun (r : Fin 1 → Str n) p => E k (r 0 ⊞ₙ bin n (num p + 1)) j
  have zeros : pads.pr (fun pad => D (pad + 0) = 1) = 0 := by
    simp [pads, fun k r => rejects _ ((hasDepth_pad (shallow k) r).mono deep_enough)]
  -- Ask for a message whose j-th bits are a given table, and apply D to the j-th bits of the answer.
  have hidden (table : Str μ → F2) : pads.pr (fun pad => D (pad + table) = 1) ≤ 1 / 3 := by
    let Q (_ : Fin 1) : Query m n := .message (2 ^ μ) fun p _ => table (bin μ p)
    have bits : IsProj fun (y : Answers Q) (p : Str μ) => (y 0).2 ⟨num p, num_lt p⟩ j :=
      .pi fun p => (IsProj.apply j).comp ((IsProj.apply _).comp (IsProj.apply 0).snd)
    have advantage : |pads.pr (fun pad => D (pad + fun p => table (bin μ (num p))) = 1) -
        pads.pr (fun pad => D (pad + 0) = 1)| ≤ 1 / 3 :=
      secure 1 Q (2 ^ μ) (by simp [Q, Query.size]; linarith [μ.two_pow_pos]) _ (small.comp_proj bits)
    simp only [bin_num, zeros, sub_zero] at advantage
    exact le_of_abs_le advantage
  -- For a uniform table, those bits are uniform.
  have uniform : ((unif _).ex fun table => pads.pr fun pad => D (pad + table) = 1) = (unif _).pr (D · = 1) :=
    (Law.ex_comm ..).trans <|
      (pads.ex_congr fun pad => pr_unif_comp (law_add_left pad) (D · = 1)).trans (pads.ex_const _)
  linarith [(unif _).ex_le_const hidden]

end OwnKey
