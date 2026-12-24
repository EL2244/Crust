import ThreeXors.PuncturedKeys.Explicit.Machines
import ThreeXors.PuncturedKeys.BothNotions
import ThreeXors.GeneralTheorem.ExplicitTree.PadsGivePublicKeys

/-! # The general construction, with punctured keys

This is Theorem 29.11 (`Generic.Construction`) with punctured keys added to the conclusion on encryption. It is the form
in which the construction serves other assumptions against quantum attackers, and only other papers need it. The
attackers are still ordinary circuits. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Generic
open ThreeXors

/-- `Construction`, for schemes that also have punctured keys. For encryption, the level of the hypothesis is at most
2^m. -/
def ConstructionWithPuncturedKeys (κ c₀ : Nat) : Prop := ∃ a₀ a,
  EncryptsWithPuncturedKeys (fun ((W, j, m) : Nat × Nat × Nat) => Setting c₀ W j ∧ c₀ ≤ m)
    (fun (W, j, m) => [W, j, m]) a₀ (fun (_, j, m) => U κ j ^ 2 * m) (fun (_, _, m) => m)
    (fun (W, j, m) β => a * (β + U κ j ^ 2 * m) ≤ 2 ^ m ∧
      ∀ z ∈ [m, U κ j * m], Hypothesis κ W j z (a * (β + U κ j ^ 2 * m))) ∧
  Obfuscates (fun ((W, j, m) : Nat × Nat × Nat) => Setting c₀ W j ∧ c₀ ≤ m)
    (fun (W, j, m) => [W, j, m]) a₀ (fun (_, j, m) => U κ j ^ 2 * m) (fun (_, _, m) => m)
    fun (W, j, m) β => ∀ z ∈ [m, U κ j * m], Hypothesis κ W j z (a * (β + U κ j ^ 2 * m))

/-! ## Fewer indices and a stronger hypothesis -/

variable {ι : Type} {Ok Ok' : ι → Prop} {args : ι → List Nat} {a₀ : Nat} {n m : ι → Nat} {H H' : ι → Nat → Prop}

/-- The same machine serves fewer indices. -/
theorem Runs.restrict {a b : ι → Nat} {f : ∀ i, ThreeXors.Bits (Fin (a i)) → ThreeXors.Bits (Fin (b i))}
    (h : Runs Ok args n f) (fewer : ∀ i, Ok' i → Ok i) : Runs Ok' args n f :=
  let ⟨M, c, runs⟩ := h
  ⟨M, c, fun i ok => runs i (fewer i ok)⟩

/-- The same schemes serve fewer indices and a stronger hypothesis. -/
theorem EncryptsWithPuncturedKeys.restrict (h : EncryptsWithPuncturedKeys Ok args a₀ n m H) (fewer : ∀ i, Ok' i → Ok i)
    (stronger : ∀ i β, Ok' i → H' i β → H i β) : EncryptsWithPuncturedKeys Ok' args a₀ n m H' := by
  obtain ⟨S, key, encrypt, decrypt, good⟩ := h
  refine ⟨S, key.restrict fewer, encrypt.restrict fewer, decrypt.restrict fewer, fun i ok => ?_⟩
  obtain ⟨lengths, correct, secure⟩ := good i (fewer i ok)
  exact ⟨lengths, correct, fun β hyp => secure β (stronger i β ok hyp)⟩

open Pke.GeneralProof in
/-- So do the same obfuscators. -/
theorem Obfuscates.restrict (h : Obfuscates Ok args a₀ n m H) (fewer : ∀ i, Ok' i → Ok i)
    (stronger : ∀ i β, Ok' i → H' i β → H i β) : Obfuscates Ok' args a₀ n m H' := by
  obtain ⟨O, obf, eval, good⟩ := h
  refine ⟨O, obf.restrict fun q ok => ⟨fewer _ ok.1, ok.2⟩, eval.restrict fun q ok => ⟨fewer _ ok.1, ok.2⟩,
    fun q ok => ?_⟩
  refine Rat.le_trans (prob_mono _ fun w bad => ?_) (good q ⟨fewer _ ok.1, ok.2⟩)
  exact fun fine => bad ⟨fine.1, fun β hyp => fine.2 β (stronger _ β ok.1 hyp)⟩

end Generic

namespace Pke.GeneralProof
open Pke.Cca Pke.IndependentFactors

variable {c₀ c₁ : ℕ} {i : ℕ × ℕ × ℕ}

/-- A setting and scale that are admissible for a constant are so for every smaller one. -/
theorem Ok.mono (h : Ok c₁ i) (le : c₀ ≤ c₁) : Ok c₀ i :=
  have square := Nat.pow_le_pow_left le 2
  ⟨⟨h.1.1, h.1.2.1, (Nat.mul_le_mul_right _ square).trans h.1.2.2.1,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 square)).trans h.1.2.2.2⟩, le.trans h.2⟩

/-- The numbers W, j and m are at most the number of coordinates. -/
theorem Ok.le_top (h : Ok c₀ i) (large : Generic.Large Sig.ka c₀) : 0 < top i ∧ ∀ x ∈ args i, x ≤ top i := by
  obtain ⟨W, j, m⟩ := i
  have pos : 0 < c₀ := lt_of_lt_of_le (by decide) large.2.1
  have hm : 0 < m := pos.trans_le h.2
  have hj := j.lt_two_pow_self
  have hW : W + 12 ≤ 2 ^ j :=
    ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos four_pos (Nat.pow_pos pos)))).trans
      h.1.2.2.2
  have hω : 2 ^ j ≤ U j ^ 2 :=
    (Nat.le_self_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (six_le ..))) _).trans
      (Nat.le_self_pow two_ne_zero (U j))
  have left : U j ^ 2 ≤ top (W, j, m) := Nat.le_mul_of_pos_right _ hm
  have right : m ≤ top (W, j, m) := Nat.le_mul_of_pos_left _ (show 0 < U j ^ 2 by omega)
  refine ⟨by omega, fun x hx => ?_⟩
  simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

/-- The hypothesis of Definition 29.5 at the scales m and U m, in the form that the proof uses. -/
theorem Ok.both (h : Ok c₀ i) (pos : 0 < c₀) {L : ℕ}
    (hyp : ∀ z ∈ [i.2.2, U i.2.1 * i.2.2], Generic.Hypothesis Sig.ka i.1 i.2.1 z L) : Both i L :=
  ⟨hypIn padsIff shallowIn (pos.trans_le h.2) (hyp _ List.mem_cons_self),
    hypIn padsIff shallowIn (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (pos.trans_le h.2))
      (hyp _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- The levels that are lost in the construction and in padding are together O(β + n). -/
private theorem loss_le {a b A B : ℕ} (ha : a ≤ A) (hb : b < B) (β n : ℕ) : a * (β + b * n + n) ≤ A * B * (β + n) := by
  rw [mul_assoc, mul_add B, add_assoc, ← Nat.succ_mul]
  exact Nat.mul_le_mul ha (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (Nat.mul_le_mul_right _ hb))

/-- The general construction has punctured keys. The obfuscators are those of Theorem 29.11(b), and the constants are
large enough for both. -/
theorem construction_with_punctured_keys :
    ∃ c₀, Generic.Large Sig.ka c₀ ∧ Generic.ConstructionWithPuncturedKeys Sig.ka c₀ := by
  -- Build the schemes and the obfuscators, each with constants of their own.
  obtain ⟨c₁, a₁, large₁, schemes⟩ := schemes_for_all_settings
    (Notion.FromChain.and Notion.secure_fromChain Notion.punctured_fromChain)
    (pairSt (scaleSt fitSt tabsSt gensSt lawsSt))
  obtain ⟨c₂, a₂, large₂, -, obfuscators⟩ := eng
  -- Pad their lengths to powers of two, and find one machine for each map.
  have small {c₀ : ℕ} (large : Generic.Large Sig.ka c₀) (i) (ok : Ok c₀ i) : ∀ x ∈ args i, x ≤ 2 ^ top i :=
    fun x hx => ((ok.le_top large).2 x hx).trans Nat.lt_two_pow_self.le
  obtain ⟨b₁, schemes⟩ := SchemesWith.encrypts (k := 3) (m := fun i => i.2.2)
    (H := fun i β => Both i (a₁ * (β + top i))) (fun i ok => ⟨(Ok.le_top ok large₁).1, rfl, small large₁ i ok⟩) schemes
  obtain ⟨b₂, obfuscators⟩ := obfuscates (k := 3) (m := fun i => i.2.2) (H := fun i β => Both i (a₂ * (β + top i)))
    (fun i ok => ⟨(Ok.le_top ok large₂).1, (Ok.le_top ok large₂).2 _ (by simp [args]), rfl, small large₂ i ok⟩)
    obfuscators 0
  -- Take constants that are large enough for both.
  have large : Generic.Large Sig.ka (c₁ + c₂) :=
    ⟨large₁.1, le_add_right large₁.2.1, le_add_right large₁.2.2.1, le_add_right large₁.2.2.2⟩
  have pos : 0 < c₁ + c₂ := lt_of_lt_of_le (by decide) large.2.1
  refine ⟨c₁ + c₂, large, b₁ + b₂, (a₁ + a₂ + 1) * (2 * (b₁ + b₂) + 7), ?_, ?_⟩
  · refine (schemes _ (Nat.le_add_right ..)).restrict (Ok' := Ok (c₁ + c₂)) (fun _ ok => ok.mono (Nat.le_add_right ..))
      fun i β ok hyp => ⟨le_trans ?_ hyp.1, ?_⟩
    · exact le_trans (by omega) (loss_le (a := 1) (b := 2 * (b₁ + b₂) + 6) (by omega) (by omega) β (top i))
    · have le := loss_le (a := a₁) (A := a₁ + a₂ + 1) (by omega) (Nat.lt_succ_self (2 * (b₁ + b₂) + 6)) β (top i)
      exact ⟨(ok.both pos hyp.2).1.mono le, (ok.both pos hyp.2).2.mono le⟩
  · refine (obfuscators _ (Nat.le_add_left ..)).restrict (Ok' := Ok (c₁ + c₂))
      (fun _ ok => ok.mono (Nat.le_add_left ..)) fun i β ok hyp => ?_
    have le := loss_le (a := a₂) (A := a₁ + a₂ + 1) (b := b₁ + b₂ + 0) (B := 2 * (b₁ + b₂) + 7) (by omega)
      (by omega) β (top i)
    exact ⟨(ok.both pos hyp).1.mono le, (ok.both pos hyp).2.mono le⟩

end Pke.GeneralProof
