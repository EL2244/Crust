import NikeParties.Basic.Efficient
import Shared.Complexity.Machines.PSPACE

/-!
# A function as a language

An oracle decides a language, so a function is given by the bits of its values. If the values are short, then the
function and the language can each be computed from the other.
-/

noncomputable section

namespace NikeParties

open Complexity

variable {X Y : Type} [Coded X] [Coded Y] {N : ℕ} {O H : Oracle}

/-! ## Lengths of codes -/

instance : Data Complexity.Tree := ⟨inferInstance, .tree⟩

theorem codeLength_pair (x : X) (y : Y) : codeLength (x, y) = codeLength x + codeLength y + 1 := by
  simp only [codeLength_eq]
  rfl

theorem codeLength_nat (n : ℕ) : codeLength n = 2 * n + 1 := by rw [codeLength_eq, size_enc_nat]

theorem codeLength_word_le (w : Word) : codeLength w ≤ 4 * w.length + 1 :=
  (codeLength_eq w).trans_le (Tree.size_ofBits_le w)

theorem takeD_eq_map (N : ℕ) (w : Word) : w.takeD N false = (List.range N).map (w.getD · false) := by
  induction N generalizing w with
  | zero => rfl
  | succ N ih => simp [List.range_succ_eq_map, ih, List.head?_eq_getElem?]

@[ptime] theorem ptime_takeD {α : Type} {e : α → Complexity.Tree} {N : α → ℕ} {w : α → Word} (hN : PTime e N)
    (hw : PTime e w) : PTime e fun a => (w a).takeD (N a) false := by
  simp only [takeD_eq_map]
  ptime

theorem decode_takeD [Data X] {x : X} (h : codeLength x ≤ N) : decode X ((encode x).takeD N false) = x := by
  obtain ⟨zeros, eq⟩ : encode x <+: (encode x).takeD N false :=
    List.prefix_iff_getElem?.2 fun i inside => by simp [takeD_eq_map, inside, inside.trans_le h]
  rw [← eq, decode, ofPrefix_append, Option.getD_some]

/-- The union bound over all descriptions of at most `N` bits. -/
theorem pr_exists_short_le [Data X] {Ω : Type} (μ : Law Ω) {bad : X → Ω → Prop} {C : ℝ}
    (h : ∀ x, μ.pr (bad x) ≤ C / 4 ^ N) : (μ.pr fun ω => ∃ x, codeLength x ≤ N ∧ bad x ω) ≤ C / 2 ^ N :=
  calc _ ≤ μ.pr fun ω => ∃ w ∈ words N, bad (decode X w) ω :=
        μ.pr_mono fun ω ⟨x, short, h⟩ => ⟨(encode x).takeD N false, by simp, by rwa [decode_takeD short]⟩
    _ ≤ (words N).card * (C / 4 ^ N) := μ.pr_exists_mem_le_card_mul _ fun _ _ => h _
    _ = _ := by
      rw [card_words, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      push_cast
      field_simp

/-! ## The bits of a function -/

theorem bitsOf_encode (f : X → Y) (p : X × ℕ) : bitsOf f (encode p) = (encode (f p.1)).getD p.2 false := by
  simp only [bitsOf, encode_injective.eq_iff, exists_eq_left, Bool.decide_eq_true]

theorem bitsOf_eq [Data X] (f : X → Y) (w : Word) : bitsOf f w =
    if encode (decode (X × ℕ) w) = w then (encode (f (decode (X × ℕ) w).1)).getD (decode (X × ℕ) w).2 false
    else false := by
  classical
  split_ifs with h
  · rw [← bitsOf_encode, h]
  · exact decide_eq_false fun ⟨p, eq, _⟩ => h (by rw [← eq, decode_encode])

/-- A short value can be read bit by bit. -/
theorem decode_bitsOf [Data Y] {f : X → Y} {x : X} (short : codeLength (f x) ≤ N) :
    decode Y ((List.range N).map fun i => bitsOf f (encode (x, i))) = f x := by
  simp only [bitsOf_encode, ← takeD_eq_map, decode_takeD short]

theorem Oracle.Computes.of_bitsOf [Data Y] {f : X → Y} (h : O.Computes (bitsOf f))
    (short : PBound enc fun x => codeLength (f x)) : O.Computes f := by
  obtain ⟨b, hb, le⟩ := short.exists_ptime
  have bits : O.Computes fun x => (List.range (b x)).map fun i => bitsOf f (encode (x, i)) :=
    OTime.map hb.range (OTime.pull h _ (PTime.self.weaken.pair PTime.var).encode)
  exact (bits.map fun _ w => decode Y w).congr fun x => (decode_bitsOf (le x)).symm

/-- The bits of a function that is computed from a parameter `s`. -/
protected theorem Oracle.Computes.bitsOf {S : Type} [Coded S] [Data X] {f : S → X → Y}
    (h : O.Computes fun p : S × X => f p.1 p.2) : O.Computes fun p : S × Word => bitsOf (f p.1) p.2 :=
  ((h.pull fun p : S × Word => (p.1, (decode (X × ℕ) p.2).1)).map fun p y =>
    if encode (decode (X × ℕ) p.2) = p.2 then (encode y).getD (decode (X × ℕ) p.2).2 false else false).congr
      fun _ => bitsOf_eq ..

/-! ## An oracle for PSPACE -/

/-- What is decided in polynomial time with such an oracle is decided in polynomial space. -/
theorem Oracle.Computes.spaceDec {p : X → Prop} [DecidablePred p] (h : H.Computes fun x => decide (p x))
    (hH : CompleteFor PSPACE {w | H w}) : SpaceDec enc p := by
  have mem : {w | H w} ∈ PSPACE := (karpReduces_language _).mem_PSPACE hH.1
  obtain ⟨L, hL, f, hf, same⟩ : PIn enc p (PWith PSPACE) := pIn_PWith.2 ⟨_, mem, by
    simpa only [Set.mem_ofPred_eq, Bool.decide_eq_true] using OTime.congr h fun _ => decide_eq_decide.2 .rfl⟩
  exact (spaceDec_mem (PWith_subset_PSPACE le_rfl hL) hf).congr same

/-- Conversely, one question to the oracle decides anything in polynomial space. -/
theorem exists_question [Data X] {p : X → Bool} (h : SpaceDec enc (p · = true)) (hH : CompleteFor PSPACE {w | H w}) :
    ∃ question : X → Word, PolyTime question ∧ ∀ x, H (question x) = p x := by
  obtain ⟨f, hf, same⟩ := hH.2 {w | p (decode X w)} (mem_PSPACE_iff.2 (h.pull _ (ptime_decode PTime.self)))
  exact ⟨fun x => f (encode x), by polytime, fun x => by simpa using (same (encode x)).symm⟩

end NikeParties
