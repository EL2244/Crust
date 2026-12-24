import ThreeXors.Background.RandomizedEncodings.PerfectEncodings
import Foundations.PolyTime.Bits.Renaming
import Foundations.PolyTime.Program.Tests
import Foundations.PolyTime.Search.Interpolation

/-! # The γ-local encoding in polynomial time

Lemma 12.36 with the running times of Remark 12.52. If the branching programs of a map can be written in polynomial
time, then it has a perfect γ-local encoding whose five arguments for each output bit, and whose decoder, are computable
in polynomial time (`UProgs.existsUCubicEnc`). The steps are those of `HasProgs.exists_cubicLocal`. -/

open scoped Classical

noncomputable section

namespace Pke.Unif

/-- The encoding of Ishai and Kushilevitz is computable in polynomial time from the number of nodes. -/
def TriangularEncodingIsComputable : Prop :=
  ∃ T : ∀ B, TriEnc B, (∀ B, (T B).Spec) ∧ (PTime enc fun B => (T B).rank) ∧ (PTime enc fun B => (T B).lab) ∧
    (PTime enc fun B => (T B).cst) ∧ (PTime enc fun B => (T B).co1) ∧ PTime enc fun B => (T B).co2

/-! ## The encoding of degree 3 -/

section

universe u

variable {α : Type u} {e : α → Tree} {B : α → ℕ}

@[ptime] theorem PTime.triBody {w : ∀ a, Pair (B a) → F2} (hB : PTime e B) (hw : PTime e w) :
    PTime e fun a => triBody (w a) := by
  unfold Pke.triBody
  ptime

section
variable {T : ∀ a, TriEnc (B a)} {L g : ∀ a, Pair (B a) → F2} {o : ∀ a, Entry (B a)}
  (lab : PTime e fun a => (T a).lab) (cst : PTime e fun a => (T a).cst) (co1 : PTime e fun a => (T a).co1)
  (co2 : PTime e fun a => (T a).co2) (hL : PTime e L) (hg : PTime e g)
include lab cst co1 co2 hL hg

/-- An entry of a computable encoding is computable from the edge labels, the coins and the mask. -/
theorem PTime.triEntry {y : α → F2} (hy : PTime e y) (ho : PTime e o) :
    PTime e fun a => (T a).entry (L a) (g a) (y a) (o a) := by
  have := hL.listed
  unfold TriEnc.entry TriEnc.term
  ptime
end

/-- Each field of `Alg.triEnc` is a simple formula in the numbers of the nodes. -/
theorem triangular_encoding_is_computable : TriangularEncodingIsComputable := by
  refine ⟨Alg.triEnc, Alg.triEnc_spec, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Alg.triEnc, Alg.TermOccurs, Alg.entryPos]
    ptime

end

/-! ## Computable γ-local maps and encodings -/

set_option synthInstance.maxSize 1024

universe u

variable {α : Type u} {e : α → Tree} {X Y Z : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)]
  [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]

/-- The map is γ-local, and the five arguments of an output bit are computable in polynomial time from its position. -/
def UCubicLocal (e : α → Tree) (f : ∀ a, X a → Y a) : Prop :=
  Described e (fun a (w : Fin 5 → Idx (X a) ⊕ F2) x =>
    wire (w 0) x * wire (w 1) x * wire (w 2) x + wire (w 3) x + wire (w 4) x) f

/-- This is kept by a computable projection on the input side. -/
theorem UCubicLocal.comp_proj {g : ∀ a, Y a → Z a} {f : ∀ a, X a → Y a} (hg : UCubicLocal e g) (hf : UProj e f) :
    UCubicLocal e fun a x => g a (f a x) := by
  obtain ⟨v, hv, eq⟩ := hg
  obtain ⟨w, hw, eq'⟩ := hf
  have through (a x) (s : Idx (Y a) ⊕ F2) : wire (Sum.elim (w a) .inr s) x = wire s (f a x) := by
    cases s
    exacts [(eq' a x _).symm, rfl]
  exact ⟨fun a k i => Sum.elim (w a) .inr (v a k i), by ptime, fun a x k => by simp only [eq, through]⟩

/-- It holds for the polynomial γ of five computable arguments. -/
theorem uCubicLocal_F2 {f₀ f₁ f₂ f₃ f₄ : ∀ a, X a → F2} (h₀ : UProj e f₀) (h₁ : UProj e f₁) (h₂ : UProj e f₂)
    (h₃ : UProj e f₃) (h₄ : UProj e f₄) : UCubicLocal e fun a x => f₀ a x * f₁ a x * f₂ a x + f₃ a x + f₄ a x := by
  obtain ⟨w₀, _, eq₀⟩ := Described.iff_F2.1 h₀
  obtain ⟨w₁, _, eq₁⟩ := Described.iff_F2.1 h₁
  obtain ⟨w₂, _, eq₂⟩ := Described.iff_F2.1 h₂
  obtain ⟨w₃, _, eq₃⟩ := Described.iff_F2.1 h₃
  obtain ⟨w₄, _, eq₄⟩ := Described.iff_F2.1 h₄
  exact Described.iff_F2.2 ⟨fun a => ![w₀ a, w₁ a, w₂ a, w₃ a, w₄ a], by ptime, fun a x => by
    rw [eq₀, eq₁, eq₂, eq₃, eq₄]; rfl⟩

/-- It holds for a computable projection. -/
theorem UProj.uCubicLocal {f : ∀ a, X a → Y a} (h : UProj e f) : UCubicLocal e f :=
  let ⟨w, hw, eq⟩ := h
  ⟨fun a j => ![.inr 0, .inr 0, .inr 0, .inr 0, w a j], by ptime, fun a x j => by simpa [Pke.wire] using eq a x j⟩

/-- It is kept by a computable projection on the output side. -/
theorem UProj.comp_cubicLocal {g : ∀ a, Y a → Z a} {f : ∀ a, X a → Y a} (hg : UProj e g) (hf : UCubicLocal e f) :
    UCubicLocal e fun a x => g a (f a x) := by
  obtain ⟨w, hw, eq⟩ := hg
  have bits := (Described.iff_bit.1 hf).pull
    (fun p : Σ p : Σ a, Idx (Z a), Idx (Y p.1) => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map fun a => Idx (Y a))
  have const : UProj (ext (ext e fun a => Idx (Z a)) fun _ => F2) fun p (_ : X p.1.1) => p.2 := by ptime
  refine Described.iff_bit.2 (Described.congr (Described.sumCases
    (f := fun (p : Σ a, Idx (Z a)) s x => Pke.wire s (f p.1 x)) hw ?_ ?_) fun p x => eq p.1 _ p.2)
  exacts [bits, const.uCubicLocal]

/-- Multiplying a projection by a computable constant gives a computable projection. -/
@[ptime] theorem UProj.const_mul {c : α → F2} {f : ∀ a, X a → F2} (hc : PTime e c) (h : UProj e f) :
    UProj e fun a x => c a * f a x :=
  UProj.congr (f := fun a x => if c a = 1 then f a x else 0) (by ptime) fun a x => by
    rcases F2.eq_zero_or_one (c a) with hc | hc <;> simp [hc]

@[ptime] theorem UProj.finCons {n : α → ℕ} {f : ∀ a, X a → Y a} {g : ∀ a, X a → Fin (n a) → Y a} (hf : UProj e f)
    (hg : UProj e g) : UProj e fun a x => (Fin.cons (f a x) (g a x) : Fin (n a + 1) → Y a) :=
  UProj.congr (f := fun a x (j : Fin (n a + 1)) => if h : j.val = 0 then f a x else g a x ⟨j - 1, by omega⟩)
    (by ptime) fun _ _ => funext fun j => by induction j using Fin.cases <;> simp

/-- A polynomial-time bit of degree at most 3 has a computable γ-local encoding. The coefficients of its monomials are
computed, and the monomials are masked by coins. -/
theorem exists_uCubicLocal_of_degLE {F : ∀ a, (Idx (X a) → F2) → F2} (hX : Listed e fun a => Idx (X a))
    (hF : PTime (ext e fun a => Idx (X a) → F2) fun p => F p.1 p.2) (deg : ∀ a, DegLE (F a) 3) :
    ∃ E : ∀ a, X a → V ((len (X a) + 1) ^ 3) → V ((len (X a) + 1) ^ 3) × F2,
      (∀ a, PerfectEncBy (fun x => F a (bits x)) (E a) fun y => ∑ j, y.1 j + y.2) ∧
      UCubicLocal e fun a (p : X a × _) => E a p.1 p.2 := by
  classical
  have few : PBound e fun a => (Fintype.card (Idx (X a)) + 1) ^ 3 := by ptime
  obtain ⟨c, hc, ec⟩ := PTime.exists_monVal hX (.const 3) few hF deg
  obtain ⟨m, hm⟩ := (Listed.fin (n := fun a => (len (X a) + 1) ^ 3) (by ptime)).exists_equiv hc.listed
    fun a => by simp [card_idx]
  have sum (a) : (fun x => F a (bits x)) = fun x => ∑ j, c a (m a j) * monVal (m a j) (bits x) :=
    funext fun x => (ec a _).trans ((m a).sum_comp _).symm
  refine ⟨fun a x => maskedSummands fun j => c a (m a j) * monVal (m a j) (bits x),
    fun a => sum a ▸ perfectEncBy_maskedSummands _,
    Described.prodMk (Described.lam ?_) (UProj.uCubicLocal ?_)⟩
  · refine Described.congr (uCubicLocal_F2 ?_ ?_ ?_ ?_ ?_) fun q p =>
      maskedSummands_monVal (fun j => c q.1 (m q.1 j)) (fun j => m q.1 j) (bits p.1) p.2 q.2
    all_goals ptime
  · ptime

variable [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] [∀ a, Coded (Y a)]

@[ptime] theorem PTime.ofBits_id {v : ∀ a, Idx (Y a) → F2} (h : PSpace e Y) (hv : PTime e v) :
    PTime e fun a => ofBits (Y a) id (v a) := .bitsEquiv_symm h hv

omit [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] in
/-- The map f has a perfect encoding with r coins and k output bits that is γ-local, where r, k, the arguments of each
bit and the decoder are computable in polynomial time. -/
def ExistsUCubicEnc (e : α → Tree) (f : ∀ a, X a → Y a) : Prop :=
  ∃ (r k : α → ℕ) (E : ∀ a, X a → V (r a) → V (k a)) (dec : ∀ a, V (k a) → Y a), PTime e r ∧ PTime e k ∧
    (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧ (∀ a, PerfectEncBy (f a) (E a) (dec a)) ∧
    UCubicLocal e fun a (p : X a × V (r a)) => E a p.1 p.2

/-- A map has such an encoding if each of its bits has degree at most 3 and is computable in polynomial time. -/
theorem existsUCubicEnc_of_degLE {f : ∀ a, X a → Y a} {F : ∀ q : Σ a, Idx (Y a), (Idx (X q.1) → F2) → F2}
    (hX : Listed e fun a => Idx (X a)) (hY : PSpace e Y)
    (hF : PTime (ext (ext e fun a => Idx (Y a)) fun q => Idx (X q.1) → F2) fun p => F p.1 p.2)
    (deg : ∀ q, DegLE (F q) 3) (value : ∀ a j x, bit j (f a x) = F ⟨a, j⟩ (bits x)) : ExistsUCubicEnc e f := by
  have hI := hY.idx
  obtain ⟨E, perfect, cubic⟩ := exists_uCubicLocal_of_degLE (hX.pull _ ptree_ext) hF deg
  have hq : PTime e fun a => (len (X a) + 1) ^ 3 := by ptime
  have coins : Listed e fun a => Idx (Idx (Y a) → V ((len (X a) + 1) ^ 3)) := by ptime
  have entries : PSpace e fun a => Idx (Y a) → V ((len (X a) + 1) ^ 3) × F2 := by ptime
  obtain ⟨φ, -, hφ, -⟩ := coins.exists_isRenaming
  obtain ⟨ψ, hψ, hψ', ren⟩ := entries.idx.exists_isRenaming
  have hk := PTime.len entries.idx
  refine ⟨_, _, _, _, .len coins, hk, ?_, fun a => (PerfectEncBy.of_bits (E := fun j => E ⟨a, j⟩)
    fun j => funext (value a j) ▸ perfect ⟨a, j⟩).rename (φ a).symm (ren a), hψ.comp_cubicLocal (Described.lam ?_)⟩
  · have back : PTime (ext e fun a => V (len (Idx (Y a) → V ((len (X a) + 1) ^ 3) × F2))) fun p => (ψ p.1).symm p.2 :=
      (hψ'.pull _ ptree_ext).eval (by ptime) (entries.pull _ ptree_ext) .var
    ptime
  · exact cubic.comp_proj (f := fun (i : Σ a, Idx (Y a)) (p : X i.1 × V _) => (p.1, (φ i.1).symm p.2 i.2)) (by ptime)

/-- Lemma 12.36 in polynomial time, for a map whose branching programs can be written in polynomial time (`UProgs`).
Each output bit is encoded in degree 3, and the result is encoded again. -/
theorem UProgs.existsUCubicEnc {f : ∀ a, X a → Y a} {S : α → ℕ} (h : UProgs e f S)
    (hX : Listed e fun a => Idx (X a)) (hY : PSpace e Y) (hS : PTime e S) : ExistsUCubicEnc e f := by
  have hI := hY.idx
  obtain ⟨c, hc, value⟩ := UProg.exists_pathSum h hS.weaken
  obtain ⟨T, hT, -, lab, cst, co1, co2⟩ := triangular_encoding_is_computable
  let L (a j) (z : Idx (X a) → F2) (p : Pair (S a)) : F2 := affForm (c ⟨a, j⟩ p.1 p.2) z
  -- Encode each output bit in degree 3, by Lemma 12.35.
  have first (a) := PerfectEncBy.of_bits (f := f a) fun j => funext (value ⟨a, j⟩) ▸
    (hT (S a)).perfectEncBy fun x => L a j (bits x)
  -- Encode the bits of that encoding again, as functions of the input and the first coins.
  obtain ⟨r, k, E, dec, hr, hk, hdec, second, cubic⟩ := existsUCubicEnc_of_degLE (e := e)
    (X := fun a => X a × (Idx (Y a) → Pair (S a) → F2)) (Y := fun a => Idx (Y a) → (Pair (S a) → F2) × F2)
    (f := fun a p j => (fun u => (T (S a)).entry (L a j (bits p.1)) (p.2 j) 0 (some u),
      (T (S a)).entry (L a j (bits p.1)) (p.2 j) 0 none))
    (F := fun (q : Σ a, Idx (Idx (Y a) → (Pair (S a) → F2) × F2)) z =>
      (T (S q.1)).entry (L q.1 q.2.1 fun i => z (Sum.inl i)) (fun p => z (Sum.inr ⟨q.2.1, p, ()⟩)) 0
        (Sum.elim (fun u => some u.1) (fun _ => none) q.2.2))
    (by ptime) (by ptime)
    (by
      unfold L
      refine PTime.triEntry (lab.pull _ hS.weaken.weaken) (cst.pull _ hS.weaken.weaken) (co1.pull _ hS.weaken.weaken)
        (co2.pull _ hS.weaken.weaken) ?_ ?_ (.const 0) ?_
      all_goals ptime)
    (fun q => (T _).degLE_entry (by unfold L; fun_prop) (by fun_prop) (by fun_prop) _)
    (by rintro a ⟨j, _ | _⟩ x <;> rfl)
  -- Compose the two encodings, with their coins in one string.
  have coins : Listed e fun a => Idx ((Idx (Y a) → Pair (S a) → F2) × V (r a)) := by ptime
  obtain ⟨φ, -, hφ, -⟩ := coins.exists_isRenaming
  refine ⟨_, _, _, _, .len coins, hk, ?_, fun a => ((first a).trans (second a)).rename (φ a).symm (.refl _), ?_⟩
  · simp only [Equiv.refl_symm, Equiv.refl_apply]
    ptime
  · exact cubic.comp_proj (f := fun a (p : X a × V _) => ((p.1, ((φ a).symm p.2).1), ((φ a).symm p.2).2)) (by ptime)

end Pke.Unif
