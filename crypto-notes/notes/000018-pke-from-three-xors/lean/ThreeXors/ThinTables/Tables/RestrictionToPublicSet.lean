import Foundations.Prob.Indist
import Foundations.Extra

/-! # Restricting a sample to a public set

The distribution `onSet` pairs a uniform seed with a sample multiplied by the indicator of the seed's set. Unlike the
view of Definition 12.46, it leaves out the indicator itself, as in Lemma 12.47(e). The restriction preserves
indistinguishability with the same size and advantage (`indist_onSet`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- Scalars act bit by bit: each bit of `a • v` is the same bit of v times one bit of a. This is how a table acts on
tables and on families and pairs of tables. -/
class Pointwise (R M : Type) [Bits R] [Bits M] [SMul R M] : Prop where
  exists_bit : ∀ j : Idx M, ∃ i : Idx R, ∀ (a : R) (v : M), bit j (a • v) = bit i a * bit j v

instance {P : Type} [Finite P] : Pointwise (P → F2) (P → F2) := ⟨fun j => ⟨j, fun _ _ => rfl⟩⟩

instance {R ι : Type} [Finite ι] {M : ι → Type} [Bits R] [∀ i, Bits (M i)] [∀ i, SMul R (M i)]
    [∀ i, Pointwise R (M i)] : Pointwise R (∀ i, M i) :=
  ⟨fun j => (Pointwise.exists_bit j.2).imp fun _ h a v => h a (v j.1)⟩

instance {R M M' : Type} [Bits R] [Bits M] [Bits M'] [SMul R M] [SMul R M'] [Pointwise R M] [Pointwise R M'] :
    Pointwise R (M × M') := ⟨by
  rintro (j | j)
  exacts [(Pointwise.exists_bit j).imp fun _ h a v => h a v.1, (Pointwise.exists_bit j).imp fun _ h a v => h a v.2]⟩

variable {α R M K K' : Type}

section Circuits
variable [Bits α] [Bits R] [Bits M] [SMul R M] [Pointwise R M] {s t : ℕ} {f : α → R} {g : α → M}

/-- Multiplying by a fixed indicator is a projection: it keeps some bits and sets the others to zero. -/
theorem isProj_const_smul (a : R) (hg : IsProj g) : IsProj fun x => a • g x := fun j => by
  obtain ⟨i, e⟩ := Pointwise.exists_bit (R := R) j
  simp only [e]
  exact (hg.bit j).const_mul (bit i a) ()

/-- The product with a fixed sample is a projection of the indicator. -/
theorem isProj_smul_const (hf : IsProj f) (v : M) : IsProj fun x => f x • v := fun j => by
  obtain ⟨i, e⟩ := Pointwise.exists_bit (R := R) j
  simp only [e, mul_comm _ (bit j v)]
  exact (hf.bit i).const_mul (bit j v) ()

end Circuits

variable [Finite K] [Nonempty K] [Finite K'] [Nonempty K']

/-- A uniform seed k, together with a sample of μ multiplied by the indicator `A k`. -/
noncomputable def onSet [SMul R M] (A : K → R) (μ : Law M) : Law (K × M) :=
  (unif K).bind fun k => μ.map fun v => (k, A k • v)

/-- The restriction of a random variable, written as a function of the seed and the variable's own coins. -/
theorem onSet_law [SMul R M] {Ω : Type} [Finite Ω] [Nonempty Ω] (A : K → R) (X : Ω → M) :
    onSet A (law X) = law fun p : K × Ω => (p.1, A p.1 • X p.2) :=
  (law_prod fun p : K × Ω => (p.1, A p.1 • X p.2)).symm

/-- What is indistinguishable remains so on every public set (Lemma 12.47(b)), since for a fixed seed the restriction is
a projection. -/
theorem indist_onSet [Bits K] [Bits R] [Bits M] [SMul R M] [Pointwise R M] {s : ℕ} {ε : ℝ} {μ ν : Law M}
    (h : μ ≈[s, ε] ν) (A : K → R) : onSet A μ ≈[s, ε] onSet A ν :=
  Indist.bind _ fun k => h.map_proj ((IsProj.const k).prodMk (isProj_const_smul (A k) .id))

end Pke.Keys
