import Shared.Complexity.Bits.Renaming
import Shared.Cryptography.Indist

/-! # Generators whose public index has any distribution (Section 10.1) -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

variable {W Seed : Type} [Bits W] [Finite Seed] {l m T T' S S' : ℕ} {ε ε' : ℝ}

/-- For `ω` drawn from `index` and a uniform seed `x`, the output `G ω x` looks uniform to attackers who see `ω`. -/
def Generator.Secure [Nonempty Seed] (index : Law W) (G : W → Seed → Str m) (S : ℕ) (ε : ℝ) : Prop :=
  (index.bind fun ω => law fun x => (ω, G ω x)) ≈[S, ε] index.prod (unif (Str m))

/-- There is an `(l, 2 l; T, S, ε)`-generator. It doubles a seed of `l` bits, with a circuit and an index of size `T`. -/
def HasGenerator (l T S : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (index : Law W) (G : W × Str l → Str (2 * l)), len W ≤ T ∧ HasCirc G T ∧
    Generator.Secure index (fun ω x => G (ω, x)) S ε

theorem HasGenerator.mono (h : HasGenerator l T S ε) (hT : T ≤ T') (hS : S' ≤ S) (hε : ε ≤ ε') : HasGenerator l T' S' ε' :=
  let ⟨W, _, _, index, G, short, small, secure⟩ := h
  ⟨W, inferInstance, inferInstance, index, G, short.trans hT, small.mono hT, Indist.mono secure hS hε⟩

/-- The `l` bits of the seed may be arranged in any way. -/
theorem HasGenerator.of_seed [Finite W] [AddCommGroup Seed] [Bits Seed] [LinearBits Seed] {index : Law W}
    {G : W → Seed → Str (2 * l)} (secure : Generator.Secure index G S ε) (length : len Seed = l) (short : len W ≤ T)
    (small : HasCirc (fun p : W × Seed => G p.1 p.2) T) : HasGenerator l T S ε := by
  subst length
  obtain ⟨write, wires⟩ := exists_isRenaming Seed
  refine ⟨W, inferInstance, inferInstance, index, fun p => G p.1 (write.symm p.2), short,
    small.comp_proj (IsProj.id.fst.prodMk (wires.proj_symm.comp IsProj.id.snd)), ?_⟩
  rwa [Generator.Secure, index.bind_congr fun ω => law_equiv write.symm fun x => (ω, G ω x)]

end WorstCaseLpn
