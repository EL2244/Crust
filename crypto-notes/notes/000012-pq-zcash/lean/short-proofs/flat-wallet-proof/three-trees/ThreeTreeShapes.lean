import OpeningWithTails
import CommitFirst.KernelConstantsCheck
import CommitFirst.LevelRoutineRefinement
import PairFirst
import JoinedFirst
import PairValueSecond
import PairSignatureSecond
import JoinedSecond
import ProductSecond
/-! Theorems 10 and 11 at four shapes of Appendix A. -/
namespace ThreeTrees
open CommitFirst SampledLists Pt
open ByteVerifier (Sh)
/-- J, q, D₁, n/2^d, d, ℓ, a, g_q, id, log κ, g_γ; J', log κ', q', D₂, n'/2^d', d', ℓ_A, ℓ_B, a', g'_q; …; N, w -/
def value : Sh := ⟨15, 14, 224, 8, 18, 620, 7417, 18, 8, 6, 7, 3, 3, 10, 136, 7, 16, 22, 24, 128, 12, 1, 1, 0, 0, 0, 12, 84⟩
def signature : Sh := ⟨15, 14, 226, 8, 18, 620, 7417, 18, 10, 6, 7, 3, 3, 9, 136, 7, 17, 24, 25, 128, 15, 1, 1, 0, 0, 1, 12, 71⟩
def joined : Sh := ⟨12, 15, 243, 8, 18, 944, 11316, 19, 9, 7, 7, 5, 3, 11, 145, 5, 16, 33, 35, 199, 7, 1, 1, 0, 0, 2, 13, 95⟩
def product : Sh := ⟨12, 15, 242, 8, 18, 944, 11316, 19, 11, 7, 7, 4, 3, 10, 140, 9, 16, 29, 29, 169, 6, 1, 1, 0, 0, 2, 13, 95⟩

theorem certified : ∀ s ∈ [value, signature, joined, product], Certified s := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨261, 120, 126, 10, by decide +kernel, PairFirst.row, PairValueSecond.row⟩,
    ⟨261, 120, 126, 10, by decide +kernel, certI_width (by decide) PairFirst.row, PairSignatureSecond.row⟩,
    ⟨261, 120, 126, 10, by decide +kernel, JoinedFirst.row, JoinedSecond.row⟩,
    ⟨261, 120, 126, 10, by decide +kernel, JoinedFirst.row, ProductSecond.row⟩⟩

variable {F K U X S0 : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra (ZMod 2) F]
  [Algebra (ZMod 2) K] [Algebra F K] [IsScalarTower (ZMod 2) F K] [Fintype U] [DecidableEq U]
/-- After any sound front, a prover with t moves is accepted without the two-stage extractor finding a witness with
probability at most t 2^(-132). A round with label 2^(g - 132) is ground by g bits. -/
theorem three_trees {s : Sh} (hs : s ∈ [value, signature, joined, product]) (E : Env F K U s) {front : X → Pt S0}
    {ck val W} (Wit : X → (Pl (Fin s.RD) s.mu s.J → K) → Prop)
    (hf : ∀ st om, Holds (fun o => ¬ Wit st om → ck o → val o ≠ E.L1.tv (W o) om) (front st)) (N : Type) {t v}
    (hv : SRVal id [grindL N True (gbits 132)
      ((t3 E front ck val W).tree s.eps fun st g a got => g → a → got (Wit st))] t v) : v ≤ t * (1 / 2 ^ 132) :=
  sr_sound (by positivity) hv fun _ ht => List.mem_singleton.1 ht ▸
    ⟨(opening_sound E (certified s hs) Wit hf).grindL N trivial _, lab_grind N _ _ _⟩
/-- the grinding of the rounds of the opening: samples, S, (ζ, γ), positions, γ_m, helpers, ζ', γ', positions -/
theorem grinding : [value, signature, joined, product].map (fun s => [s.eps.e0, s.eps.eE, s.eps.eL, s.eps.e1, s.eps.ez,
    s.eps.eQ, s.eps.em, s.eps.e6, s.eps.ez2, s.eps.eg2, s.eps.eQ2].map (gbits 132)) =
    [[0, 0, 0, 4, 14, 18, 8, 7, 9, 7, 12], [0, 0, 0, 4, 14, 18, 8, 7, 9, 7, 15], [0, 0, 0, 4, 14, 19, 8, 7, 10, 7, 7],
      [0, 0, 0, 4, 14, 19, 8, 7, 10, 7, 6]] := by decide +kernel
section
open ByteVerifier (lvOk)
set_option Elab.async false
/-- the levels of the four shapes, one evaluation each -/
private theorem lvOk15 : lvOk 6 15 = true := by decide +kernel
private theorem lvOk12 : lvOk 7 12 = true := by decide +kernel
private theorem lvOkLow : lvOk 3 3 = true ∧ lvOk 3 4 = true ∧ lvOk 3 5 = true := by decide +kernel
attribute [local irreducible] lvOk in
private theorem shapes_fit : ∀ s ∈ [value, signature, joined, product], s.fit = true := by
  have fit : ∀ (s : Sh) {m J m2 J2}, lvOk m J = true → lvOk m2 J2 = true → s.m = m ∧ s.J = J ∧ s.m2 = m2 ∧ s.J2 = J2 → lvOk s.m s.J = true ∧ lvOk s.m2 s.J2 = true := by
    rintro s _ _ _ _ a b ⟨rfl, rfl, rfl, rfl⟩; exact ⟨a, b⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Sh.fit, Bool.and_eq_true]
  exact ⟨⟨fit _ lvOk15 lvOkLow.1 (by decide), by decide +kernel⟩, ⟨fit _ lvOk15 lvOkLow.1 (by decide), by decide +kernel⟩,
    ⟨fit _ lvOk12 lvOkLow.2.2 (by decide), by decide +kernel⟩, ⟨fit _ lvOk12 lvOkLow.2.1 (by decide), by decide +kernel⟩⟩
end
/-- Fields, bases and points exist for the four shapes. -/
theorem env_exists : ∀ s ∈ [value, signature, joined, product],
    haveI : Fact (ByteVerifier.cOk = true) := ⟨ByteVerifier.cOk_true⟩
    Nonempty (Env ByteVerifier.E TerminalVerifier.F (Fin 128) s) := fun s hs =>
  haveI : Fact (ByteVerifier.cOk = true) := ⟨ByteVerifier.cOk_true⟩
  ⟨ByteVerifier.envV (shapes_fit s hs)⟩
/-- With no rounds in front, the statement is a linear claim (W, y), and the opening extracts an array that meets it. -/
theorem claim_sound : ∀ s ∈ [value, signature, joined, product],
    haveI : Fact (ByteVerifier.cOk = true) := ⟨ByteVerifier.cOk_true⟩
    ∃ E : Env ByteVerifier.E TerminalVerifier.F (Fin 128) s,
      Holds id ((t3 E Pt.ret (fun _ => True) Prod.snd Prod.fst).tree s.eps fun st g a got => g → a → got fun om => st.2 = E.L1.tv st.1 om) := fun s hs =>
  haveI : Fact (ByteVerifier.cOk = true) := ⟨ByteVerifier.cOk_true⟩
  (env_exists s hs).elim fun E => ⟨E, opening_sound E (certified s hs) _ fun _ _ => .ret fun n _ => n⟩
end ThreeTrees
#print axioms ThreeTrees.claim_sound
#print axioms ThreeTrees.env_exists
#print axioms ThreeTrees.certified
#print axioms ThreeTrees.three_trees
#print axioms ThreeTrees.grinding
