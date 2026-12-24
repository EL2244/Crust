import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.Scheme.Requirements
import BlockCiphers.SchemeSecurity.Background.Circuits.ShamirSecretSharing
import BlockCiphers.SchemeSecurity.Encryption.CompressionInExponentialTime
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.PublicKeys.KeyEncapsulation.RunningTimeOfChain
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey
import ThreeXors.ThinTables.RunningTime.ListingTreePaths
import ThreeXors.ThreeObjects.HintProblem.SumOfHiddenBits
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples
import ThreeXors.Background.Translation.FullLists

/-! Hardness amplification for the hint problem, by the XOR lemma. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers
open Pke KeySearch Finset Pke.Keys Pke.LocalGenerators AnyPredicate
variable {n m : ℕ}
/-- If every small circuit fails to compute a string with probability at least 1/R, then some bit of the string is
mildly hard to predict. -/
theorem xl_weak' {R : ℕ} (R0 : 0 < R) {Ω X : Type} [Finite Ω] [Nonempty Ω] [Bits X] (v : Ω → X) (z : Ω → V n) {s S : ℕ} (hs : n * (s + 1) ≤ S)
    (h : ∀ A : X → V n, HasCirc A S → ((unif Ω).pr fun ω => A (v ω) = z ω) ≤ 1 - 1 / (R : ℝ)) :
    ∃ i, XUnc s (1 - 1 / ((R * (n + 1) : ℕ) : ℝ)) v fun ω => z ω i := by
  by_contra no
  have one (i : Fin n) : ∃ C : X → F2, HasCirc C (s + 1) ∧ ((unif Ω).pr fun ω => C (v ω) ≠ z ω i) ≤ 1 / ((R * (n + 1) : ℕ) : ℝ) / 2 := by
    by_contra no'
    refine no ⟨i, fun C hC => ?_⟩
    have a := not_le.1 fun c => no' ⟨C, hC.mono (by omega), c⟩
    have b := not_le.1 fun c => no' ⟨fun x => C x + 1, HasCirc.op (· + ·) hC ((IsProj.const (1 : F2)).hasCirc (s := 0)), c⟩
    have nt := Law.pr_not (unif Ω) fun ω => C (v ω) ≠ z ω i
    have mono : ((unif Ω).pr fun ω => C (v ω) + 1 ≠ z ω i) ≤ (unif Ω).pr fun ω => ¬C (v ω) ≠ z ω i :=
      Law.pr_mono _ fun ω => (show ∀ a b : F2, a + 1 ≠ b → ¬a ≠ b by decide) _ _
    have b' := lt_of_lt_of_le b mono
    have e := Law.ex_sign_add (μ := unif Ω) (fun ω => C (v ω)) fun ω => z ω i
    refine le_trans (le_of_eq (congrArg abs e)) (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  choose C hC small using one
  have circ := HasCirc.pi_const (δ := fun _ : Fin n => F2) (f := fun x i => C i x) hC
  rw [Fintype.card_fin] at circ
  have w := h _ (circ.mono hs)
  have un := Law.pr_exists_le_card_mul_const (unif Ω) small
  rw [Fintype.card_fin] at un
  have nt := Law.pr_not (unif Ω) fun ω => (fun i => C i (v ω)) = z ω
  have mono : ((unif Ω).pr fun ω => ¬(fun i => C i (v ω)) = z ω) ≤ _ :=
    (Law.pr_mono _ fun ω hω => not_forall.1 fun c => hω (funext c)).trans un
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have r0 : (0 : ℝ) < R := Nat.cast_pos.2 R0
  have r1 : (0 : ℝ) < 1 / R := one_div_pos.2 r0
  have sm : (n : ℝ) * (1 / ((R * (n + 1) : ℕ) : ℝ) / 2) ≤ 1 / (R : ℝ) / 2 := by
    push_cast
    rw [div_div, div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg n0 r0.le
    linarith
  have w' : ((unif Ω).pr fun ω => (fun i => C i (v ω)) = z ω) ≤ 1 - 1 / (R : ℝ) := w
  linarith

/-- The public part of an instance can be taken to be a bit string. -/
theorem xl_norm' {T s : ℕ} {q : ℝ} (h : HardHintDistribution n (Fin m ⊕ Fin m) q T s) : ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (r : ℕ) (c₀ : Ω → V r) (z : Ω → V n) (f : XF r n m),
    r ≤ T ∧ HasCirc f T ∧ ∀ A : V r × XT n m → V n, HasCirc A s →
      ((unif (Ω × XT n m)).pr fun ω => A (c₀ ω.1, plant₂ (f (c₀ ω.1, z ω.1)) (z ω.1) ω.2) = z ω.1) ≤ q := by
  obtain ⟨Ω, D, _, _, _, _, c₀, z, f, l, hf, H⟩ := h
  obtain ⟨F, hF, eF⟩ := hf.exists_on_bits
  obtain ⟨e⟩ : Nonempty (Idx D ≃ Fin (len D)) := ⟨Finite.equivFin _⟩
  let num (d : D) : V (len D) := fun t => bit (e.symm t) d
  have pn : IsProj num := IsProj.pi (δ := fun _ => F2) fun t => IsProj.id.bit (e.symm t)
  let inp (y : V (len D) × V n) : Idx (D × V n) → F2 := Sum.elim (fun a : Idx D => y.1 (e a)) fun p : (_ : Fin n) × Unit => y.2 p.1
  have pi : IsProj inp := IsProj.pi (δ := fun _ => F2) fun o => by
    rcases o with a | p
    · exact (IsProj.apply (δ := fun _ => F2) (e a)).comp IsProj.id.fst
    · exact (IsProj.apply (δ := fun _ => F2) p.1).comp IsProj.id.snd
  let out (b : Idx (Fin n → Fin m ⊕ Fin m → F2) → F2) : Fin n → Fin m ⊕ Fin m → F2 := fun a j => b ⟨a, j, ()⟩
  have po : IsProj out := IsProj.pi (δ := fun _ => Fin m ⊕ Fin m → F2) fun a => IsProj.pi (δ := fun _ => F2) fun j =>
    IsProj.apply (δ := fun _ : Idx (Fin n → Fin m ⊕ Fin m → F2) => F2) ⟨a, j, ()⟩
  have same (d : D) (x : V n) : out (F (inp (num d, x))) = f (d, x) := by
    have : inp (num d, x) = bits (d, x) := funext fun o => by
      rcases o with a | p
      · exact congrArg (fun a => bit a d) (e.symm_apply_apply a)
      · rfl
    rw [this, eF]
    rfl
  refine ⟨Ω, inferInstance, inferInstance, len D, fun ω => num (c₀ ω), z, fun y => out (F (inp y)), l, po.comp_circ (hF.comp_proj pi), fun A hA => ?_⟩
  have w := H (fun p => A (num p.1, p.2)) (hA.comp_proj (IsProj.prodMk (pn.comp IsProj.id.fst) IsProj.id.snd))
  refine le_trans (Law.pr_mono _ fun ω hω => ?_) w
  exact (congrArg (fun G => A (num (c₀ ω.1), plant₂ G (z ω.1) ω.2)) (same _ _).symm).trans hω

/-- From failure probability 1/R for the whole secret to advantage 2^-E for one bit. -/
theorem amplify_hint_problem : ∃ c, ∀ n m T τ E K R : ℕ, 0 < R → R * (n + 1) ≤ 2 ^ τ → 0 < n → n ≤ 2 ^ τ → m ≤ 2 ^ τ → E ≤ 2 ^ τ → T ≤ 2 ^ τ → 7 * E + c * τ + c ≤ K →
    HardHintDistribution n (Fin m ⊕ Fin m) (1 - 1 / (R : ℝ)) T (2 ^ K) → ∃ (r v : ℕ) (f : V r × V v → Fin v → V m) (i₀ : Fin v), 2 ≤ v ∧ r ≤ 2 ^ (c * τ + c) ∧ v ≤ 2 ^ (c * τ + c) ∧
      HasCirc f (2 ^ (c * τ + c)) ∧ ¬Solved f i₀ (2 ^ E) (1 / 2 ^ E) := ⟨50, fun n m T τ E K R R0 hR' n0 hn hm hE hT hK L => by
  obtain ⟨Ω, _, _, r, c₀, z, f, hr, hf, H⟩ := xl_norm' L
  have p0 := Nat.two_pow_pos τ
  obtain ⟨ν, eν⟩ : ∃ ν, ν = R * (n + 1) * (E + 1) := ⟨_, rfl⟩
  have hν : ν ≤ 2 ^ (2 * τ + 4) := by
    rw [eν]
    exact pbu _ (pbm (pbs (x := τ) 3 (c := 8) (by omega)) (pbs (x := τ) 1 (c := 2) (by omega)))
  have p1 := Nat.two_pow_pos (2 * τ + 4)
  have p2 := Nat.two_pow_pos (2 * τ + 4 + τ)
  have hv : ν * n + 1 ≤ 2 ^ (1 + (2 * τ + 4 + τ)) := pbs 1 (c := 2) (by have := pbm hν hn; omega)
  have ν1 : ν + 1 ≤ 2 ^ (2 + (2 * τ + 4)) := pbs 2 (c := 4) (by omega)
  have ν3 : ν * 3 ≤ 2 ^ (2 + (2 * τ + 4)) := pbs 2 (c := 4) (by omega)
  have m2 : 0 + m * 2 ≤ 2 ^ (1 + τ) := pbs 1 (c := 2) (by omega)
  have a1 := pbu (E + 6 * τ + 12) (pbm hν m2)
  have a2 := pbu (E + 6 * τ + 12) (pbm hv (pbs 1 (c := 2) (Nat.mul_le_mul_left 2 (pbm hm ν1))))
  have a3 : 2 ^ E ≤ 2 ^ (E + 6 * τ + 12) := pbp (by omega)
  have p3 := Nat.two_pow_pos (E + 6 * τ + 12)
  have hs : 2 ^ E + (ν * (0 + m * 2) + (ν * n + 1) * (2 * (m * (ν + 1)))) + 1 ≤ 2 ^ (4 * (E + 1 + (2 * τ + 4))) :=
    pbu _ (pbs (x := E + 6 * τ + 12) 2 (c := 4) (by omega))
  obtain ⟨i, weak⟩ := xl_weak' R0 (fun ω : Ω × XT n m => ((c₀ ω.1, plant₂ (f (c₀ ω.1, z ω.1)) (z ω.1) ω.2) : V r × XT n m)) (fun ω => z ω.1)
    (xl_size (K := K) hn hs (by omega)) H
  have Q0 : 0 < R * (n + 1) := Nat.mul_pos R0 n.succ_pos
  have q : (1 : ℝ) ≤ ((R * (n + 1) : ℕ) : ℝ) := Nat.one_le_cast.2 Q0
  have x0 : (0 : ℝ) < 1 / ((R * (n + 1) : ℕ) : ℝ) := one_div_pos.2 (by linarith)
  have x1 : 1 / ((R * (n + 1) : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact q
  have sum := x_sum (Nat.two_pow_pos _) (by linarith) (by linarith) weak ν
  have err := xl_err (E := E) (y := 2 * τ + 4) Q0 (eν ▸ hν)
  rw [← eν] at err
  have ns := xl_not f i c₀ z sum le_rfl err
  obtain ⟨eR, hR⟩ := exists_isRenaming (XR ν r m)
  obtain ⟨eI⟩ : Nonempty (Fin (ν * n + 1) ≃ XI ν n) := ⟨(Fintype.equivFinOfCardEq xl_card).symm⟩
  refine ⟨_, _, fun y v => xlPhi f i (eR.symm y.1, fun o => y.2 (eI.symm o)) (eI v), eI.symm none, Nat.succ_le_succ (Nat.mul_pos (eν ▸ Nat.mul_pos Q0 E.succ_pos) n0), ?_, pbu _ hv, ?_, fun so => ns ?_⟩
  · have l : len (XR ν r m) = ν * (r + m) := by simp only [len_fun, len_prod, len_F2, Fintype.card_fin, mul_one]
    rw [l]
    exact pbu _ (pbm hν (pbs (x := τ) 1 (c := 2) (by omega)))
  · have pin : IsProj fun y : V (len (XR ν r m)) × V (ν * n + 1) => ((eR.symm y.1, fun o => y.2 (eI.symm o)) : _ × (XI ν n → F2)) :=
      IsProj.prodMk (hR.proj_symm.comp IsProj.id.fst) (by fun_prop)
    have pout : IsProj fun (w : XI ν n → V m) (v : Fin (ν * n + 1)) => w (eI v) := IsProj.pi fun v => IsProj.apply _
    refine (pout.comp_circ ((xl_circPhi hf i).comp_proj pin)).mono ?_
    have b1 := pbu (6 * τ + 11) (pbm hν hT)
    have b2 := pbu (6 * τ + 11) (pbm hv (pbm hm ν3))
    exact pbu _ (pbs (x := 6 * τ + 11) 1 (c := 2) (by omega))
  · have := Solved.of_rename (φ := xlPhi f i) hR.proj eI (fun ρ c v => by simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]) so
    rwa [Equiv.apply_symm_apply] at this⟩

end BlockCiphers
