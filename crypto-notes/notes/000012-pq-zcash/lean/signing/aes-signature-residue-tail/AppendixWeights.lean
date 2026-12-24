import FormatWeights
import SharedAppendix
import TwistedFormSplit
/-! The format's weights in the form that the shared appendix checks (suffix A); simulation for cut runs. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL linInv wL frob unpack wd

lemma dC_app {L U : Type} [Field L] [Fintype L] [Fintype U] (n2 : ℕ) : ∀ (n1 : ℕ) (ψ : L ≃+* L) (δ : ℕ → L) (c : U → ℕ → L),
    dC (n2 + n1) ψ (fun s => δ s) c = dC n2 (ψ ^ 2 ^ n1) (fun s => δ (s + n1)) (dC n1 ψ (fun s => δ s) c)
  | 0, _, _, _ => by simp [dC]
  | n1 + 1, ψ, δ, c => by
    rw [pow_succ' 2 n1, pow_mul]; exact dC_app n2 n1 (ψ ^ 2) (fun s => δ (s + 1)) _
lemma dC_pad {L U : Type} [Field L] [Fintype L] [Fintype U] (n) (ψ : L ≃+* L) (δ) (w : U → ℕ → L) (k) :
    dC n ψ δ (w + pad0 k) = dC n ψ δ w + pad0 k := by
  have z : ∀ s, padAt ψ s (0 : U → L) = 0 := fun s => by funext u; simp only [padAt, Pi.zero_apply, map_zero, Pi.single_zero]
  simpa [z] using (desc_pads 0 0 0 (fun _ => 0) n ψ δ w k fun _ => 0).2

variable {P ι X Rw Y Y' Dd Sp H Cl : Type} [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [Fintype Rw] [DecidableEq Rw]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Dd] [DecidableEq Dd] [Fintype Sp] [Fintype H]
  [DecidableEq H] {κ a m q η l : ℕ}
  (z : Lay K LL ι X Rw Y Dd Sp κ a m q 3 3) (lv : Cube a × Cube m × ι → LL)
  (wb : Cube a × Cube m × ι → (Rows Rw Y Dd × Cube κ) × Fin 8)
  (xc : Cube a × Cube m × ι → (Rows Rw Y Dd × Cube κ) × Fin 8 → B) (cc : X → (Rows Rw Y Dd × Cube κ) × Fin 8 → LL)
/-- The row's table: eps lam, chi e lam, theta chi e lam, and the weights of the claims. -/
noncomputable def tabA (k : Coins K LL P X Rw Dd κ a m 3 3 η l) (ε : Cube a → LL) : (Fin 3 × Cube a × Cube m × ι) ⊕ X → LL :=
  Sum.elim (fun y => ![ε y.2.1, k.χ * eqv k.τ2 y.2.1, k.θ y.2.1 * (k.χ * eqv k.τ2 y.2.1)] y.1 *
    (lv y.2 * ((Lagrange.basis univ z.hp y.2.2.2).eval k.r * eqv k.c y.2.2.1))) k.θ'
/-- The fixed coefficients: X_sJ = sum_i phi^J(du_i) n_(s, i), J mod 8, by kind. -/
noncomputable def coefA (y : (Fin 3 × Cube a × Cube m × ι) ⊕ X) : Rows Rw Y Dd × Cube κ → ℕ → LL :=
  Sum.elim (fun y => ![(fB (wb y.2)).1, (fC (wb y.2) (xc y.2)).1, Ex duL frob 3 (pad0 fun β => eL (xc y.2 β))] y.1)
    (fun x => Ex duL frob 3 (pad0 (cc x))) y
def delA (k : Coins K LL P X Rw Dd κ a m 3 3 η l) (s : ℕ) : LL :=
  if h : s < 3 then k.δ1 ⟨s, h⟩ else k.δ2 ⟨(s - 3) % 3, by omega⟩
noncomputable def padA (k : Coins K LL P X Rw Dd κ a m 3 3 η l) (w : Rows Rw Y Dd) (j : Cube κ) : LL :=
  ex0 (k.χ • z.kpw k + ∑ s, k.δ1 s • z.k1 s + ∑ t, k.θ t • z.ka t + ∑ s, k.δ2 s • z.k2 s) (w, j) + wtsD z.Wb z.γ 0 w j
variable (hφ : z.φ = frob) (hA : ∀ t b h, z.A t b h = lv (t, b, h) • fL' fun β => eL (xc (t, b, h) β))
  (hB : ∀ t b h, z.B t b h = lv (t, b, h) • fB (wb (t, b, h)))
  (hC : ∀ t b h, z.C t b h = lv (t, b, h) • fC (wb (t, b, h)) (xc (t, b, h))) (hL : ∀ x, z.Lin x = fL' (cc x))
include hφ hA hB hC hL
/-- The verifier's weights (3 descents, theta, 3 descents) are one six-level descent of X, plus the pad weights. -/
theorem weights_A (k : Coins K LL P X Rw Dd κ a m 3 3 η l) (ε w j) : z.g k ε w j =
    dC 6 frob (fun s => delA k s) (fun s J => ∑ y, tabA z lv k ε y * coefA wb xc cc y s J) (w, j) 0 + padA z k w j := by
  have h := (fmt_weights z k lv wb xc cc hφ hA hB hC hL ε 0).2.2.2.2 w j
  rw [h]
  refine congrArg (· + padA z k w j) ?_
  let lam := fun u : Cube a × Cube m × ι => lv u * ((Lagrange.basis univ z.hp u.2.2).eval k.r * eqv k.c u.2.1)
  have p0 : ∀ (c : (Rows Rw Y Dd × Cube κ) × Fin 8 → LL) u, pad0 c u 0 = c u :=
    fun c u => Pi.single_eq_same (M := fun _ : ℕ => LL) 0 (c u)
  have e : (fun s J => ∑ y, tabA z lv k ε y * coefA wb xc cc y s J) = Ex duL frob 3
      (arr wb (fun u β => eL (xc u β)) frob 3 (fun u i => lam u * (ε u.1 * nB i + k.χ * eqv k.τ2 u.1 * nC i))
        (fun u => lam u * (k.χ * eqv k.τ2 u.1)) +
      pad0 (∑ u, (k.θ u.1 * (k.χ * eqv k.τ2 u.1) * lam u) • (fun β => eL (xc u β)) + ∑ x, k.θ' x • cc x)) := by
    have : (fun s J => ∑ y, tabA z lv k ε y * coefA wb xc cc y s J) = ∑ y, tabA z lv k ε y • coefA wb xc cc y := by
      funext s J; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [map_add, map_sum, map_smul, ← add_assoc]
    refine congrArg₂ _ (congrArg₂ _ ?_ rfl) rfl
    show ∑ u, (ε u.1 * lam u) • Ex duL frob 3 _ + ∑ u, (k.χ * eqv k.τ2 u.1 * lam u) • Ex duL frob 3 _ = _
    simp only [← map_smul, ← map_sum, ← map_add]
    congr 1
    funext β i
    simp only [arr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib, show 2 ^ 3 - 1 = 7 from rfl]
    refine sum_congr rfl fun _ _ => ?_
    split_ifs <;> ring
  have d1 : (fun s : Fin 3 => delA k s) = k.δ1 := funext fun s => dif_pos s.2
  have d2 : (fun s : Fin 3 => delA k (s + 3)) = k.δ2 := funext fun s => by fin_cases s <;> rfl
  rw [e, dC_app 3 3, d1, d2, (Ex_desc duL 0 0 3 frob k.δ1 _).1, (Ex0_desc duL 0 3 _ _ _).1, dC_pad]
  refine sum_congr rfl fun i _ => congrArg (fun g => gaC 3 (frob ^ 2 ^ 3) k.δ2 g ((w, j), i) * duL i) (funext fun β => ?_)
  simp only [Pi.add_apply, p0, (stepDescentWeights _ _ _ _ 0 _ _).1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← add_assoc,
    ← sum_add_distrib]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => by ring) rfl

omit hφ hA hB hC hL

section cut
variable {S L I : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L] [Fintype I] [DecidableEq I] {n1 n2 : ℕ}
/-- Simulation for cut runs. The real run on tape T uses coins kr T and shows cut of its messages, which reads
them up to message number stop only. coins is any causal extension with good coins that agrees with the real
coins up to there. Then what is shown is cut of uniform values, and the bound on the data rows outside J holds given it. -/
theorem Lay.sim_cut {Z : Type} (z : Lay S L ι X Rw Y Dd (I → S) κ a m q n1 n2) (x : P → S) (hx : Function.Injective x)
    (N : Fin l → S[X]) (hN : LinearIndependent S N) (hd : ∀ i, (N i).natDegree < l) (N' : Cube κ → S[X]) (j0 jz : Cube κ)
    (hz : (N' jz).degree = l) (sr : I → Rw) (hs : ∀ f i, z.tbl f (sr i) jz = f.1.1.1 i)
    (ho : ∀ s s' ζ a o i j, j ≠ jz → z.tbl (((s, ζ), a), o) (sr i) j = z.tbl (((s', ζ), a), o) (sr i) j)
    (coins : Sent S L Rw Dd κ a m q n1 n2 η l j0 → Coins S L P X Rw Dd κ a m n1 n2 η l)
    (h0 : ∀ v, eqv (coins v).ρ j0 ≠ 0) (hc : ∀ t v v', Ag t v v' → Cg t (coins v) (coins v'))
    (stop : Sent S L Rw Dd κ a m q n1 n2 η l j0 → ℕ) (cut : Sent S L Rw Dd κ a m q n1 n2 η l j0 → Z)
    (hcut : ∀ v v', Ag (stop v + 1) v v' → cut v = cut v')
    (kr : Lay.Tape S L Rw Dd (I → S) κ a m q n1 n2 η l → Coins S L P X Rw Dd κ a m n1 n2 η l)
    (hk : ∀ T, Cg (stop (z.sent (kr T) x N N' j0 T)) (kr T) (coins (z.sent (kr T) x N N' j0 T))) (w : Z) :
    pr (fun T => cut (z.sent (kr T) x N N' j0 T) = w) = pr (fun v => cut v = w) ∧
    ∀ p, (∀ v, cut v = w → ∀ i, (coins v).J i ≠ p) → ∀ c : I → S,
      pr (fun T => cut (z.sent (kr T) x N N' j0 T) = w ∧ (fun i => (z.row N N' T (sr i)).eval (x p)) = c) ≤
        pr (fun v => cut v = w) * (1 / (Fintype.card S : ℚ) ^ Fintype.card I) := by
  choose run fix _ using z.run_unique x N N' j0 coins hc
  obtain ⟨u, b⟩ := z.sim x hx N hN hd N' j0 jz hz sr hs ho coins h0 run fix
  have e : ∀ T, cut (z.sent (kr T) x N N' j0 T) = cut (run T) := fun T =>
    hcut _ _ (z.cut_ext x N N' j0 coins hc T _ _ _ rfl (fix T) _ (hk T) _ le_rfl)
  simp only [e]
  refine ⟨?_, fun p hp c => cut_bound run _ cut w c _ fun v hv => (b v p (hp v hv) c).trans (div_eq_mul_one_div _ _).le⟩
  classical
  have t : ∀ {A V : Type} [Fintype A] [Fintype V] (f : A → V) (Q : V → Prop), Unif f → pr (fun a => Q (f a)) = pr Q := by
    intro A V _ _ f Q hf
    have : pr (fun a => Q (f a)) = ∑ v, (if Q v then 1 else 0) * pr (fun a => f a = v) := by
      simp only [pr_eq_sum, ← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]; congr 1; exact sum_congr rfl fun a _ => by simp
    simp only [this, hf _, ← sum_mul]; rw [pr_eq_sum, mul_one_div]
  exact t run (cut · = w) u
end cut
end AesProofSig
#print axioms AesProofSig.weights_A
#print axioms AesProofSig.Lay.sim_cut
