import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Probability.XorLemmaForGenerators
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! The XOR of independent bits that are somewhat hard to predict is pseudorandom. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical Pke.LocalGenerators KeySearch

variable {Ω A : Type} [Finite Ω] [Nonempty Ω] [Bits A] [Finite A] [Nonempty A] {f : Ω → A → F2} {N M l s : ℕ}

def xo_g (le : N ≤ M) (p : Fin N) (q : (Fin M → A) × A) : Fin N → A := Function.update (fun i => q.1 (i.castLE le)) p q.2

theorem xo_law (le : N ≤ M) (p : Fin N) : (law fun ω : Ω × (Fin M → A) × A => ((xo_g le p ω.2, ω.1) : (Fin N → A) × Ω)) = unif _ := by
  have l1 : (law fun q : (Fin M → A) × A => ((fun i => q.1 (i.castLE le), q.2) : (Fin N → A) × A)) = unif _ :=
    law_pair_unif (X := fun (z : Fin M → A) (i : Fin N) => z (i.castLE le)) (Y := fun _ (y : A) => y)
      (law_restrict (Fin.castLE_injective le)) fun _ => law_id
  have up : (law fun q : (Fin N → A) × A => Function.update q.1 p q.2) = unif (Fin N → A) := by
    let e : (Fin N → A) × A ≃ (Fin N → A) × A := ⟨fun q => (Function.update q.1 p q.2, q.1 p), fun q => (Function.update q.1 p q.2, q.1 p),
      fun q => by simp, fun q => by simp⟩
    exact law_fst_of_bijective e.bijective
  have l2 : law (xo_g (A := A) le p) = unif _ := (law_comp l1 fun q : (Fin N → A) × A => Function.update q.1 p q.2).trans up
  have l3 := law_pair_unif (X := xo_g (A := A) le p) (Y := fun _ (y : Ω) => y) l2 fun _ => law_id
  exact (law_equiv (Equiv.prodComm Ω ((Fin M → A) × A)) fun q : ((Fin M → A) × A) × Ω => ((xo_g le p q.1, q.2) : (Fin N → A) × Ω)).trans l3

theorem xo_err (le : N ≤ M) (h : HardToPredict f M l s) (p : Fin N) (C : (Fin N → A) × V N → F2) (hC : HasCirc C s) :
    1 / (l : ℝ) ≤ (unif ((Fin N → A) × Ω)).pr fun ω => C (ω.1, xPre p.1 fun i => f ω.2 (ω.1 i)) ≠ f ω.2 (ω.1 p) := by
  have pg : IsProj fun z : ((Fin M → A) × V M) × A => xo_g le p (z.1.1, z.2) := IsProj.pi fun i => by
    unfold xo_g
    by_cases e : i = p
    · subst e; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne e]; fun_prop
  have pj : IsProj fun z : ((Fin M → A) × V M) × A => ((xo_g le p (z.1.1, z.2), xPre p.1 fun i : Fin N => z.1.2 (i.castLE le)) : (Fin N → A) × V N) :=
    IsProj.prodMk pg (xPre_proj _ (by fun_prop))
  have o := h _ (hC.comp_proj pj)
  rw [← xo_law (Ω := Ω) le p, pr_law]
  refine o.trans (Law.pr_mono _ fun ω hω => ?_)
  have e1 : xo_g le p ω.2 p = ω.2.2 := by simp [xo_g]
  have e2 : (xPre p.1 fun i : Fin N => f ω.1 (xo_g le p ω.2 i)) = xPre p.1 fun i : Fin N => f ω.1 (ω.2.1 (i.castLE le)) := funext fun i => by
    unfold xPre
    by_cases c : i.1 < p.1
    · have : i ≠ p := fun e => by rw [e] at c; omega
      simp only [ite_eq_left c, xo_g, Function.update_of_ne this]
    · simp only [ite_eq_right c]
  show C (xo_g le p ω.2, xPre p.1 fun i : Fin N => f ω.1 (xo_g le p ω.2 i)) ≠ f ω.1 (xo_g le p ω.2 p)
  rw [e1, e2]
  exact hω

theorem xo_bit (le : N ≤ M) (h : HardToPredict f M l (s + 1)) (p : Fin N) :
    XUnc s (1 - 1 / (l : ℝ)) (fun ω : (Fin N → A) × Ω => ((ω.1, xPre p.1 fun i => f ω.2 (ω.1 i)) : (Fin N → A) × V N)) fun ω => f ω.2 (ω.1 p) := by
  intro C hC
  have a := xo_err le h p C (hC.mono (by omega))
  have b := xo_err le h p (fun x => C x + 1) (HasCirc.op (· + ·) hC ((IsProj.const (1 : F2)).hasCirc (s := 0)))
  have nt := Law.pr_not (unif ((Fin N → A) × Ω)) fun ω => C (ω.1, xPre p.1 fun i => f ω.2 (ω.1 i)) ≠ f ω.2 (ω.1 p)
  have mono : ((unif ((Fin N → A) × Ω)).pr fun ω => C (ω.1, xPre p.1 fun i => f ω.2 (ω.1 i)) + 1 ≠ f ω.2 (ω.1 p)) ≤
      (unif ((Fin N → A) × Ω)).pr fun ω => ¬C (ω.1, xPre p.1 fun i => f ω.2 (ω.1 i)) ≠ f ω.2 (ω.1 p) :=
    Law.pr_mono _ fun ω => (show ∀ a b : F2, a + 1 ≠ b → ¬a ≠ b by decide) _ _
  have b' := le_trans b mono
  have e := Law.ex_sign_add (μ := unif ((Fin N → A) × Ω)) (fun ω => C (ω.1, xPre p.1 fun i => f ω.2 (ω.1 i))) fun ω => f ω.2 (ω.1 p)
  have z : (0 : ℝ) ≤ 1 / (l : ℝ) := by positivity
  refine le_trans (le_of_eq (congrArg abs e)) (abs_le.2 ⟨?_, ?_⟩) <;> linarith

theorem xo_size {N ν τ E K K' : ℕ} (hM : N ≤ 2 ^ τ) (hν : ν ≤ 2 ^ τ) (hK : K' + 30 * (E + τ + 1) ≤ K) :
    (2 ^ (E + 2 * τ + 2)) ^ 2 * (2 ^ K' + ν * N + 1) + 16 * (2 * (2 ^ (E + 2 * τ + 2)) ^ 2 + 3) ^ 3 + 1 ≤ 2 ^ K := by
  have a1 : ν * N ≤ 2 ^ (K' + 2 * τ) := pbu _ (pbm hν hM)
  have a2 : 2 ^ K' ≤ 2 ^ (K' + 2 * τ) := pbp (by omega)
  have a3 := Nat.two_pow_pos (K' + 2 * τ)
  have a4 : 2 ^ K' + ν * N + 1 ≤ 2 ^ (K' + 2 * τ + 2) := by rw [pow_add _ _ 2]; omega
  have b1 : (2 ^ (E + 2 * τ + 2)) ^ 2 * (2 ^ K' + ν * N + 1) ≤ 2 ^ (K - 2) :=
    (Nat.mul_le_mul_left _ a4).trans (by rw [← pow_mul, ← pow_add]; exact pbp (by omega))
  have c1 : 2 * (2 ^ (E + 2 * τ + 2)) ^ 2 + 3 ≤ 2 ^ ((E + 2 * τ + 2) * 2 + 3) := by
    rw [← pow_mul, pow_add _ _ 3]; have := Nat.two_pow_pos ((E + 2 * τ + 2) * 2); omega
  have b2 : 16 * (2 * (2 ^ (E + 2 * τ + 2)) ^ 2 + 3) ^ 3 ≤ 2 ^ (K - 2) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left c1 3)).trans (by
      rw [← pow_mul, show 16 = 2 ^ 4 from rfl, ← pow_add]; exact pbp (by omega))
  have d := Nat.two_pow_pos (K - 2)
  have e : 2 ^ K = 2 ^ (K - 2) * 4 := by rw [show 4 = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega
  omega

theorem xo_small {N ν τ E l : ℕ} (hM : N ≤ 2 ^ τ) (hν : ν ≤ 2 ^ τ) (l0 : 0 < l) (hE : l * (E + τ + 3) ≤ ν) (h0 : 0 ≤ 1 - 1 / (l : ℝ)) (h1 : 1 - 1 / (l : ℝ) ≤ 1) :
    (N : ℝ) * ((1 - 1 / (l : ℝ)) ^ ν + ν / ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ)) ≤ 1 / 2 ^ E := by
  have m : (N : ℝ) ≤ 2 ^ τ := by exact_mod_cast hM
  have n : (ν : ℝ) ≤ 2 ^ τ := by exact_mod_cast hν
  have t : (0 : ℝ) < 2 ^ τ := by positivity
  have u : (0 : ℝ) < 2 ^ E := by positivity
  have a : (1 - 1 / (l : ℝ)) ^ ν ≤ 1 / (2 ^ E * 2 ^ τ * 8) := by
    refine (pow_le_pow_of_le_one h0 h1 hE).trans ?_
    rw [pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg h0 _) (CellTable.half_pow l0) _).trans (le_of_eq ?_)
    rw [one_div_pow, pow_add, pow_add]; norm_num
  have b : (ν : ℝ) / ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ) ≤ 1 / (2 ^ E * 2 ^ τ * 4) := by
    have : ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ) = 2 ^ E * 2 ^ τ * 4 * 2 ^ τ := by
      push_cast; rw [two_mul, pow_add, pow_add, pow_add]; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos u t) (show (0 : ℝ) < 4 by norm_num)]
  calc (N : ℝ) * _ ≤ 2 ^ τ * (1 / (2 ^ E * 2 ^ τ * 8) + 1 / (2 ^ E * 2 ^ τ * 4)) :=
        mul_le_mul m (add_le_add a b) (add_nonneg (pow_nonneg h0 _) (by positivity)) t.le
    _ = 3 / 8 * (1 / 2 ^ E) := by field_simp; ring
    _ ≤ _ := by have : (0 : ℝ) < 1 / 2 ^ E := by positivity
                linarith

theorem xo_fin {ν τ E K K' : ℕ} (le : N ≤ M) (hM : N ≤ 2 ^ τ) (hν : ν ≤ 2 ^ τ) (l0 : 0 < l) (hE : l * (E + τ + 3) ≤ ν)
    (hK : K' + 30 * (E + τ + 1) ≤ K) (h : HardToPredict f M l (2 ^ K)) :
    Pseudorandom (2 ^ K') (1 / 2 ^ E) fun ω : Fin ν → (Fin N → A) × Ω =>
      ((fun p => (ω p).1, fun i => ∑ p, f (ω p).2 ((ω p).1 i)) : (Fin ν → Fin N → A) × V N) := by
  have q : (1 : ℝ) ≤ l := Nat.one_le_cast.2 l0
  have x0 : (0 : ℝ) < 1 / (l : ℝ) := one_div_pos.2 (by linarith)
  have x1 : 1 / (l : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact q
  have hA : (law fun ω : (Fin N → A) × Ω => ω.1) = unif _ := (law_fst fun a : Fin N → A => a).trans law_id
  have h' : HardToPredict f M l _ := fun C hC => h C (hC.mono (xo_size hM hν hK))
  have key := x_chain (s := 2 ^ K') (A := fun (ω : Fin ν → (Fin N → A) × Ω) p => (ω p).1) (Z := fun ω i => ∑ p, f (ω p).2 ((ω p).1 i))
    (ρ := (1 - 1 / (l : ℝ)) ^ ν + ν / ((2 ^ (E + 2 * τ + 2) : ℕ) : ℝ)) (law_pi_unif fun _ => hA) fun p => by
      have b := x_sum (s := 2 ^ K' + ν * N) (Nat.two_pow_pos (E + 2 * τ + 2)) (by linarith) (by linarith) (xo_bit le h' p) ν
      have c : HasCirc (fun z : Fin ν → (Fin N → A) × V N => ((fun i => (z i).1, ∑ i, (z i).2) : (Fin ν → Fin N → A) × V N)) (ν * N) := by
        have c1 : HasCirc (fun z : Fin ν → (Fin N → A) × V N => fun i => (z i).1) 0 := IsProj.hasCirc (by fun_prop)
        have c2 := HasCirc.sum (s := 0) Finset.univ fun (i : Fin ν) _ => IsProj.hasCirc (f := fun z : Fin ν → (Fin N → A) × V N => (z i).2) (by fun_prop)
        exact (c1.prodMk c2).mono (by simp)
      have d := b.comp c
      have e1 : (fun ω : Fin ν → (Fin N → A) × Ω => (((fun i => (ω i).1), ∑ i, xPre p.1 fun j => f (ω i).2 ((ω i).1 j)) : (Fin ν → Fin N → A) × V N)) =
          fun ω => (fun i => (ω i).1, xPre p.1 fun j => ∑ i, f (ω i).2 ((ω i).1 j)) :=
        funext fun ω => Prod.ext rfl (funext fun j => by
          simp only [Finset.sum_apply, xPre]
          by_cases h : j.1 < p.1 <;> simp [h])
      rw [← e1]
      exact d
  exact key.mono le_rfl (xo_small hM hν l0 hE (by linarith) (by linarith))

theorem xorLemmaStep : XorLemmaStep := ⟨30, fun Ω A I _ _ _ _ _ _ f M l ν τ E K K' le hM hν l0 hE hK h => by
  have p := xo_fin le hM hν l0 hE hK h
  obtain ⟨e⟩ : Nonempty (I ≃ Fin (Fintype.card I)) := ⟨Fintype.equivFin I⟩
  generalize Fintype.card I = N at p e
  let R : (Fin ν → I → A) × (Fin ν → Ω) ≃ (Fin ν → (Fin N → A) × Ω) :=
    ⟨fun ω q => (fun j => ω.1 q (e.symm j), ω.2 q), fun z => (fun q i => (z q).1 (e i), fun q => (z q).2), fun ω => by simp, fun z => by simp⟩
  let O : (Fin ν → Fin N → A) × V N ≃ (Fin ν → I → A) × (I → F2) :=
    ⟨fun z => (fun q i => z.1 q (e i), fun i => z.2 (e i)), fun z => (fun q j => z.1 q (e.symm j), fun j => z.2 (e.symm j)), fun ω => by simp, fun z => by simp⟩
  have po : IsProj fun z : (Fin ν → Fin N → A) × V N => ((fun q i => z.1 q (e i), fun i => z.2 (e i)) : (Fin ν → I → A) × (I → F2)) := by fun_prop
  have p2 := Pseudorandom.map_proj (p.comp_key (law_bijective R.bijective)) (f := O) po (law_bijective O.bijective)
  have same : (fun ω : (Fin ν → I → A) × (Fin ν → Ω) => ((ω.1, fun i : I => ∑ p, f (ω.2 p) (ω.1 p i)) : (Fin ν → I → A) × (I → F2))) =
      fun ω => O (fun p => (R ω p).1, fun i => ∑ p, f (R ω p).2 ((R ω p).1 i)) := funext fun ω => by
    show _ = ((fun q i => ω.1 q (e.symm (e i)), fun i => ∑ p, f (ω.2 p) (ω.1 p (e.symm (e i)))) : (Fin ν → I → A) × (I → F2))
    simp only [Equiv.symm_apply_apply]
  rw [same]
  exact p2⟩

end BlockCiphers.LargeSBoxes
