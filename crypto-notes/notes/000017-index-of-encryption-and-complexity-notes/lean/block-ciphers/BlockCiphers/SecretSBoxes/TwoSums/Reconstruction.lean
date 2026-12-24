import BlockCiphers.SecretSBoxes.TwoSums.ClassNames
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! The hidden bits and a few further samples determine a function of two sums. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)
theorem reconstructionStep (hi : HittingStep) (pk : SelectionStep) : ReconstructionStep := ⟨20, fun Ky X T Λ _ _ _ _ _ n n' u w D τ ok pe hu hn => by
  obtain ⟨p1, c1, h1⟩ := pk (V u) (V u)
  obtain ⟨p2, c2, h2⟩ := pk (Fin (2 ^ (2 * u) * (τ + 2 * u + 5))) (V w)
  have p0 := Nat.two_pow_pos τ
  have tt : τ ≤ 2 ^ τ := pbl le_rfl
  have hm : 2 ^ (2 * u) * (τ + 2 * u + 5) ≤ 2 ^ (3 * τ + 3) :=
    pbu _ (pbm (pbp (show 2 * u ≤ 2 * τ by omega)) (show τ + 2 * u + 5 ≤ 2 ^ (3 + τ) from pbs 3 (c := 8) (by omega)))
  have cv : Fintype.card (V u) = 2 ^ u := by simp
  have c2u : Fintype.card (E2 u) = 2 ^ (2 * u) := by rw [Fintype.card_prod, cv, two_mul, pow_add]
  have bad (k : Ky) := hi (Λ × E2 u) X (Fin (2 ^ (2 * u) * (τ + 2 * u + 5)))
    (fun r x => (D.a k r.1 (D.cut (D.txt k x) r.1).1, D.a' k r.1 (D.cut (D.txt k x) r.1).1) = r.2) (2 ^ (2 * u)) (τ + 2 * u) 5 (Nat.two_pow_pos _)
    (by rw [Fintype.card_prod, c2u]; exact pbm ok.cΛ le_rfl) (by rw [Fintype.card_fin]) fun r _ => by
      have e := pr_eq_of_unif ((law_comp (ok.uni k r.1) fun p => (D.a k r.1 p, D.a' k r.1 p)).trans (pe.uni k r.1)) r.2
      rw [c2u] at e
      exact e.ge
  rw [Fintype.card_fin] at c2
  generalize 2 ^ (2 * u) * (τ + 2 * u + 5) = m at p2 c2 h2 hm bad
  have lu : len (V u) = u := by simp
  have lw : len (V w) = w := by simp
  have l2 : len (E2 u) = 2 * u := by simp; omega
  rw [cv, lu] at c1
  rw [lw] at c2
  have u1 := pbp hu
  have u2 := pbl hu
  have s1 : 2 ^ u * (3 * u + 3) + 2 ^ u + 2 ^ u * 2 ^ u * (2 * u + 2 * 2 ^ u) ≤ 2 ^ (2 + (3 * τ + 3)) := by
    have b1 := pbu (3 * τ + 3) (pbm u1 (show 3 * u + 3 ≤ 2 ^ (3 + τ) from pbs 3 (c := 8) (by omega)))
    have b2 := pbu (3 * τ + 3) u1
    have b3 := pbu (3 * τ + 3) (pbm (pbm u1 u1) (show 2 * u + 2 * 2 ^ u ≤ 2 ^ (2 + τ) from pbs 2 (c := 4) (by omega)))
    exact pbs 2 (c := 4) (by omega)
  have cN (l : Λ) : HasCirc (rc_N (n := n) (n' := n') p1 l) (2 ^ (4 * τ + 5)) :=
    (rc_cN p1 (rc_circ p1 c1) l).mono (pbu _ (pbm (show n + 2 + (n' + 2) ≤ 2 ^ τ by omega) s1))
  have nm := rc_names h1 D ok.inj pe
  generalize rc_N (Λ := Λ) (n := n) (n' := n') p1 = N at cN nm
  let In : Type := ((Sw (rc_J Λ n n') u → F2) × (Fin m → T)) × (I2 n n' → V u)
  let R : In → rc_J Λ n n' → V w := fun x j =>
    p2 (fun i => if N j.1 (x.1.1, (D.cut (x.1.2 i) j.1).1) = N j.1 (x.1.1, x.2) then 1 else 0, fun i => (D.cut (x.1.2 i) j.1).2)
  have ct (l : Λ) (i : Fin m) : HasCirc (fun x : In => D.cut (x.1.2 i) l) (2 ^ τ) :=
    (IsProj.apply (δ := fun _ : Λ => (I2 n n' → V u) × V w) l).comp_circ (ok.circ.comp_proj (f := fun x : In => x.1.2 i) (by fun_prop))
  have one (j : rc_J Λ n n') : HasCirc (fun x => R x j) (m * (3 * w + 3) + (m * (2 ^ (4 * τ + 5) + (0 + 2 ^ τ) + 2 ^ (4 * τ + 5) + 2 * (2 * u)) + m * 2 ^ τ)) := by
    have a := HasCirc.pi_const (δ := fun _ : Fin m => F2)
      (f := fun (x : In) i => if N j.1 (x.1.1, (D.cut (x.1.2 i) j.1).1) = N j.1 (x.1.1, x.2) then 1 else 0) fun i =>
      HasCirc.eqTest ((cN j.1).comp ((IsProj.hasCirc (s := 0) (f := fun x : In => x.1.1) (by fun_prop)).prodMk (IsProj.id.fst.comp_circ (ct j.1 i))))
        ((cN j.1).comp_proj (f := fun x : In => (x.1.1, x.2)) (by fun_prop))
    have b := HasCirc.pi_const (δ := fun _ : Fin m => V w) (f := fun (x : In) i => (D.cut (x.1.2 i) j.1).2) fun i => IsProj.id.snd.comp_circ (ct j.1 i)
    rw [Fintype.card_fin] at a b
    rw [l2] at a
    exact c2.comp (a.prodMk b)
  have all := HasCirc.pi_const (δ := fun _ : rc_J Λ n n' => V w) (f := R) one
  have cJ : Fintype.card (rc_J Λ n n') ≤ 2 ^ (τ + τ) := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact pbm ok.cΛ (by omega)
  have cw := ok.cw
  have b0 : 2 ^ τ ≤ 2 ^ (4 * τ + 5) := pbp (by omega)
  have b1 := pbu (7 * τ + 11) (pbm hm (show 3 * w + 3 ≤ 2 ^ (3 + τ) from pbs 3 (c := 8) (by omega)))
  have b2 := pbu (7 * τ + 11) (pbm hm (show 2 ^ (4 * τ + 5) + (0 + 2 ^ τ) + 2 ^ (4 * τ + 5) + 2 * (2 * u) ≤ 2 ^ (3 + (4 * τ + 5)) from pbs 3 (c := 8) (by omega)))
  have b3 := pbu (7 * τ + 11) (pbm hm (le_refl (2 ^ τ)))
  refine ⟨m, pbu _ hm, R, all.mono (pbu _ (pbm cJ (show _ ≤ 2 ^ (2 + (7 * τ + 11)) from pbs 2 (c := 4) (by omega)))), fun k => ?_⟩
  have bk := bad k
  refine le_trans ?_ (Law.pr_mono (unif (Fin m → X)) (E := fun xs => ¬∃ r : Λ × E2 u,
    (∃ x, (D.a k r.1 (D.cut (D.txt k x) r.1).1, D.a' k r.1 (D.cut (D.txt k x) r.1).1) = r.2) ∧
    ∀ i, ¬(D.a k r.1 (D.cut (D.txt k (xs i)) r.1).1, D.a' k r.1 (D.cut (D.txt k (xs i)) r.1).1) = r.2) fun xs g p j => ?_)
  · rw [Law.pr_not]
    have : (1 : ℝ) / 2 ^ 5 = 1 / 32 := by norm_num
    linarith
  have ex : ∃ x, (D.cut (D.txt k x) j.1).1 = p := by
    by_contra no
    have e := pr_eq_of_unif (ok.uni k j.1) p
    have z := Law.pr_mono (unif X) (E := fun x => (D.cut (D.txt k x) j.1).1 = p) (E' := fun x => ¬True) fun x h => absurd ⟨x, h⟩ no
    rw [e, Law.pr_not] at z
    have o : (unif X).pr (fun _ => True) = 1 := by simp [Law.pr_eq]
    have q : (0 : ℝ) < 1 / (Fintype.card (I2 n n' → V u) : ℝ) := one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    linarith
  obtain ⟨i, hi⟩ : ∃ i, (D.a k j.1 (D.cut (D.txt k (xs i)) j.1).1, D.a' k j.1 (D.cut (D.txt k (xs i)) j.1).1) = (D.a k j.1 p, D.a' k j.1 p) := by
    by_contra no
    obtain ⟨x, hx⟩ := ex
    exact g ⟨(j.1, D.a k j.1 p, D.a' k j.1 p), ⟨x, by rw [← hx]⟩, fun i h => no ⟨i, h⟩⟩
  obtain ⟨i', a, b⟩ := h2 (fun i => if N j.1 (D.fam.c k, (D.cut (D.txt k (xs i)) j.1).1) = N j.1 (D.fam.c k, p) then 1 else 0)
    (fun i => (D.cut (D.txt k (xs i)) j.1).2) ⟨i, ite_eq_left ((nm k j.1 _ _).1 hi)⟩
  refine b.trans ((ok.val k j.1 (xs i')).trans ((nm k j.1 _ _).2 ?_))
  by_contra no
  rw [ite_eq_right no] at a
  exact absurd a (by decide)⟩

end BlockCiphers.SecretSBoxes
