import BlockCiphers.LargeSBoxes.Notions
import BlockCiphers.SumsOfProducts.NormalForm.SplitAndExchange
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Probability.UniformPairsAndRestrictions
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys
import ThreeXors.ThreeObjects.InvertingToDistinguishing.ReadingKeysAndSamples

/-! If the S-box is hard to find, then some bit of the rest of the equation is somewhat hard to predict. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.LargeSBoxes
open Pke KeySearch Classical
open SampleTests (so_pair so_restrict)

theorem cu_law {A I : Type} [Finite A] [Nonempty A] [Finite I] {M : ℕ} (j : Fin M → I) (r : I) (hj : Function.Injective j) (hr : ∀ i, j i ≠ r) :
    (law fun w : I → A => ((fun i => w (j i), w r) : (Fin M → A) × A)) = unif _ := by
  have inj : Function.Injective fun o : Option (Fin M) => o.elim r j := fun a b e => by
    cases a <;> cases b
    · rfl
    · exact absurd e.symm (hr _)
    · exact absurd e (hr _)
    · exact congrArg some (hj e)
  let E : (Option (Fin M) → A) ≃ (Fin M → A) × A :=
    ⟨fun z => (fun i => z (some i), z none), fun p o => o.elim p.2 p.1, fun z => funext fun o => by cases o <;> rfl, fun _ => rfl⟩
  exact (law_comp (so_restrict (Ω := A) inj) E).trans (law_bijective E.bijective)

theorem cu_x (a b : F2) : a + b + a = b := by decide +revert
theorem cu_y (a b : F2) : a + b + b = a := by decide +revert

theorem unpredictableBitStep : UnpredictableBitStep := ⟨5, fun u Ω A _ _ _ _ _ κ Q G M l s τ u0 hu hM hG hl H => by
  by_contra no
  have ex (b : Fin u) : ∃ P : ((Fin M → A) × V M) × A → F2, HasCirc P s ∧
      ((unif (Ω × (Fin M → A) × A)).pr fun ω => P ((ω.2.1, fun i => Q (κ ω.1, ω.2.1 i) b), ω.2.2) ≠ Q (κ ω.1, ω.2.2) b) < 1 / (l : ℝ) := by
    by_contra n
    exact no ⟨b, fun P hP => not_lt.1 fun lt => n ⟨P, hP, lt⟩⟩
  choose P hP er using ex
  let j : Fin M → V u × Fin G := fun i => (0, ⟨i.1, by have := i.2; omega⟩)
  let r : V u → V u × Fin G := fun e => (e, ⟨M, by omega⟩)
  have hj : Function.Injective j := fun a b e => Fin.ext (congrArg (fun z : V u × Fin G => z.2.1) e)
  have hr (e : V u) (i : Fin M) : j i ≠ r e := fun x => by
    have y : i.1 = M := congrArg (fun z : V u × Fin G => z.2.1) x
    have := i.2
    omega
  let C : (V u × Fin G → A) × (V u × Fin G → V u) → V u → V u → Fin u → F2 := fun x g e b =>
    x.2 (r e) b + P b ((fun i => x.1 (j i), fun i => x.2 (j i) b + g b), x.1 (r e))
  have one (g e : V u) (b : Fin u) : HasCirc (fun x => C x g e b) (s + M + 1) := by
    have y := HasCirc.pi_const (δ := fun _ : Fin M => F2) (f := fun (x : (V u × Fin G → A) × (V u × Fin G → V u)) i => x.2 (j i) b + g b) fun i =>
      IsProj.op (· + ·) (f := fun x : (V u × Fin G → A) × (V u × Fin G → V u) => x.2 (j i) b) (by fun_prop) (IsProj.const (g b))
    rw [Fintype.card_fin] at y
    have p1 : IsProj fun (x : (V u × Fin G → A) × (V u × Fin G → V u)) (i : Fin M) => x.1 (j i) := by fun_prop
    have p2 : IsProj fun x : (V u × Fin G → A) × (V u × Fin G → V u) => x.1 (r e) := by fun_prop
    have p3 : IsProj fun x : (V u × Fin G → A) × (V u × Fin G → V u) => x.2 (r e) b := by fun_prop
    exact ((p3.hasCirc (s := 0)).op (· + ·) ((hP b).comp (((p1.hasCirc (s := 0)).prodMk y).prodMk (p2.hasCirc (s := 0))))).mono (by omega)
  have cd : Fintype.card (V u) = 2 ^ u := by simp
  have all := HasCirc.pi_const (δ := fun _ : V u => SBox u) (f := C) fun g =>
    HasCirc.pi_const (δ := fun _ : V u => V u) (f := fun x => C x g) fun e => HasCirc.pi_const (δ := fun _ : Fin u => F2) (f := fun x => C x g e) (one g e)
  rw [cd, Fintype.card_fin] at all
  have p0 := Nat.two_pow_pos τ
  have m1 : M + 1 ≤ 2 ^ (1 + τ) := pbs 1 (c := 2) (by omega)
  have m2 := pbu (5 * τ + 5) (pbm (pbp hu) (pbm (pbp hu) (pbm (pbl hu) m1)))
  have m3 : s + M + 1 ≤ (s + 1) * (M + 1) := by
    have : (s + 1) * (M + 1) = s * M + (s + M + 1) := by ring
    omega
  have sz : 2 ^ u * (2 ^ u * (u * (s + M + 1))) ≤ (s + 1) * 2 ^ (5 * τ + 5) :=
    calc _ ≤ 2 ^ u * (2 ^ u * (u * ((s + 1) * (M + 1)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ m3))
      _ = (s + 1) * (2 ^ u * (2 ^ u * (u * (M + 1)))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m2
  have w := H (V u) C cd.le (all.mono sz)
  have un := Law.pr_exists_le_card_mul_const (unif (Ω × (V u × Fin G → A))) (p := 1 / (l : ℝ))
    (E := fun (q : V u × Fin u) ω => P q.2 ((fun i => ω.2 (j i), fun i => Q (κ ω.1, ω.2 (j i)) q.2), ω.2 (r q.1)) ≠ Q (κ ω.1, ω.2 (r q.1)) q.2) fun q => by
    have e := (er q.2).le
    rw [← so_pair (law_id (Ω := Ω)) (cu_law (A := A) j (r q.1) hj (hr q.1)), pr_law] at e
    exact e
  rw [Fintype.card_prod, cd, Fintype.card_fin] at un
  have l0 : 0 < l := by have := Nat.mul_pos (Nat.two_pow_pos u) u0; omega
  have sm : ((2 ^ u * u : ℕ) : ℝ) * (1 / (l : ℝ)) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_div_iff₀ (by exact_mod_cast l0) (by norm_num)]
    exact_mod_cast (show 2 ^ u * u * 8 ≤ 1 * l by omega)
  have lo := le_trans (Law.pr_mono (unif (Ω × (V u × Fin G → A))) (E := fun ω => ¬∃ q : V u × Fin u,
      P q.2 ((fun i => ω.2 (j i), fun i => Q (κ ω.1, ω.2 (j i)) q.2), ω.2 (r q.1)) ≠ Q (κ ω.1, ω.2 (r q.1)) q.2) fun ω g => ⟨κ ω.1 0, by
    funext e b
    have ok : P b ((fun i => ω.2 (j i), fun i => Q (κ ω.1, ω.2 (j i)) b), ω.2 (r e)) = Q (κ ω.1, ω.2 (r e)) b := by
      by_contra n
      exact g ⟨(e, b), n⟩
    show κ ω.1 e b + Q (κ ω.1, ω.2 (r e)) b + P b ((fun i => ω.2 (j i), fun i => κ ω.1 0 b + Q (κ ω.1, ω.2 (j i)) b + κ ω.1 0 b), ω.2 (r e)) = κ ω.1 e b
    simp only [cu_x]
    rw [ok, cu_y]⟩) w
  rw [Law.pr_not] at lo
  linarith⟩

end BlockCiphers.LargeSBoxes
