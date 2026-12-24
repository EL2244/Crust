import BlockCiphers.SecretSBoxes.KeyFromCodebook.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! A circuit finds a vector in the kernel of a linear map that passes a test of low degree. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open LargeSBoxes (IsSumOfProducts HardToPredict UnpredictableSumAt KeyedGenerator SBox)
open KeySearch (pbm pbu pbl pbp pbs)

theorem un_ex {X : Type} (μ : Law X) {E : X → Prop} (h : 0 < μ.pr E) : ∃ x, E x := by
  by_contra no
  have z := Law.pr_mono μ (E := E) (E' := fun _ => False) fun x hx => no ⟨x, hx⟩
  have o : μ.pr (fun _ => False) = 0 := by simp [Law.pr_eq]
  linarith
theorem un_ker {D R : Type} (L : (D → F2) → R → F2) (hL : ∀ w w', L (w + w') = L w + L w') (σ : (R → F2) → D → F2) (hσ : ∀ r, L (σ (L r)) = L r) (r : D → F2) :
    L (r + σ (L r)) = 0 := by
  rw [hL, hσ]
  exact funext fun t => (show ∀ a : F2, a + a = 0 by decide) _
theorem un_share (de : LowDegreeStep) {D R : Type} [Finite D] (L : (D → F2) → R → F2) (hL : ∀ w w', L (w + w') = L w + L w') (σ : (R → F2) → D → F2) (hσ : ∀ r, L (σ (L r)) = L r)
    {f : (D → F2) → F2} {k : ℕ} (hf : Deg k f) (ex : ∃ w, L w = 0 ∧ f w = 1) :
    1 / ((2 ^ k : ℕ) : ℝ) ≤ (unif (D → F2)).pr fun r => f (r + σ (L r)) = 1 := by
  let K : AddSubgroup (D → F2) := (AddMonoidHom.mk' L hL).ker
  let π : (D → F2) → K := fun r => ⟨r + σ (L r), un_ker L hL σ hσ r⟩
  have sh (r : D → F2) (ξ : K) : π (r + ξ.1) = π r + ξ := by
    have z : L ξ.1 = 0 := ξ.2
    refine Subtype.ext ?_
    show r + ξ.1 + σ (L (r + ξ.1)) = r + σ (L r) + ξ.1
    rw [hL, z, add_zero, add_right_comm]
  have a : (law fun p : K × (D → F2) => π (p.2 + p.1.1)) = law π := law_prod_const fun ξ => law_comp (law_add_right ξ.1) π
  have b : (law fun p : (D → F2) × K => π (p.1 + p.2.1)) = unif K := law_prod_const fun r => (law_congr fun ξ => sh r ξ).trans (law_add_left (π r))
  have c : law π = unif K := a.symm.trans ((law_equiv (Equiv.prodComm K (D → F2)) fun p : (D → F2) × K => π (p.1 + p.2.1)).trans b)
  obtain ⟨w, w0, w1⟩ := ex
  have s := de.share K k (fun ξ => f ξ.1) (de.comp (D → F2) K k f (fun ξ => ξ.1) (fun _ _ => rfl) hf) ⟨⟨w, w0⟩, w1⟩
  rw [← c, pr_law] at s
  exact s

theorem kernelVectorStep (hi : HittingStep) (pk : SelectionStep) (so : LinearSystemStep) (de : LowDegreeStep) : KernelVectorStep := by
  obtain ⟨c, so⟩ := so
  refine ⟨c + 10, fun α D R Ky _ _ _ _ Λ f κ k τ hD hR hK hk ad cΛ cf hf ex => ?_⟩
  have p0 := Nat.two_pow_pos τ
  obtain ⟨S, cS, hS⟩ := so (α × (R → F2)) D R (fun x => Λ (x.1.1, x.2)) (fun a => a.2) (2 ^ τ) τ hD hR (fun a => ad a.1)
    (cΛ.comp_proj (by fun_prop)) (IsProj.hasCirc IsProj.id.snd)
  have eg : (c + 10) * τ + (c + 10) = c * τ + c + (10 * τ + 10) := by ring
  rw [eg]
  generalize c * τ + c = g at cS
  have hσ (a : α) (r : D → F2) : Λ (a, S (a, Λ (a, r))) = Λ (a, r) := hS (a, Λ (a, r)) r rfl
  have sh (y : Ky) := un_share de (fun w => Λ (κ y, w)) (ad (κ y)) (fun v => S (κ y, v)) (hσ (κ y)) hf (ex y)
  have bad := hi Ky (D → F2) (Fin (2 ^ k * (2 ^ τ + 1))) (fun y r => f (r + S (κ y, Λ (κ y, r))) = 1) (2 ^ k) (2 ^ τ) 1 (Nat.two_pow_pos _) hK
    (by rw [Fintype.card_fin]) fun y _ => sh y
  have hm : 2 ^ k * (2 ^ τ + 1) ≤ 2 ^ (τ + (1 + τ)) := pbm (pbp hk) (pbs 1 (c := 2) (by omega))
  generalize 2 ^ k * (2 ^ τ + 1) = m at bad hm
  obtain ⟨xs, hx⟩ := un_ex (unif (Fin m → D → F2)) (E := fun xs => ¬∃ y, (∃ r, f (r + S (κ y, Λ (κ y, r))) = 1) ∧ ∀ i, ¬f (xs i + S (κ y, Λ (κ y, xs i))) = 1) (by
    rw [Law.pr_not]
    have : (1 : ℝ) / 2 ^ 1 = 1 / 2 := by norm_num
    linarith)
  obtain ⟨p, cp, hp⟩ := pk (Fin m) (D → F2)
  have lD : len (D → F2) = Fintype.card D := by simp
  have g1 : (2 ^ τ + 1) * 2 ^ g ≤ 2 ^ (1 + τ + g) := pbm (pbs 1 (c := 2) (by omega)) le_rfl
  have g2 : 2 ^ τ ≤ 2 ^ (1 + τ + g) := pbp (by omega)
  have cπ (i : Fin m) : HasCirc (fun a => xs i + S (a, Λ (a, xs i))) (3 * 2 ^ (1 + τ + g)) := by
    have t := ((IsProj.const (xs i)).hasCirc (s := 0)).add
      (HasCirc.share (cΛ.comp_proj (f := fun a : α => (a, xs i)) (IsProj.prodMk IsProj.id (IsProj.const _))) cS)
    rw [lD] at t
    exact t.mono (by omega)
  have a := HasCirc.pi_const (δ := fun _ : Fin m => F2) (f := fun a i => f (xs i + S (a, Λ (a, xs i)))) fun i => cf.comp (cπ i)
  have b := HasCirc.pi_const (δ := fun _ : Fin m => D → F2) (f := fun a i => xs i + S (a, Λ (a, xs i))) cπ
  have all := cp.comp (a.prodMk b)
  rw [Fintype.card_fin, lD, ← Nat.mul_add, ← Nat.mul_add] at all
  refine ⟨_, all.mono (pbu _ (pbm hm (show _ ≤ 2 ^ (4 + (1 + τ + g)) from pbs 4 (c := 16) (by omega)))), fun y => ?_⟩
  obtain ⟨i, h1, h2⟩ := hp (fun i => f (xs i + S (κ y, Λ (κ y, xs i)))) (fun i => xs i + S (κ y, Λ (κ y, xs i))) (by
    by_contra no
    exact hx ⟨y, un_ex _ (lt_of_lt_of_le (one_div_pos.2 (Nat.cast_pos.2 (Nat.two_pow_pos k))) (sh y)), fun i h => no ⟨i, h⟩⟩)
  show Λ (κ y, p _) = 0 ∧ f (p _) = 1
  rw [h2]
  exact ⟨un_ker (fun w => Λ (κ y, w)) (ad (κ y)) (fun v => S (κ y, v)) (hσ (κ y)) (xs i), h1⟩

end BlockCiphers.SecretSBoxes
