import BlockCiphers.ShortWitnesses.KeysWithoutSampler.PadsWithHeaders
import Foundations.Prob.Majority

/-! Planting uniform entries in a uniform matrix leaves it uniform. The pseudorandom pads of unplanted entries look
uniform even given all headers, each the sum of an entry's key and a sampled key (`idleH`). Hence a solver for
planted pads gives a solver for planted keys (`Finds.unpadH`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm
namespace Coord

theorem law_plantH (c : Coord) (Ω : Type) [Finite Ω] [Nonempty Ω] (x : c.X → F2) :
    (law fun p : (c.X → Ω) × (c.X → F2 → Ω) => c.plant p.1 x p.2) = unif _ := by
  classical
  refine law_fst_of_bijective (Ω' := c.X → Ω) (e := fun p : (c.X → Ω) × (c.X → F2 → Ω) =>
    (c.plant p.1 x p.2, fun a => if ¬(c.one a ∧ x a = 0) then p.2 a (x a) else p.1 a)) ?_
  refine Function.bijective_iff_has_inverse.2 ⟨fun q =>
    (fun a => if ¬(c.one a ∧ x a = 0) then q.1 a (x a) else q.2 a, c.plant q.2 x q.1), fun p => ?_, fun q => ?_⟩
  · refine Prod.ext (funext fun a => ?_) (funext fun a => funext fun b => ?_)
    · by_cases h : c.one a ∧ x a = 0 <;> simp [plant, h]
    · by_cases h : c.one a ∧ x a = 0 <;> by_cases hb : b = x a <;> simp [plant, h, hb]
  · refine Prod.ext (funext fun a => funext fun b => ?_) (funext fun a => ?_)
    · by_cases h : c.one a ∧ x a = 0 <;> by_cases hb : b = x a <;> simp [plant, h, hb]
    · by_cases h : c.one a ∧ x a = 0 <;> simp [plant, h]

/-- Every entry has its header published, and the pads of the non-planted entries are replaced. -/
theorem idleH (c : Coord) {lam s : ℕ} {ε : ℝ} {K P β Ω : Type} [Finite K] [Nonempty K] [Finite P] [Nonempty P] [Bits P] [Bits β]
    [Finite Ω] [Nonempty Ω] {dk : Ω → Key lam} {pad : Key lam → P} (h : Pseudorandom s ε fun ω => pad (dk ω))
    {key : K → Key lam} (ukey : law key = unif _) (G : c.X → K) (x : c.X → F2) :
    ∃ hd : (c.X → Ω) × c.Mat lam → c.Mat lam, ∀ {Φ : (c.X → F2 → Key lam × P) → β}, EntryShift Φ →
      (law fun p : (c.X → F2 → Ω) × (c.X → F2 → K) =>
        Φ fun a b => (key (c.plant G x p.2 a b) + dk (p.1 a b), pad (dk (p.1 a b)))) ≈[s, 2 * Fintype.card c.X * ε]
      law fun p : ((c.X → Ω) × c.Mat lam) × (c.X → F2 → P) =>
        Φ fun a b => (hd p.1 a b, c.plant (fun a => pad (key (G a) + hd p.1 a (x a))) x p.2 a b) := by
  classical
  refine ⟨fun ξ => c.plant (fun a => key (G a) + dk (ξ.1 a)) x ξ.2, fun {Φ} hΦ => ?_⟩
  have hE : Pseudorandom s ε fun p : K × Ω => (key p.1 + dk p.2, pad (dk p.2)) :=
    (headed h).comp_key (f := fun p : K × Ω => (key p.1, p.2)) (law_pair_unif ukey fun _ => law_id)
  have main := Indist.law_prod
    (X := fun q : (c.X → Ω) × (c.X → F2 → K × Ω) => Φ fun a b =>
      (fun p : K × Ω => (key p.1 + dk p.2, pad (dk p.2))) (c.plant (fun a => (G a, q.1 a)) x q.2 a b))
    (Y := fun q : (c.X → Ω) × (c.X → F2 → Key lam × P) =>
      Φ (c.plant (fun a => (key (G a) + dk (q.1 a), pad (dk (q.1 a)))) x q.2))
    fun w => c.idle hE hΦ (fun a => (G a, w a)) x
  let e₁ : ((c.X → Ω) × (c.X → F2 → Ω)) × (c.X → F2 → K) ≃ (c.X → Ω) × (c.X → F2 → K × Ω) :=
    ⟨fun p => (p.1.1, fun a b => (p.2 a b, p.1.2 a b)), fun q => ((q.1, fun a b => (q.2 a b).2), fun a b => (q.2 a b).1),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : ((c.X → Ω) × c.Mat lam) × (c.X → F2 → P) ≃ (c.X → Ω) × (c.X → F2 → Key lam × P) :=
    ⟨fun p => (p.1.1, fun a b => (p.1.2 a b, p.2 a b)), fun q => ((q.1, fun a b => (q.2 a b).1), fun a b => (q.2 a b).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv e₁, ← law_equiv e₂] at main
  rw [← law_comp (law_pair_unif (c.law_plantH Ω x) fun _ => law_id (Ω := c.X → F2 → K))]
  convert main using 2
  · refine funext fun p => congrArg Φ (funext fun a => funext fun b => ?_)
    simp only [e₁, Equiv.coe_fn_mk, plant]
    split_ifs <;> rfl
  · refine funext fun p => congrArg Φ (funext fun a => funext fun b => ?_)
    simp only [e₂, Equiv.coe_fn_mk, plant]
    split_ifs with h1 h2
    · rw [← add_assoc, LinearBits.add_self, zero_add]
    · exact absurd ⟨trivial, h1.2⟩ h2
    · rfl

variable {c : Coord} {D P O : Type} [Bits D] [Bits P] [Finite P] [Nonempty P] [Bits O] {S : ℕ} {η : ℝ}

theorem Finds.unpadH {lam : ℕ} {K Ω : Type} [Bits K] [Finite K] [Nonempty K] [Finite Ω] [Nonempty Ω] [Faithful O] {s : ℕ} {ε : ℝ}
    {dk : Ω → Key lam} {pad : Key lam → P} (hpad : Pseudorandom s ε fun ω => pad (dk ω))
    {key : K → Key lam} (hkey : IsProj key) (ukey : law key = unif _) {g : D → (c.X → F2) → c.X → K} {τ : (c.X → F2) → O}
    (h : c.Finds (fun (d : D × c.Mat lam) x a => pad (key (g d.1 x a) + d.2 a (x a))) τ S η) (hS : S + len O ≤ s) :
    c.Finds g τ (S + 2 * Fintype.card c.X * lam) (η + 2 * Fintype.card c.X * ε) := by
  obtain ⟨Ω', _, _, A, hA, e⟩ := h
  classical
  refine ⟨Ω' × (c.X → F2 → Ω), inferInstance, inferInstance,
    fun ω p => A ω.1 ((p.1, fun a b => key (p.2 a b) + dk (ω.2 a b)), fun a b => pad (dk (ω.2 a b))), fun ω => ?_, fun d x => ?_⟩
  · have heads : IsShift (fun (p : D × (c.X → F2 → K)) a b => key (p.2 a b) + dk (ω.2 a b)) :=
      .pi fun a => .pi fun b => (hkey.comp (by fun_prop)).isShift.add_const _
    refine ((hA ω.1).comp (((IsProj.id.fst.hasCirc (s := 0)).prodMk heads.hasCirc).prodMk
      ((IsProj.const _).hasCirc (s := 0)))).mono (le_of_eq ?_)
    simp only [len_fun, ZMod.card, len_F2, Fintype.card_fin]
    ring
  · obtain ⟨hd, close⟩ := c.idleH (β := c.Mat lam × (c.X → F2 → P)) hpad ukey (g d x) x
    have close := close (Φ := fun T => (fun a b => (T a b).1, fun a b => (T a b).2))
      (.prodMk (.pi fun a => .pi fun b => .comp (.fst .id) (.entry a b)) (.pi fun a => .pi fun b => .comp (.snd .id) (.entry a b)))
    have test := close.prob (unif Ω') (D := fun ω T => if A ω ((d, T.1), T.2) = τ x then 1 else 0) fun ω =>
      ((hasCirc_eq_const (τ x)).comp ((hA ω).comp_proj (by fun_prop))).mono (by omega)
    have ideal : ((unif (Ω' × ((c.X → Ω) × c.Mat lam) × (c.X → F2 → P))).pr fun q =>
        A q.1 ((d, hd q.2.1), c.plant (fun a => pad (key (g d x a) + hd q.2.1 a (x a))) x q.2.2) ≠ τ x) ≤ η := by
      rw [← pr_law (fun q : Ω' × ((c.X → Ω) × c.Mat lam) × (c.X → F2 → P) =>
        A q.1 ((d, hd q.2.1), c.plant (fun a => pad (key (g d x a) + hd q.2.1 a (x a))) x q.2.2)) (· ≠ τ x),
        law_left_comm, law_prod, Law.pr_bind, ← (unif ((c.X → Ω) × c.Mat lam)).ex_const η]
      exact Law.ex_mono _ fun ξ => e (d, hd ξ) x
    rw [← law_bijective (Equiv.prodAssoc ..).symm.bijective]
    rw [unif_prod] at ideal
    simp only [ne_eq, Law.pr_not, Law.pr_bind, Law.pr_map, pr_law, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not] at ideal test ⊢
    rw [unif_prod]
    simp only [Law.pr_bind, Law.pr_map]
    have := (abs_le.1 test).1
    dsimp only [Equiv.prodAssoc_symm_apply] at *
    linarith!

end Coord
end Pke.Kdm
