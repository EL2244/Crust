import Reproof.UniversalKeys
import Reproof.TreeHedgeModel
/-! Tools for tree_replace_bound: compensation, resampling, reindexing, gluing by the root. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
variable {α β γ : Type}

def KLv (p q : Law α) : ℝ := p.E fun a => Real.log (p.w a / q.w a)
theorem DV.klv {p q : Law α} {δ : ℝ} (h : DV p q δ) : DV p q (KLv p q) := KLle.dv ⟨h.kl.1, le_rfl⟩
theorem DV.ac_trans {p q r : Law α} {a b : ℝ} (h : DV p q a) (h' : DV q r b) : DV p r (KLv p r) :=
  KLle.dv ⟨fun x e => h.kl.1 x (h'.kl.1 x e), le_rfl⟩

/-- compensation: the middle law is the mean -/
theorem compensate (μ : Law β) (p : β → Law α) {q : Law α} {e : β → ℝ} {a : ℝ}
    (h : ∀ k, DV (p k) (μ.bind p) (e k)) (h' : DV (μ.bind p) q a) :
    (μ.E fun k => KLv (p k) q) ≤ μ.E e + a := by
  have s : ∀ k, KLv (p k) q = KLv (p k) (μ.bind p)
      + (p k).E fun x => Real.log ((μ.bind p).w x / q.w x) := fun k => by
    rw [KLv, KLv, ← E_add]
    refine E_congr' _ fun x hx => ?_
    have m : (μ.bind p).w x ≠ 0 := fun e => hx ((h k).kl.1 x e)
    have n : q.w x ≠ 0 := fun e => m (h'.kl.1 x e)
    rw [← Real.log_mul (div_ne_zero hx m) (div_ne_zero m n)]; congr 1; field_simp
  simp only [s, E_add]
  exact add_le_add (μ.E_mono fun k => (h k).kl.2) (by rw [← E_bind]; exact h'.kl.2)

theorem w_map_equiv (μ : Law α) (e : α ≃ β) (b : β) : (μ.map e).w b = μ.w (e.symm b) := by
  rw [w_map, w_eq]; exact E_congr _ fun a => by simp [Equiv.eq_symm_apply]

theorem pi_curry {ι κ O : Type} [Fintype ι] [Fintype κ] [Fintype O] (e : κ × O ≃ ι)
    (μ : ι → Law α) :
    (pi μ).map (fun x n b => x (e (n, b))) = pi fun n => pi fun b => μ (e (n, b)) := by
  ext y
  have := w_map_equiv (pi μ) ((e.arrowCongr (Equiv.refl α)).symm.trans (Equiv.curry κ O α)) y
  refine Eq.trans this ?_
  simp only [w_pi]
  rw [← e.prod_comp, Fintype.prod_prod_type]
  simp [Equiv.arrowCongr, Equiv.curry]

theorem KLv_sum {p q : Law α} (ac : ∀ a, q.w a = 0 → p.w a = 0) :
    KLv p q = ∑ a ∈ q.w.support, (p.w a * Real.log (p.w a / q.w a) - p.w a * 1 + q.w a) := by
  rw [sum_add_distrib, sum_sub_distrib, ← p.E_sup _ (supp_sub ac), ← p.E_sup _ (supp_sub ac),
    q.sum_w, KLv]; simp

/-- the data shown depend on a value ρ that they determine -/
theorem glue {Z : Type} [Finite Z] (μ ν : Law α) (ρ : α → Z) (g : Z → α → β) {ε : ℝ}
    (hg : ∀ d s s', g d s = g d s' → ρ s = ρ s') (h : ∀ d, DV (μ.map (g d)) (ν.map (g d)) ε) :
    DV (μ.map fun s => (ρ s, g (ρ s) s)) (ν.map fun s => (ρ s, g (ρ s) s)) (Nat.card Z * ε) := by
  have := Fintype.ofFinite Z
  have e : ∀ (μ : Law α) s, (μ.map fun s => (ρ s, g (ρ s) s)).w (ρ s, g (ρ s) s)
      = (μ.map (g (ρ s))).w (g (ρ s) s) := fun μ s => by
    rw [w_map, w_map]; congr 1; funext s'
    refine propext ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨a, b⟩ := Prod.mk.inj e; rwa [a] at b
    · rw [hg _ _ _ e, e]
  have ac : ∀ y, (ν.map fun s => (ρ s, g (ρ s) s)).w y = 0 → (μ.map fun s => (ρ s, g (ρ s) s)).w y = 0 := by
    intro y hy
    by_contra c
    obtain ⟨s, -, rfl⟩ := supp_map c
    rw [e] at c hy; exact c ((h _).kl.1 _ hy)
  refine KLle.dv ⟨ac, (KLv_sum ac).le.trans ?_⟩
  rw [← sum_fiberwise (g := Prod.fst), Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun d _ => le_trans ?_ ((KLv_sum (h d).kl.1).ge.trans (h d).kl.2)
  refine sum_le_sum_of_injOn Prod.snd ?_ ?_ ?_ ?_
  · intro y hy y' hy' e
    exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hy').2.symm) e
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨h1, rfl⟩ := mem_filter.mp hy
    have h1 := Finsupp.mem_support_iff.mp h1
    obtain ⟨s, -, rfl⟩ := supp_map h1
    exact Finsupp.mem_support_iff.mpr (by rwa [e] at h1)
  · intro y hy
    obtain ⟨h1, rfl⟩ := mem_filter.mp hy
    obtain ⟨s, -, rfl⟩ := supp_map (Finsupp.mem_support_iff.mp h1)
    rw [e, e]
  · intro x _ _
    simpa using (pinsker_pt ((μ.map (g d)).nonneg x) ((ν.map (g d)).nonneg x) ((h d).kl.1 x)).2

/-- a q-wise independent pool may be replaced by a uniform one under a function of q values -/
theorem Wise.E {L : Type} [Finite L] [Nonempty L] [Finite α] {q : ℕ} {μ : Law (α → L)} (h : Wise q μ)
    (S : Finset α) (hS : S.card ≤ q) (f : (α → L) → ℝ)
    (hf : ∀ x y, (∀ a ∈ S, x a = y a) → f x = f y) : μ.E f = (unif (α → L)).E f := by
  obtain ⟨l⟩ : Nonempty L := inferInstance
  let f' : (S → L) → ℝ := fun z => f fun a => if h : a ∈ S then z ⟨a, h⟩ else l
  have e : ∀ x, f x = f' fun a => x a := fun x => hf _ _ fun a ha => by simp [ha]
  rw [μ.E_congr e, (unif _).E_congr e, ← E_map μ (fun x (a : S) => x a) f', h S hS,
    ← E_unif_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => L).symm, E_unif_prod]
  simp [Equiv.piEquivPiSubtypeProd]
end Reproofs
