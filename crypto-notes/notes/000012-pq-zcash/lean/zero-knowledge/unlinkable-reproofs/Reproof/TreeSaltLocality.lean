import Reproof.TreeSaltTools
/-! tree_replace_bound: the first step and locality. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law
namespace Forest
variable {Nd : ℕ → Type} {B L V Z : Type} [AddCommGroup L] (G : Forest Nd B L V Z)

def dig : ∀ i, Seed Nd B L i → Nd i → L → Z
  | 0, _, n, s => G.leaf n (G.cut s)
  | i + 1, σ, n, s => G.node i n fun b =>
      dig i σ.2 (G.kid i (n, b)) (split σ.1.1 σ.1.2.1 s b + σ.1.2.2 (G.kid i (n, b)))

theorem dg_expand : ∀ i, i ≤ G.i₀ → ∀ σ lab n,
    G.dg (fun l => G.cut (G.expand i σ lab l)) i n = G.dig i σ n (lab n)
  | 0, _, _, _, _ => rfl
  | i + 1, h, σ, lab, n => by
    simp only [dg, dig, expand, dg_expand i (by omega), G.par_kid i h]

theorem path_par (J) {i} (h : i < G.i₀) {n} (p : G.Path J i n) : G.Path J (i + 1) (G.par i n).1 :=
  ⟨(G.par i n).2, by rwa [G.kid_par i h]⟩
theorem side_par (J) {i} (h : i < G.i₀) {n} (p : G.Side J i n) : G.Path J (i + 1) (G.par i n).1 :=
  (p.2.resolve_left h.ne).2

def mask (J : Finset (Nd 0)) (i : ℕ) (n : Nd i) (z : Z) : Option Z := if G.Side J i n then some z else none
def sh (J : Finset (Nd 0)) (s : Nd 0 → V) : ℕ → (Nd 0 → Option V) × ∀ i, Nd i → Option Z
  | 0 => (fun n => if n ∈ J then some (s n) else none, fun _ _ => none)
  | h + 1 => ((sh J s h).1, Function.update (sh J s h).2 h fun n => G.mask J h n (G.dg s h n))

theorem sh_eq (J s h) : G.sh J s h = (fun n => if n ∈ J then some (s n) else none,
    fun i n => if i < h then G.mask J i n (G.dg s i n) else none) := by
  induction h with
  | zero => simp [sh]
  | succ h ih =>
    simp only [sh, ih, Prod.mk.injEq, true_and]
    funext i n
    by_cases e : i = h
    · subst e; simp
    · rw [Function.update_of_ne e]
      have : i < h + 1 ↔ i < h := by omega
      simp only [this]
theorem sh_top (J s) : G.sh J s (G.i₀ + 1) = G.shown J s := by
  simp only [sh_eq, shown, Prod.mk.injEq, true_and]
  funext i n
  by_cases e : i < G.i₀ + 1
  · simp only [e, ite_true, mask]
  · have : ¬ G.Side J i n := fun p => by have := p.2; omega
    simp only [e, this, ite_false]

theorem sh_real (J) : ∀ h, h ≤ G.i₀ → ∀ σ lab lab', (∀ n, G.Path J h n → lab n = lab' n) →
    G.sh J (fun l => G.cut (G.expand h σ lab l)) h = G.sh J (fun l => G.cut (G.expand h σ lab' l)) h
  | 0, _, _, lab, lab', e => by
    simp only [sh, expand, Prod.mk.injEq, and_true]
    funext n; split_ifs with c
    · rw [e n c]
    · rfl
  | h + 1, hh, σ, lab, lab', e => by
    simp only [sh, expand, G.dg_expand h (by omega)]
    rw [sh_real J h (by omega) σ.2 _ (fun n =>
      split σ.1.1 σ.1.2.1 (lab' (G.par h n).1) (G.par h n).2 + σ.1.2.2 n)
      fun n p => by rw [e _ (G.path_par J hh p)]]
    congr 2
    funext n
    simp only [mask]; split_ifs with c
    · rw [e _ (G.side_par J hh c)]
    · rfl

def anc : ∀ h, Nd 0 → Nd h
  | 0, l => l
  | h + 1, l => (G.par h (anc h l)).1

theorem dg_loc {s s' : Nd 0 → V} : ∀ h, h ≤ G.i₀ → ∀ n, (∀ l, G.anc h l = n → s l = s' l) →
    G.dg s h n = G.dg s' h n
  | 0, _, n, e => by simp only [dg, e n rfl]
  | h + 1, hh, n, e => by
    simp only [dg]; congr 1; funext b
    exact dg_loc h (by omega) _ fun l hl => e l (by simp only [anc, hl, G.par_kid h hh])

theorem sh_loc (J) {s s' : Nd 0 → V} : ∀ h, h ≤ G.i₀ → (∀ l, G.Path J h (G.anc h l) → s l = s' l) →
    G.sh J s h = G.sh J s' h
  | 0, _, e => by
    simp only [sh, Prod.mk.injEq, and_true]
    funext n; split_ifs with c
    · rw [e n c]
    · rfl
  | h + 1, hh, e => by
    simp only [sh]
    rw [sh_loc J h (by omega) fun l p => e l (G.path_par J hh p)]
    congr 2
    funext n
    simp only [mask]; split_ifs with c
    · rw [G.dg_loc h (by omega) n fun l hl => e l (G.side_par J hh (hl ▸ c))]
    · rfl

theorem shown_root (J) {s s' : Nd 0 → V} (e : G.shown J s = G.shown J s') :
    G.dg s G.i₀ = G.dg s' G.i₀ := by
  have sd : ∀ i n, G.Side J i n → G.dg s i n = G.dg s' i n := fun i n c => by
    simpa [shown, c] using congrFun (congrFun (congrArg Prod.snd e) i) n
  have p : ∀ i, i ≤ G.i₀ → ∀ n, G.Path J i n → G.dg s i n = G.dg s' i n := by
    intro i
    induction i with
    | zero =>
      intro _ n (c : n ∈ J)
      have : s n = s' n := by simpa [shown, c] using congrFun (congrArg Prod.fst e) n
      simp only [dg, this]
    | succ i ih =>
      intro hi n c
      simp only [dg]; congr 1; funext b
      by_cases q : G.Path J i (G.kid i (n, b))
      · exact ih (by omega) _ q
      · exact sd _ _ ⟨q, Or.inr ⟨hi, by rwa [G.par_kid i hi]⟩⟩
  funext n
  by_cases q : G.Path J G.i₀ n
  · exact p _ le_rfl n q
  · exact sd _ _ ⟨q, Or.inl rfl⟩

def kidE {i} (h : i < G.i₀) : Nd (i + 1) × Option B ≃ Nd i :=
  ⟨G.kid i, G.par i, G.par_kid i h, G.kid_par i h⟩

variable [Fintype B] [Finite V] [Nonempty V]
def Pstar : ∀ i, Nd i → Law Z
  | 0, n => (unif V).map (G.leaf n)
  | i + 1, n => (pi fun b => Pstar i (G.kid i (n, b))).map (G.node i n)

theorem dg_law [∀ i, Fintype (Nd i)] : ∀ h, h ≤ G.i₀ →
    (unif (Nd 0 → V)).map (fun s => G.dg s h) = pi (G.Pstar h)
  | 0, _ => by
    rw [← pi_unif (A := fun _ => V)]; exact (pi_map (fun _ => unif V) G.leaf).symm
  | h + 1, hh => by
    have := pi_map (fun n => pi fun b => G.Pstar h (G.kidE hh (n, b))) (G.node h)
    rw [← pi_curry, ← dg_law h (by omega), map_map, map_map] at this
    exact this.symm

variable [Finite L] [Finite Z]
def Pn (i) (σ : Seed Nd B L i) (n : Nd i) : Law Z := (unif L).map (G.dig i σ n)

omit [Finite V] [Nonempty V] [Finite Z] in
theorem E_seed (i) (f : Seed Nd B L (i + 1) → ℝ) : (G.seed (i + 1)).E f = (G.key i).E fun T =>
    (unif (B → L)).E fun k => (G.pool i).E fun pl => (G.seed i).E fun σ => f ((T, k, pl), σ) := by
  simp only [seed, E_bind]
  exact E_congr _ fun T => E_congr _ fun k => E_congr _ fun pl => E_map _ _ _

theorem step1 [Nonempty B] (hcut : (unif L).map G.cut = unif V)
    (hkey : ∀ i < G.i₀, Universal (G.key i)) : ∀ i, i ≤ G.i₀ → ∀ n,
    (∀ σ, DV (G.Pn i σ n) (G.Pstar i n) (KLv (G.Pn i σ n) (G.Pstar i n))) ∧
    ((G.seed i).E fun σ => KLv (G.Pn i σ n) (G.Pstar i n))
      ≤ ((Fintype.card B + 1) ^ i - 1) * (Nat.card Z * (Nat.card L : ℝ)⁻¹)
  | 0, _, n => by
    have e : ∀ σ, G.Pn 0 σ n = G.Pstar 0 n := fun σ => by
      simp only [Pn, Pstar, ← hcut, map_map]; rfl
    simp only [e, E_const]
    exact ⟨fun _ => (DV.refl _).klv, (DV.refl (G.Pstar 0 n)).kl.2.trans (by simp)⟩
  | i + 1, hi, n => by
    have ih := step1 hcut hkey i (by omega)
    let hh : (Nd i → L) → Seed Nd B L i → (B → L) × L → Z := fun pl σ p => G.node i n fun b =>
      G.dig i σ (G.kid i (n, b)) (b.elim p.2 p.1 + pl (G.kid i (n, b)))
    have mean : ∀ pl σ, meanLaw (unif L) (hh pl σ)
        = (pi fun b => G.Pn i σ (G.kid i (n, b))).map (G.node i n) := fun pl σ => by
      refine ext_E fun f => ?_
      simp only [Pn, pi_map, pi_unif, meanLaw, E_bind, E_map]
      rw [← E_unif_add' (fun b => pl (G.kid i (n, b))),
        ← E_unif_equiv (Equiv.piOptionEquivProd (β := fun _ => L)).symm, E_unif_prod, E_comm]
      refine E_congr _ fun s => E_congr _ fun a => congrArg f (congrArg _ (funext fun b => ?_))
      cases b <;> rfl
    have d2 : ∀ pl σ, DV (meanLaw (unif L) (hh pl σ)) (G.Pstar (i + 1) n)
        (∑ b, KLv (G.Pn i σ (G.kid i (n, b))) (G.Pstar i (G.kid i (n, b)))) := fun pl σ => by
      rw [mean]; exact (DV.pi fun b => (ih _).1 σ).map _
    have d1 := fun pl σ T k => DV.of_chi2 (leaf_ac (unif L) (hh pl σ) T k)
    refine ⟨fun σ => (d1 σ.1.2.2 σ.2 σ.1.1 σ.1.2.1).ac_trans (d2 _ _), ?_⟩
    have c : ∀ pl σ, ((G.key i).E fun T => (unif (B → L)).E fun k =>
        KLv (leafLaw (unif L) (hh pl σ) T k) (G.Pstar (i + 1) n)) ≤ Nat.card Z * (Nat.card L : ℝ)⁻¹
          + ∑ b, KLv (G.Pn i σ (G.kid i (n, b))) (G.Pstar i (G.kid i (n, b))) := fun pl σ => by
      refine le_trans (E_mono _ fun T => compensate (unif (B → L)) _
        (by rw [leaf_mean]; exact d1 pl σ T) (by rw [leaf_mean]; exact d2 pl σ)) ?_
      rw [E_add, E_const]
      exact add_le_add (leaf_hiding_chi2 (hkey i hi) _ _ fun s => by simp) le_rfl
    rw [E_seed]
    simp only [E_comm (unif (B → L)) (G.pool i), E_comm (G.key i) (G.pool i),
      E_comm (unif (B → L)) (G.seed i), E_comm (G.key i) (G.seed i)]
    refine E_le _ fun pl => le_trans (E_mono _ fun σ => c pl σ) ?_
    rw [E_add, E_const, E_sum]
    refine le_trans (add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun b _ => (ih _).2)) ?_
    have b1 : (1 : ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
    have d0 : (0 : ℝ) ≤ Nat.card Z * (Nat.card L : ℝ)⁻¹ := by positivity
    simp only [card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith
end Forest
end Reproofs
