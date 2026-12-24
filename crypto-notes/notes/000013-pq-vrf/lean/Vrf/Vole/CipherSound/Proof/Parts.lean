import Vrf.Vole.CipherSound.Proof.Hit
import Vrf.Vole.CipherSound.Proof.Sizes
import Vrf.Math.SteadyLaws
import Vrf.Math.Tables
/-! # Bad salts and lucky calls, each by one use of Vrf.Select.chains -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Select Gadget Fintype Equiv Function
open Quantum (Tabled)
open scoped ENNReal
variable {Z' G X α σ : Type} {V' : Z' → Type} {RG : G → Type} {RX : X → Type}

theorem drawn_then {β : Type} (H : (x : G) → σ → PMF (RG x × σ)) (p : Prog (Z' ⊕ G) (Two V' RG) α) (f : α → Prog Z' V' β) (s) :
    drawn H (p >>= fun x => Core.left (f x)) s = drawn H p s >>= f := by
  induction p generalizing s with
  | ret a =>
    change drawn H (Core.left (f a)) s = f a
    induction f a with
    | ret => rfl
    | draw p k ih => exact congrArg _ (funext ih)
    | ask z k ih => exact congrArg _ (funext ih)
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => cases x <;> exact congrArg _ (funext fun b => ih _ _)
theorem split_le [∀ z, Fintype (V' z)] (ν : (z : Z') → PMF (V' z)) (E : Env G RG) (p : Prog (Z' ⊕ G) (Two V' RG) α)
    {f f₁ f₂ : α → Prog Z' V' Prop} (n : ∀ x, NoDraw (f x)) (n₁ : ∀ x, NoDraw (f₁ x)) (n₂ : ∀ x, NoDraw (f₂ x))
    (h : ∀ g x, val g (f x) → val g (f₁ x) ∨ val g (f₂ x)) : let B := Core.beside (.random ν) E
    mean (B.law (p >>= fun x => Core.left (f x))) ind ≤
      mean (B.law (p >>= fun x => Core.left (f₁ x))) ind + mean (B.law (p >>= fun x => Core.left (f₂ x))) ind := by
  intro B
  simp only [B, law_drawn, mean_ind_true, funext (drawn_then E.answer p _)]
  have := (Math.steady_random ν).pr_le_add (p := .draw E.start (drawn E.answer p) >>= f)
    (q := .draw E.start (drawn E.answer p) >>= f₁) (r := .draw E.start (drawn E.answer p) >>= f₂) le_rfl fun g => by
      simp only [← mean_ind_true, Vole.fixed_bind, Common.mean_bind, fixed_eq_val g (n _), fixed_eq_val g (n₁ _), fixed_eq_val g (n₂ _),
        mean_pure, ENNReal.ofReal_zero, add_zero, ← mean_add]
      exact mean_mono _ fun x _ => (ind_mono (h g x)).trans (ind_or_le _ _)
  rw [add_zero, Env.Pr, Env.Pr, Env.Pr, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at this
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)).1 this
/-- All points of the second family. -/
def rights (Z' U : Type) [Fintype U] : Finset (Z' ⊕ U) := Finset.univ.map Embedding.inr
theorem mem_rights {U : Type} [Fintype U] (u : U) : .inr u ∈ rights Z' U := Finset.mem_map_of_mem _ (Finset.mem_univ u)
theorem tables_right {U S : Type} [Fintype U] [Fintype S] [Nonempty S] [∀ z, Fintype (Two V' (fun _ : U => S) z)]
    (ν : (z : Z' ⊕ U) → PMF (Two V' (fun _ : U => S) z)) (h : ∀ u, ν (.inr u) = unif S) (Φ : (U → S) → ℝ≥0∞) :
    mean (tables fun z : rights Z' U => ν z)
      (fun w => Φ fun u => w ⟨.inr u, mem_rights u⟩) = mean (unif (U → S)) Φ := by
  let i (u : U) : rights Z' U := ⟨.inr u, mem_rights u⟩
  have bij : Bijective i := ⟨fun _ _ e => Sum.inr_injective (congrArg Subtype.val e), fun ⟨_, z⟩ => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 z; exact ⟨u, rfl⟩⟩
  let E := (Equiv.piCongrLeft (fun z : rights Z' U => Two V' (fun _ : U => S) z)
    (.ofBijective i bij)).symm
  refine Eq.trans (tsum_congr fun w => ?_) (E.tsum_eq fun F : U → S => unif (U → S) F * Φ F)
  refine congrArg₂ _ ?_ rfl
  refine (bij.prod_comp fun z => ν z (w z)).symm.trans ?_
  refine (Finset.prod_congr rfl fun u _ => congrArg (fun μ : PMF S => μ (w (i u))) (h u)).trans ?_
  simp [ENNReal.inv_pow]

theorem inst_le' {A : Type} {i j : Fintype A} [Nonempty A] (φ) : mean (@unif A i _) φ ≤ mean (@unif A j _) φ :=
  Subsingleton.elim i j ▸ le_rfl
theorem card_dgB : (card Dg : ℝ) = 2 ^ 256 := by rw [card_fun, ZMod.card, card_fin, Nat.cast_pow, Nat.cast_ofNat]

variable {P : Params} {b : Bool} (A : Split P RX) [∀ x, Fintype (RX x)] (ρ : (x : X) → PMF (RX x)) (E : Env G RG) (n : ℝ)
  {who : {Z G α : Type} → {V : Z → Type} → {RG : G → Type} → (G → Bool) → (Z → Bool) → Prog (Z ⊕ G) (Two V RG) α → Prop}
  {bound : (ε M : ℝ) → ℕ → ℝ} (H : OnChains False who bound) {s : G → Bool} (tab : Tabled E s)
  (p : Prog ((Z P ⊕ X) ⊕ G) (Two (V₀ RX P) RG) (P.St × Proof (A.opsB b)))
instance (z : Pt P ⊕ X) : Fintype (V₁ RX P z) := by rcases z with z | z <;> infer_instance
variable (P) in
def BadSalt (ω : Ciphers) (σ : Dg) : Prop := ∃ h F, n < (Count.pointSet (ops P) (Aes.tables P h ω) σ F).ncard
def saltCall (y : P.St × Proof (A.opsB b)) : Prog (Z P ⊕ X) (V₀ RX P) (P.St × Dg) :=
  (A.salt y.1, ·) <$> call (R := V₀ RX P) (.inl (.inl (.salt (A.salt y.1))))
include H tab
attribute [local irreducible] rights
theorem salt_le (ω : Ciphers) (w : who s Sum.isLeft ((p >>= fun y => Core.left (saltCall A y)).via (lift (fix ω)))) :
    passes (law₁ P ρ) E ((p >>= fun y => Core.left (saltCall A y)).via (lift (fix ω))) (fun y => BadSalt P n ω y.2) ≤
      .ofReal (bound (mean (unif Dg) fun σ => ind (BadSalt P n ω σ)).toReal 1 0 + 0) := by
  let C : Select.Chain (V₁ RX P) (Pt P ⊕ X) fun _ : Fin 0 => Dg := ⟨id, nofun, nofun, nofun, nofun,
    fun g _ k => ∃ s, k = .inl (.salt s) ∧ BadSalt P n ω (g (.inl (.salt s)))⟩
  let : ∀ k, Fintype (C.Cell k) := fun k => Fintype.subtypeEq k
  refine H _ _ _ _ _ _ 0 _ C _ E s Sum.isLeft _ _ (fun y => (Fin.elim0, .inl (.salt y.1))) ∅ (fun _ => False) _ 1 0
    ENNReal.toReal_nonneg one_pos le_rfl (by simp [ind_neg]) nofun ⟨fun _ => nofun, nofun, fun _ _ _ _ _ l => l,
      fun _ _ _ ⟨_, e, _⟩ => ⟨e ▸ rfl, nofun⟩, fun g m k => ?_⟩ False.elim tab w fun g _ y hy t => .inr ⟨nofun, _, rfl, ?_⟩
  · by_cases c : ∃ s, k = .inl (.salt s)
    · obtain ⟨s, rfl⟩ := c
      rw [ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
      refine le_trans (mean_mono _ fun w _ => ind_mono (p' := BadSalt P n ω (w ⟨_, rfl⟩)) fun ⟨s', e, b⟩ => ?_) (le_of_eq
        ((Common.mean_map _ _ fun σ : Dg => ind (BadSalt P n ω σ)).symm.trans (congrArg (mean · fun σ : Dg => ind (BadSalt P n ω σ))
          (tables_eval (fun z : C.Cell (.inl (.salt s)) => law₁ P ρ z.1) ⟨_, rfl⟩))))
      cases e
      rwa [show C.put g _ w (.inl (.salt s)) = w ⟨_, rfl⟩ from dif_pos rfl] at b
    · exact (mean_le _ fun _ _ => (ind_neg fun ⟨s, e, _⟩ => c ⟨s, e⟩).le).trans zero_le
  · rw [then_lift, law_then E g _ (f := fun y => (saltCall A y).via (fix ω)) fun _ _ => trivial] at hy
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact t
theorem chain_le (pair : PairShare) (ok : P.Sound) (fl : Flat P b) (okA : A.Ok) {ε : ℝ} (D : P.R.Doom ε) {e : Blk ≃ Ctr × RestB}
    (he : ∀ i : Ctr, e (num i) = (i, 0)) (a π) (hπ : ¬ Dense (passing P e) ((1 + 1 / 2 ^ 20) * (P.thr / 2 ^ 64)) π)
    (w : who s (counted ∘ cellB) ((p >>= fun y => Core.left (traceB A a n D y)).via (lift (rt e a π)))) :
    passes (lawF (law₁ P ρ)) E ((p >>= fun y => Core.left (traceB A a n D y)).via (lift (rt e a π))) (·.isSome) ≤
      .ofReal (bound (err P n) (2 ^ 256) 12 + (mean (unif (Dg × Ctr → RestB)) fun F => ind (¬ GoodB P a n (cph e π F))).toReal) := by
  refine H _ _ _ _ _ _ 12 _ (links b A e a π n) _ E s counted _ _ (fun y => y.getD (fun _ => .inr (0, 0), .inr (0, 0)))
    (rights _ _) (fun w => ¬ GoodB P a n (cph e π fun u => w ⟨.inr u, mem_rights u⟩))
    _ _ _ (le_trans (by positivity) err_ge) (by positivity) ENNReal.toReal_nonneg ?_ (fun _ => card_dgB.ge)
    (links_ok ok.lane ρ (luck_rare ρ pair okA he hπ)) False.elim tab w fun g _ y hy t => ?_
  · rw [ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    exact (tables_right (U := Dg × Ctr) (S := RestB) (lawF (law₁ P ρ)) (fun _ => rfl) fun F => ind (¬ GoodB P a n (cph e π F))).trans_le
      (inst_le' _)
  · rw [then_lift, law_then E g _ (f := fun y => (traceB A a n D y).via (rt e a π)) fun y =>
      noDraw_via (fun c => by rcases c with (z | z | ⟨k, _ | _, x⟩) | z <;> first | trivial | exact fun _ => trivial)
        (trace_reads A a n D okA y).noDraw] at hy
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    rw [val_via] at t ⊢
    obtain ⟨⟨m, k⟩, v⟩ := Option.isSome_iff_exists.1 t
    refine or_iff_not_imp_left.2 fun good => ?_
    rw [v]
    exact trace_hit ok fl okA g v (not_not.1 good)
end Vrf.Vole.Cipher
