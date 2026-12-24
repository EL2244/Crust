import Vrf.Symmetric.Ideal.Proof.Ascon
import Vrf.Symmetric.Keys.Proof.Counter
/-! # Three keys rarely share an image under the stacked matrices -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Common hiding right
open Classical Vrf.Core Vrf.Ascon Matrix Qrom Function Fintype
open Keys (Key lift mass_eq)
open scoped ENNReal
set_option exponentiation.threshold 700

def Three (a b : Mat) : Prop := ∃ y₁ y₂, 2 < {k | a *ᵥ lift k = y₁ ∧ b *ᵥ lift k = y₂}.ncard
def cut : Matrix (Fin 320) (Fin 200) Math.F2 →+ Mat × Mat :=
  .mk' (fun M => (fun i => M (i.castLE (by omega)), fun i => M ⟨160 + i, by omega⟩)) fun _ _ => rfl
theorem cut_onto : Surjective cut := fun ⟨a, b⟩ =>
  ⟨fun i => if h : i.val < 160 then a ⟨i, h⟩ else b ⟨i - 160, by omega⟩, Prod.ext (funext fun i => dif_pos i.2)
    (funext fun i => (dif_neg (by simp)).trans (congrArg b (Fin.ext (by simp))))⟩
theorem three_le : mean (unif Mat) (fun a => mean (unif Mat) fun b => ind (Three a b)) ≤ .ofReal (0.7 / 2 ^ 234) := by
  rw [← mean_unif_prod fun x : Mat × Mat => ind (Three x.1 x.2), ← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ← mass_eq,
    ← Keys.mass_hom cut cut_onto]
  refine ENNReal.ofReal_le_ofReal ((Keys.mass_mono _ ?_).trans ((Keys.masked_full (m := 320) Keys.lift_inj 0 1).trans ?_))
  · rintro M ⟨y₁, y₂, h⟩
    refine ⟨fun i => if h : i.val < 160 then y₁ ⟨i, h⟩ else y₂ ⟨i - 160, by omega⟩, h.trans_le (Set.ncard_le_ncard fun k hk => ?_)⟩
    funext i
    simp only [Pi.zero_apply, zero_add, ← hk.1, ← hk.2]
    split
    · rfl
    · exact congrArg (fun j => (M *ᵥ lift k) j) (Fin.ext (by simp only; omega) : i = ⟨160 + (i.val - 160), by omega⟩)
  · rw [Keys.card_selfKey]; norm_num [Nat.factorial]
theorem law_seq {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (E : Env Q R) (E' : Env Q' R') (p : Prog Q R α)
    (f : α → Prog Q' R' β) (φ : β → ℝ≥0∞) : mean ((beside E E').law (left p >>= fun a => right (f a))) φ =
      mean (E.law p) fun a => mean (E'.law (f a)) φ := by
  rw [Proof.mean_beside]
  simp only [mean_lawWith_seq, Proof.lawWith_left, Proof.lawWith_right, mean_map, Env.mean_law]
  exact congrArg _ (funext fun s => mean_comm _ _ _)
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z))
theorem fat_eq (E : Env Z V) : fat X In e E = (mean (unif X.D₁) fun d₁ => mean (unif X.D₂) fun d₂ =>
    mean (E.law (do pure (← (X.x₁ d₁).via e, ← (X.x₂ d₂).via e))) fun r => ind (Three r.1 r.2)).toReal := by
  rw [fat, Env.Pr, LawfulMonad.bind_assoc, Ideal.law_sample_true, ← mean_const (unif PK) (mean (unif X.D₁) _)]
  refine congrArg _ (congrArg _ (funext fun pk => ?_))
  have := law_seq (.random (law X In)) E (do
      let _ ← call (R := Ans X In) (.inl (.point pk.1)); let a ← call (R := Ans X In) (.inl (.first pk.1))
      pure (a, ← call (R := Ans X In) (.inl (.second pk.1 pk.2.1))))
    (fun d : X.D₁ × X.D₂ => (fun r => Three r.1 r.2) <$> do pure (← (X.x₁ d.1).via e, ← (X.x₂ d.2).via e)) ind
  rw [← mean_ind_true]
  refine .trans (congrArg (fun p => mean (Env.law _ p) ind) ?_) (this.trans ?_)
  · refine congrArg (Prog.ask _) (funext fun c => congrArg (Prog.ask _) (funext fun a => congrArg (Prog.ask _) (funext fun b => ?_)))
    show (Prog.via _ (_ >>= _)) >>= _ = right (_ <$> (_ >>= _))
    simp only [right, via_bind, via_via, via_call, via_pure, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
    rfl
  · rw [Env.law_random]
    simp only [Env.law_map, mean_map]
    simp [Common.call, Prog.bind_eq, Prog.bind, lazy, update_of_ne, law, Keys.Expand.law]
theorem thin : Thin := fun In => by
  refine ⟨fun Z V E => ?_, fun P => ?_⟩ <;> rw [fat_eq] <;> refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  · refine le_trans (le_of_eq ?_) (three_le.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
    simp only [via_pure, pure_bind, Env.law_pure, mean_pure]
  · let m (π : Equiv.Perm (Math.Bits 128)) : Mat := Keys.rows fun i => π (Keys.counter i)
    have near (φ : Mat → Prop) : mean (unif _) (fun π => ind (φ (m π))) ≤ .ofReal 1.001 * mean (unif Mat) fun a => ind (φ a) := by
      have := Keys.perm_near Keys.counter_inj (fun y => φ (Keys.rows y)) (Keys.ratio (by simp) (by simp))
      rw [show mass (unif _) {y | φ (Keys.rows y)} = _ from Keys.mass_hom Keys.rowsHom Keys.rows_onto φ, mass_eq, mass_eq] at this
      rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ← ENNReal.ofReal_toReal (mean_ind_ne_top (unif Mat) _),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by convert this)
    have one (d₁ d₂) : mean ((Vole.Cipher.ideal P).law (do pure (← (expand.x₁ d₁).via (shared P), ← (expand.x₂ d₂).via (shared P))))
        (fun r => ind (Three r.1 r.2)) = mean (unif (Math.Bits 256 → Equiv.Perm (Math.Bits 128))) fun E => ind (Three (m (E d₁)) (m (E d₂))) := by
      let q (d : Math.Bits 256) : Prog (Math.Bits 256 × Bool × Math.Bits 128) (fun _ => Math.Bits 128) Mat :=
        Keys.rows <$> each 320 fun i => call (d, true, Keys.counter i)
      have u (d) : (Keys.stream Keys.counter Keys.rows d).via (shared P) = right (right (q d)) := by
        simp only [Keys.stream, q, right, left, via_map, via_each, via_call]; rfl
      have v (E : Math.Bits 256 → Equiv.Perm (Math.Bits 128)) (d) : fixed (fun x => both (E x.1) x.2) (q d) = .pure (m (E d)) := by
        simp only [q]
        rw [Vole.fixed_eq_val _ (Vole.noDraw_map _ (Vole.noDraw_each fun i => Vole.noDraw_call (d, true, Keys.counter i))),
          Vole.val_map, Vole.val_each]; rfl
      have w : (do pure (← right (right (q d₁)), ← right (right (q d₂))) : Prog _ (Vole.Cipher.V P) _) =
          right (right (do pure (← q d₁, ← q d₂))) := by simp only [right, via_bind, via_pure]
      simp only [u]
      rw [w, Vole.Cipher.ideal, Proof.law_right, Proof.law_right, idealCipher, Proof.law_table, mean_bind]
      simp only [Vole.fixed_bind, v, PMF.pure_bind]
      exact congrArg₂ mean (congrArg (@unif _ · _) (Subsingleton.elim _ _)) (funext fun _ => mean_pure _ _)
    simp only [one]
    have two (d₁ d₂ : Math.Bits 256) (ne : d₂ ≠ d₁) : mean (unif (Math.Bits 256 → Equiv.Perm (Math.Bits 128)))
        (fun E => ind (Three (m (E d₁)) (m (E d₂)))) ≤ .ofReal 1.001 * (.ofReal 1.001 * .ofReal (0.7 / 2 ^ 234)) := by
      rw [Modes.unif_update d₂]
      simp only [update_self, update_of_ne ne.symm]
      rw [Modes.unif_update d₁]
      simp only [update_self, mean_const]
      refine (mean_mono _ fun π _ => near _).trans ?_
      rw [mean_mul, mean_comm]
      refine mul_le_mul_right ((mean_mono _ fun b _ => near (Three · b)).trans ?_) _
      rw [mean_mul, mean_comm]
      exact mul_le_mul_right three_le _
    refine mean_le _ fun d₁ _ => (mean_mono _ (g' := fun d₂ => ind (d₂ = d₁) +
      .ofReal 1.001 * (.ofReal 1.001 * .ofReal (0.7 / 2 ^ 234))) fun d₂ _ => ?_).trans ?_
    · by_cases c : d₂ = d₁
      · exact le_add_right ((mean_ind_le_one _ _).trans (ind_pos c).ge)
      · exact le_add_left (two d₁ d₂ c)
    · rw [mean_add_const, mean_ind_eq, unif_apply, show card (Math.Bits 256) = 2 ^ 256 by simp, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
end Vrf.Symmetric.AsconVrf
