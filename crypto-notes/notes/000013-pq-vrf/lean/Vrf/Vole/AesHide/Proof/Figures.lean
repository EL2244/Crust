import Vrf.Vole.AesHide.Proof.Games
import Vrf.Vole.AesHide.Proof.Fill
import Vrf.Core.Main
/-! # The wrapper and the page's figure -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype
open scoped ENNReal
attribute [local irreducible] List.finRange

section Side
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (E : Env Q R)
/-- The other oracles as draws of the program. -/
def inside (p : Prog (Q ⊕ Q') (Two R R') α) : Prog Q' R' α := sample E.start >>= fun e => Prod.fst <$> p.serve (side E) e
theorem law_inside (I : Env Q' R') (p : Prog (Q ⊕ Q') (Two R R') α) : (Core.beside E I).law p = I.law (inside E p) := ext_mean fun φ => by
  rw [inside, Env.law_sample_seq, mean_bind, Env.mean_law]
  refine (mean_bind E.start (fun s => I.start.map (s, ·)) _).trans (mean_congr _ fun e _ => ?_)
  refine (mean_map I.start (e, ·) _).trans ?_
  rw [Env.mean_law]
  refine mean_congr _ fun i _ => ?_
  rw [mean_lawWith_map, mean_lawWith_serve]
  refine mean_rel (σ := E.σ × I.σ) Eq ?_ p rfl (by rintro a _ u rfl; rfl)
  rintro (x | z) s _ rfl ψ ψ' h
  · simp only [Core.beside, Common.under, side, mean_map, mean_lawWith_sample]; exact mean_congr _ fun r _ => h _ _ _ rfl
  · simp only [Core.beside, Common.under, side, mean_map, mean_lawWith_map, lawWith_call]; exact mean_congr _ fun r _ => h _ _ _ rfl
theorem fixed_inside (g : (z : Q') → R' z) (p : Prog (Q ⊕ Q') (Two R R') α) (φ : α → ℝ≥0∞) :
    mean (fixed g (inside E p)) φ = mean E.start fun e => mean (lawWith (outer E g) p e) fun r => φ r.1 := by
  refine (mean_bind E.start (fun e => fixed g (Prod.fst <$> p.serve (side E) e)) _).trans (mean_congr _ fun e _ => ?_)
  rw [mean_fixed _ _ [], mean_lawWith_map, mean_lawWith_serve]
  refine mean_rel (fun s u => s.1 = u) ?_ p rfl (fun _ _ _ _ => rfl)
  rintro (x | z) s _ rfl ψ ψ' h
  · simp only [outer, Common.under, side, mean_map, mean_lawWith_sample]; exact mean_congr _ fun r _ => h _ _ _ rfl
  · simp only [outer, Common.under, side, mean_map, mean_lawWith_map, lawWith_call, reads, mean_pure]; exact h _ _ _ rfl
/-- A bound between two chances that holds on all tables holds beside a whole environment. -/
theorem beside_le {I : Env Q' R'} (w : Core.Whole I) {p p' : Prog (Q ⊕ Q') (Two R R') Prop}
    (h : ∀ g e, mean (lawWith (outer E g) p e) (fun r => ind r.1) ≤ mean (lawWith (outer E g) p' e) fun r => ind r.1) :
    (Core.beside E I).Pr p ≤ (Core.beside E I).Pr p' := by
  have := (Core.means Q' R').1 Bool Finset.univ (fun b => if b then 1 else -1) (fun b => inside E (if b then p else p')) 0 I
    (((Core.tables.1 Q' R').2.2.2.1 I w) _) fun g => by
      have : (Env.fixed g).Pr (inside E p) ≤ (Env.fixed g).Pr (inside E p') := by
        simp only [Env.Pr, Env.law_fixed]
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
        rw [← mean_ind_true, ← mean_ind_true, fixed_inside, fixed_inside]
        exact mean_mono _ fun e _ => h g e
      simpa using this
  simp only [Env.Pr, law_inside]
  simpa [Env.Pr] using this
end Side

variable {P : Params} {G : Type} {RG : G → Type}
theorem whole_ideal : Core.Whole (ideal P) :=
  (((Core.tables.1 _ _).2.2.2.2 _ _ _ ((Core.tables.1 _ _).1 _)).1 _
    (((Core.tables.1 _ _).2.2.2.2 _ _ _ (Core.tables.2 Blk Blk).2).1 _ (Core.tables.2 Dg Blk).2))
theorem real_plain (E : Env G RG) (t) (g : (z : Z P) → V P z) (B : Adv P RG Prop) (e : E.σ) :
    mean (lawWith (outer E g) ((system P t).real B) e) (fun r => ind r.1) =
      mean (lawWith (realStep E t g) B (start e).b) fun r => ind r.1 := by
  change mean (lawWith (outer E g) ((sys P t).real B) e) _ = _
  rw [System.real, mean_lawWith_map, mean_lawWith_serve]
  refine mean_rel (fun s b => s = (b.L, b.e)) ?_ B rfl (by rintro a _ u rfl; rfl)
  rintro (x | z | ⟨s, w⟩) _ b rfl ψ ψ' h
  · simp only [Common.under, System.realHost, realStep, mean_map, mean_lawWith_map, lawWith_call, outer]
    exact mean_congr _ fun r _ => h _ _ _ rfl
  · simp only [Common.under, System.realHost, realStep, mean_map, mean_lawWith_map, lawWith_call, outer, mean_pure]
    exact h _ _ _ rfl
  · have : fixed g ((sys P t).prove s w) = .pure (val g ((ops P).prove (say s) w)) :=
      (PMF.pure_bind _ _).trans (fixed_eq_val g (noDraw_prove (say s) w))
    simp only [Common.under, System.realHost, realStep, mean_pure, mean_map]
    by_cases ad : (sys P t).Admits b.L s w
    · rw [if_pos ad, if_pos (show (system P t).Admits b.L s w from ad)]
      simp only [lawWith_map, outer_own, this, PMF.pure_map, mean_pure]
      refine h _ _ _ ?_
      unfold Both.served; split <;> rfl
    · rw [if_neg ad, if_neg (show ¬ (system P t).Admits b.L s w from ad)]
      exact (mean_pure _ _).trans (h _ _ _ rfl)
theorem calls_wary (o : Call P G → Bool) (a b : ℕ) (h₁ : ∀ g, o (.other g) = false) (h₂ : ∀ z, (o (.hash z)).toNat ≤ a)
    (h₃ : ∀ s w, (o (.prove s w)).toNat ≤ b) (B : Adv P RG Prop) (q n u) (f : B.Fits q n) :
    Law.Calls o (B.serve waryHost u) (a * q + (b + a * nvHide P) * n) := by
  induction B generalizing q n u with
  | ret x => trivial
  | draw l k ih => exact fun x hx => ih x q n u ⟨f.1 x hx, f.2 x hx⟩
  | ask c k ih =>
    obtain ⟨⟨f₁, f₂⟩, f₃, f₄⟩ := f
    have go (m) (hm : (waryHost (RG := RG) c u).Calls o m) := lawCalls_bind hm.law fun r => ih r.1 _ _ r.2 ⟨f₂ r.1, f₄ r.1⟩
    rcases c with x | z | ⟨s, w⟩
    · exact lawCalls_mono (go 0 (Prog.Calls.call_zero (h₁ x) 0).map) (by simp)
    · refine lawCalls_mono (go a ((Prog.Calls.call _).mono (h₂ z)).map) ?_
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have : 1 ≤ q := f₁; omega⟩
      simp [mul_add]; omega
    · refine lawCalls_mono (go (b + a * nvHide P) (((Prog.Calls.call _).mono (h₃ s w)).bind fun π => ?_)) ?_
      · cases π with
        | none => trivial
        | some π =>
          refine Prog.Calls.bind_le (b := 0) (Prog.Calls.via (o := fun _ => true) (k := a)
            (fun z => (Prog.Calls.call _).mono (by simpa using h₂ z)) (cost_verify_any s π).2) (fun _ => ?_) le_rfl
          trivial
      · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := f₃; omega⟩
        simp [mul_add]; omega
theorem waryFits : WaryFits := fun P t G RG B => by
  refine ⟨fun q n f => ⟨lawCalls_map _ (lawCalls_mono (calls_wary _ 1 0 (fun _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) B q n _ f) ?_),
    lawCalls_map _ (lawCalls_mono (calls_wary _ 0 1 (fun _ => rfl) (fun _ => le_rfl) (fun _ _ => le_rfl) B q n _ f) ?_)⟩,
    fun E => beside_le E whole_ideal fun g e => ?_⟩
  · simp [mul_comm]
  · simp
  · rw [real_plain, real_eq]; exact mean_mono _ fun _ _ => ind_mono .inl

theorem crowdFigure : CrowdFigure := fun P h => by
  have a : ((2 ^ 64).choose 3 : ℝ) ≤ (2 ^ 64) ^ 3 / 6 := by
    have := Nat.choose_le_pow_div (α := ℝ) 3 (2 ^ 64)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] using this
  have b : (keys P : ℝ) ≤ 2 ^ 10 := by exact_mod_cast h
  rw [crowd, show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  generalize (((2 ^ 64).choose (2 + 1) : ℕ) : ℝ) = c at a ⊢
  calc _ ≤ (2 ^ 64) ^ 3 / 6 * (2 ^ 10) ^ (2 + 1) / (2 ^ 128 : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by norm_num
end Vrf.Vole.Cipher
