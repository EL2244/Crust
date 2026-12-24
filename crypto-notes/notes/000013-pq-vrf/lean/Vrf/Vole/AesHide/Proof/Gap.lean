import Vrf.Vole.AesHide.Proof.Real
import Vrf.Vole.AesHide.Proof.Defer
import Vrf.Vole.AesHide.Proof.Pin
/-! # The slack is at most the mean loss of the simulated run -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} [Fintype (Pt P)] {G : Type} {RG : G → Type} {E : Env G RG} {t : ℕ} {two : Bool}

theorem planted {σ : Type} (u : State P σ) (D : Log (V P)) (c : ℝ≥0∞) :
    upon (μB P two) tab D (fun _ => ind (¬ u.Stuck) * mean (hiddenAll u.ms) (fun l => ind (Apart D l)) * c) ≤
      upon (μB P two) tab D fun ω => u.W ω * c := by
  simp only [State.W, ← weight_hiddenAll, mul_right_comm _ _ c, upon_mul]
  refine mul_le_mul_right ?_ _
  rw [upon_mean _ D fun l _ => ind (Apart D l), upon_mean _ D fun l ω => weight l ω]
  refine mean_mono _ fun l hl => ?_
  by_cases h : Apart D l
  · rw [ind_pos h]; exact plantB hl h
  · rw [ind_neg h]; simp [upon]
/-- On tables drawn from m, the real chance exceeds the simulated one by ε at most. -/
def Within {S W Pf K : Type} {rel : S → W → Prop} (E : Env G RG) (m : PMF (Ω P)) (Γ : System rel (V P) Pf K)
    (B : Asker RG (V P) S W Pf Prop) (ε : ℝ) : Prop :=
  (mean m fun ω => mean E.start fun e => mean (lawWith (outer E (tab ω)) (Γ.real B) e) fun r => ind r.1) ≤
    (mean m fun ω => mean E.start fun e => mean (lawWith (outer E (tab ω)) (Prod.fst <$> Γ.ideal true (Γ.orGuessed B)) e)
      fun r => ind r.1) + .ofReal ε
theorem Within.slack {S W Pf K : Type} {rel : S → W → Prop} {Γ : System rel (V P) Pf K} {B ε} (h0 : 0 ≤ ε) (h : Within E (μ P) Γ B ε) :
    Γ.slack (Core.beside E (ideal P)) B ≤ ε := by
  unfold System.slack
  rw [sub_le_iff_le_add']
  refine (Env.pr_le_of_law _ _ zero_le_one h0 ?_).trans_eq (by rw [one_mul])
  rwa [ENNReal.ofReal_one, one_mul, ← mean_ind_true, ← mean_ind_true, bridge, bridge]
variable (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (B : Adv P RG Prop)
include St ok ex gr
/-- For any score acc of the simulated run and any loss that make up for the cells that do not fit. -/
theorem gap_at (e : E.σ) (acc : Prop × State P E.σ → ℝ≥0∞) (ℓ : State P E.σ → Log (V P) → ℝ≥0∞)
    (cover : ∀ a u D, 1 ≤ acc (a, u) + ℓ u D + ind (¬ u.Stuck) * mean (hiddenAll u.ms) (fun l => ind (Apart D l)) * ind (¬ (a ∨ u.b.stale))) :
    (mean (μB P two) fun ω => mean (lawWith (realStep E t (tab ω)) B (start e).b) fun r => ind (r.1 ∨ r.2.stale)) ≤
    (mean (μB P two) fun ω => mean (run (tab ω) (B.serve (step E t) (start e)) []) fun r => acc r.1) +
    mean (μB P two) fun ω => mean (run (tab ω) (B.serve (step E t) (start e)) []) fun r => ℓ r.1.2 r.2 := by
  let rej := mean (μB P two) fun ω => mean (lawWith (realStep E t (tab ω)) B (start e).b) fun r => ind (¬ (r.1 ∨ r.2.stale))
  have fin : rej ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one _ _
  have a : (mean (μB P two) fun ω => mean (run (tab ω) (B.serve (step E t) (start e)) []) fun r => ind (¬ r.1.2.Stuck) *
      mean (hiddenAll r.1.2.ms) (fun l => ind (Apart r.2 l)) * ind (¬ (r.1.1 ∨ r.1.2.b.stale))) ≤ rej := by
    rw [← upon_nil (g := tab)]
    refine (upon_run _ [] (F' := fun r ω => r.1.2.W ω * ind (¬ (r.1.1 ∨ r.1.2.b.stale))) fun r _ _ _ => planted ..).trans ?_
    rw [upon_nil]
    refine mean_mono _ fun ω _ => ?_
    have := run_le (t := t) (ω := ω) St ok ex gr B (u := start e) (fun _ _ h => nomatch h) fun r => ind (¬ (r.1 ∨ r.2.stale))
    rw [mean_fixed _ _ []] at this
    refine this.trans (mul_le_of_le_one_left' ?_)
    simpa [State.W, State.ms, start] using ind_le_one _
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  rw [← mean_add]
  simp only [mean_ind_add_not, mean_const]
  refine le_trans ?_ (add_le_add_right a _)
  simp only [← mean_add]
  exact le_mean _ fun ω _ => le_mean _ fun r _ => cover ..
theorem gap {ε : ℝ} (h : ∀ e, (mean (μB P two) fun ω => mean (run (tab ω) (B.serve (step E t) (start e)) [])
    fun r => loss t r.1.2 r.2) ≤ .ofReal ε) : Within E (μB P two) (system P t) (wary B) ε := by
  unfold Within
  simp only [ideal_eq _ _ _ (St.parts P)]
  rw [mean_comm, mean_comm (μB P two), ← mean_add_const]
  refine mean_mono _ fun e _ => (mean_congr _ fun ω _ => real_eq E t (tab ω) B e).trans_le
    ((gap_at St ok ex gr B e (fun r => ind (r.1 ∨ r.2.b.stale ∨ r.2.Guessed t)) _ fun a u D => ?_).trans (add_le_add_right (h e) _))
  by_cases h : a ∨ u.b.stale ∨ u.Guessed t
  · rw [ind_pos h, add_assoc]; exact le_self_add
  rw [ind_neg h, zero_add, loss, if_neg fun x => h (.inr x), ind_pos (p := ¬ (a ∨ u.b.stale)) fun x => h (x.imp_right .inl), mul_one]
  split
  · exact le_self_add
  · rw [ind_pos ‹_›, one_mul, add_comm, mean_ind_add_not]
theorem gap₂ {ε : ℝ} (h : ∀ e, (mean (μB P two) fun ω => mean (run (tab ω) (B.serve (step E t) (start e)) [])
    fun r => loss₂ t r.1.2 r.2) ≤ .ofReal ε) : Within E (μB P two) (system₂ P t) (wary B) ε := by
  unfold Within
  simp only [ideal_eq₂ _ _ _ (St.parts P)]
  rw [mean_comm, mean_comm (μB P two), ← mean_add_const]
  refine mean_mono _ fun e _ => (mean_congr _ fun ω _ => real_eq E t (tab ω) B e).trans_le
    ((gap_at St ok ex gr B e (fun r => mean (padLaw P r.2.made.length) fun ps => ind (r.1 ∨ r.2.b.stale ∨ r.2.Guessed₂ t ps)) _
      fun a u D => ?_).trans (add_le_add_right (h e) _))
  by_cases h : a ∨ u.b.stale
  · exact le_add_right (le_add_right (le_mean _ fun ps _ => (ind_pos (h.imp_right .inl)).ge))
  rw [ind_pos h, mul_one, loss₂, if_neg fun x => h (.inr x)]
  refine le_trans ?_ (add_le_add_left ((le_add_tsub (b := mean (padLaw P u.made.length) fun ps => ind (u.Guessed₂ t ps))).trans
    (add_le_add_left (mean_ind_mono _ fun _ _ x => .inr (.inr x)) _)) _)
  split
  · exact le_self_add
  · rw [ind_pos ‹_›, one_mul, add_comm, mean_ind_add_not]
end Vrf.Vole.Cipher
