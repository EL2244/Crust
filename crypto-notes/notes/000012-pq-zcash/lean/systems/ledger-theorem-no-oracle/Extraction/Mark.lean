import Extraction.Basic
/-! The marking game. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

theorem Law.pi_indep {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (μ : ι → Law α) (e : ι) (f : (ι → α) → ℝ)
    (hf : ∀ x b, f (Function.update x e b) = f x) (g : α → ℝ) :
    (Law.pi μ).E (fun x => f x * g (x e)) = (Law.pi μ).E f * (μ e).E g := by
  have inv : Function.Involutive fun x : (ι → α) × α => (Function.update x.1 e x.2, x.1 e) := fun x => by simp
  have w : ∀ x b, (Law.pi μ).w (Function.update x e b) * (μ e).w (x e) = (Law.pi μ).w x * (μ e).w b := by
    intro x b
    simp only [Law.pi, ← mul_prod_erase univ _ (mem_univ e), Function.update_self]
    rw [prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]]; ring
  simp only [Law.E]
  rw [sum_mul_sum, ← Fintype.sum_prod_type', ← inv.bijective.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← one_mul (_ * _), ← (μ e).total, sum_mul]
  exact sum_congr rfl fun b _ => by simp only [hf]; linear_combination (-(f x * g (x e))) * w x b

namespace MarkingGame
variable {Edge : Type} [Fintype Edge]
/-- A history lists the complete runs, newest first, each with the edge it showed. -/
abbrev Hist (Edge : Type) := List (List Edge × Option Edge)
variable (σ : Hist Edge → List Edge) (up : Edge → List Edge)
/-- The strategy σ picks the next path from the history; the run shows its first marked edge. -/
def hist (mk : Edge → Bool) : ℕ → Hist Edge
  | 0 => []
  | k+1 => (σ (hist mk k), (σ (hist mk k)).find? mk) :: hist mk k
def Used (h : Hist Edge) (e : Edge) : Prop := ∃ x ∈ h, e ∈ x.1
def Shown (h : Hist Edge) (e : Edge) : Prop := ∃ x ∈ h, x.2 = some e
/-- Two edges of one site are shown. The site of e is the list up e of edges above it. -/
def Two (h : Hist Edge) : Prop := ∃ e e', e ≠ e' ∧ up e = up e' ∧ Shown h e ∧ Shown h e'
def Cand (h : Hist Edge) (e : Edge) : Prop := e ∈ σ h ∧ ¬ Used h e ∧ ∃ e', Shown h e' ∧ up e' = up e

theorem find_congr {p q : Edge → Bool} (l : List Edge) (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.find?_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem hist_update (mk : Edge → Bool) (e : Edge) (b : Bool) (k : ℕ) (h : ¬ Used (hist σ mk k) e) :
    hist σ (Function.update mk e b) k = hist σ mk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := ih fun ⟨x, hx, he⟩ => h ⟨x, List.mem_cons_of_mem _ hx, he⟩
    simp only [hist, this]
    rw [find_congr _ fun a ha => Function.update_of_ne (fun e' : a = e => h ⟨_, List.mem_cons_self, e' ▸ ha⟩) _ _]
theorem mem_hist (mk : Edge → Bool) (k : ℕ) : ∀ x ∈ hist σ mk k, (∃ h, x.1 = σ h) ∧ x.2 = x.1.find? mk := by
  induction k with
  | zero => simp [hist]
  | succ k ih => exact List.forall_mem_cons.mpr ⟨⟨⟨_, rfl⟩, rfl⟩, ih⟩

variable (valid : ∀ h l e l', σ h = l ++ e :: l' → l = up e)
include valid
theorem cand_unique (mk : Edge → Bool) (k : ℕ) {e e' : Edge} (h : Cand σ up (hist σ mk k) e)
    (h' : Cand σ up (hist σ mk k) e') : e = e' := by
  have key : ∀ {e e' l l'}, Cand σ up (hist σ mk k) e → Cand σ up (hist σ mk k) e' →
      σ (hist σ mk k) = l ++ e' :: l' → e ∉ l := by
    rintro e e' l l' c ⟨-, -, e2, ⟨x, hx, sh⟩, eu⟩ s he
    obtain ⟨⟨g, hg⟩, hf⟩ := mem_hist σ mk k x hx
    obtain ⟨-, a, b, d, -⟩ := List.find?_eq_some_iff_append.mp (hf.symm.trans sh)
    refine c.2.1 ⟨x, hx, ?_⟩
    rw [d, valid g _ _ _ (hg.symm.trans d), eu, ← valid _ _ _ _ s]; exact List.mem_append_left _ he
  obtain ⟨l, l', s⟩ := List.append_of_mem h'.1
  have m := h.1
  rw [s] at m
  rcases List.mem_append.mp m with m | m
  · exact absurd m (key h h' s)
  · rcases List.mem_cons.mp m with m | m
    · exact m
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem m
      exact absurd (by simp) (key (l := l ++ e' :: a) (l' := b) h' h (by simp [s]))
theorem two_step (mk : Edge → Bool) (n : ℕ) (h : Two up (hist σ mk n)) :
    ∃ k ∈ range n, ∃ e ∈ univ, Cand σ up (hist σ mk k) e ∧ mk e = true := by
  induction n with
  | zero => obtain ⟨_, _, _, _, ⟨_, h, _⟩, _⟩ := h; cases h
  | succ n ih =>
    by_cases old : Two up (hist σ mk n)
    · obtain ⟨k, hk, r⟩ := ih old; exact ⟨k, mem_range.mpr (by have := mem_range.mp hk; omega), r⟩
    have key : ∀ e e', e ≠ e' → up e = up e' → (σ (hist σ mk n)).find? mk = some e → Shown (hist σ mk n) e' →
        Cand σ up (hist σ mk n) e ∧ mk e = true := by
      intro e e' ne eu f sh
      obtain ⟨me, a, b, d, un⟩ := List.find?_eq_some_iff_append.mp f
      refine ⟨⟨by simp [d], fun ⟨x, hx, he⟩ => old ⟨e, e', ne, eu, ⟨x, hx, ?_⟩, sh⟩, e', sh, eu.symm⟩, me⟩
      obtain ⟨⟨g, hg⟩, hf⟩ := mem_hist σ mk n x hx
      obtain ⟨a', b', d'⟩ := List.append_of_mem he
      rw [hf]
      exact List.find?_eq_some_iff_append.mpr ⟨me, a', b', d', by
        rwa [valid g _ _ _ (hg.symm.trans d'), ← valid _ _ _ _ d]⟩
    obtain ⟨e, e', ne, eu, ⟨x, hx, sx⟩, ⟨y, hy, sy⟩⟩ := h
    refine ⟨n, self_mem_range_succ n, ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
    · exact absurd (Option.some.inj (sx.symm.trans sy)) ne
    · exact ⟨e, mem_univ _, key e e' ne eu sx ⟨y, hy, sy⟩⟩
    · exact ⟨e', mem_univ _, key e' e ne.symm eu.symm sy ⟨x, hx, sx⟩⟩
    · exact absurd ⟨e, e', ne, eu, ⟨x, hx, sx⟩, y, hy, sy⟩ old

/-- Edges are marked independently, each with probability at most m. If at most R of the n runs use a new
edge, two edges of one site are shown with probability at most R m. -/
theorem mark (μ : Edge → Law Bool) (m : ℝ) (m0 : 0 ≤ m) (hm : ∀ e, (μ e).P (· = true) ≤ m) (n R : ℕ)
    (hR : ∀ mk, ∑ k ∈ range n, ind (∃ e ∈ σ (hist σ mk k), ¬ Used (hist σ mk k) e) ≤ R) :
    (Law.pi μ).P (fun mk => Two up (hist σ mk n)) ≤ R * m := by
  refine (Law.P_mono _ fun mk => two_step σ up valid mk n).trans ((Law.P_exists _ _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right ((Law.pi μ).E_le hR) m0)))
  rw [Law.E_sum, sum_mul]
  refine sum_le_sum fun k _ => (Law.P_exists _ _ _).trans ((sum_le_sum
    (g := fun e => (Law.pi μ).E (fun mk => ind (Cand σ up (hist σ mk k) e)) * m) fun e _ => ?_).trans ?_)
  · simp only [Law.P, ind_and]
    rw [Law.pi_indep μ e _ ?_ fun b => ind (b = true)]
    · exact mul_le_mul_of_nonneg_left (hm e) (Law.E_nonneg _ fun _ => ind_nonneg _)
    · intro mk b
      refine congrArg _ (propext ⟨fun c => ?_, fun c => by rwa [hist_update σ mk e b k c.2.1]⟩)
      have := hist_update σ _ e (mk e) k c.2.1
      rw [Function.update_idem, Function.update_eq_self] at this
      rwa [this]
  · rw [← sum_mul, ← Law.E_sum]
    refine mul_le_mul_of_nonneg_right (Law.E_mono _ fun mk => ?_) m0
    by_cases ex : ∃ e, Cand σ up (hist σ mk k) e
    · obtain ⟨e, c⟩ := ex
      rw [ind_pos ⟨e, c.1, c.2.1⟩, sum_ind]
      exact Nat.cast_le_one.mpr (card_le_one.mpr fun a ha b hb =>
        cand_unique σ up valid mk k (mem_filter.mp ha).2 (mem_filter.mp hb).2)
    · rw [sum_eq_zero fun e _ => ind_neg fun c => ex ⟨e, c⟩]; exact ind_nonneg _
end MarkingGame
end TapeTheorems
