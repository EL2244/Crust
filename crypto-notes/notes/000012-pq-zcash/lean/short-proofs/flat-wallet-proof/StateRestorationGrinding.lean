import PublicCoinTrees

/-! State-restoration soundness from round-by-round soundness; the density of a ground event. -/
open Finset
namespace SampledLists.Pt
open UniformProbability (Pr Pr_mono Pr_false Pr_nonneg)
variable {α : Type}

/-- all round errors are ≤ e -/
inductive Lab (e : ℚ) : Pt α → Prop
  | ret {a} : Lab e (ret a)
  | round {ε M C fin k} : ε ≤ e → (∀ m c, Lab e (k m c)) → Lab e (round ε M C fin k)

open Classical in
/-- State restoration.  L = nodes reached so far.  A move picks any reached node and a message and
gets a fresh uniform challenge (a repeated pair may even be resampled, as with salts).  v is the
probability that an adversary with at most n moves has reached a leaf outside P. -/
inductive SRVal (P : α → Prop) : List (Pt α) → ℕ → ℚ → Prop
  | stop {L n} : SRVal P L n (if ∃ a, ret a ∈ L ∧ ¬ P a then 1 else 0)
  | move {L n ε M C fin k} (m : M) (f : C → ℚ) : round ε M C fin k ∈ L →
      (∀ c, SRVal P (k m c :: L) n (f c)) → SRVal P L (n + 1) (@Ex C fin f)

lemma SRVal.le_one {P : α → Prop} {L n v} (h : SRVal P L n v) : v ≤ 1 := by
  induction h with
  | stop => split_ifs <;> norm_num
  | move m f _ _ ih => exact Ex_le zero_le_one ih

theorem sr_sound {P : α → Prop} {e : ℚ} (he : 0 ≤ e) {L n v} (h : SRVal P L n v)
    (hL : ∀ t ∈ L, Holds P t ∧ Lab e t) : v ≤ n * e := by
  classical
  induction h with
  | stop =>
    rw [if_neg]; · positivity
    rintro ⟨a, h1, h2⟩
    cases (hL _ h1).1 with | ret k => exact h2 k
  | @move L n ε M C fin k m f hm hf ih =>
    obtain ⟨a, b⟩ := hL _ hm
    cases a with | round bad h1 h2 => ?_
    cases b with | round b1 b2 => ?_
    have : Ex f = Pr (bad m) + Ex fun c => f c - if bad m c then 1 else 0 := by
      unfold Ex Pr; rw [← add_div, sum_sub_distrib, sum_boole]; simp
    rw [this, Nat.cast_succ, add_mul, one_mul, add_comm]
    have p : 0 ≤ (n : ℚ) * e := by positivity
    refine add_le_add (Ex_le p fun c => ?_) ((h1 m).trans b1)
    split_ifs with hc
    · linarith [(hf c).le_one]
    · rw [sub_zero]
      refine ih c fun t ht => ?_
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [⟨h2 m c hc, b2 m c⟩, hL t ht]

lemma Pr_grind {C : Type} [Fintype C] (p : C → Prop) (g : ℕ) :
    Pr (fun c : C × Fin (2 ^ g) => p c.1 ∧ (c.2 : ℕ) = 0) = Pr p / 2 ^ g := by
  classical
  unfold Pr
  rw [Fintype.card_prod, Fintype.card_fin, div_div]
  push_cast
  congr 2
  refine card_bij (fun c _ => c.1) (fun c h => ?_) (fun c h c' h' e => ?_) fun a h => ?_
  · simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h.1
  · simp only [mem_filter, mem_univ, true_and] at h h'
    exact Prod.ext e (Fin.ext (h.2.trans h'.2.symm))
  · simp only [mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨(a, ⟨0, by positivity⟩), ⟨h, rfl⟩, rfl⟩

end SampledLists.Pt
#print axioms SampledLists.Pt.sr_sound
