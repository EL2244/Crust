import ProverVerifierJoin
/-! Lower bounds on acceptance: the honest prover wins whenever the last coin is good, a cheating prover attains the
error of the last round, grinding costs exactly its factor, and erased columns are never read. -/
open Finset Polynomial
namespace AesProofSig

section pr
variable {C : Type*} [Fintype C]
lemma pr_not [Nonempty C] (P : C → Prop) : pr (fun c => ¬ P c) = 1 - pr P := by
  classical
  have hc : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [eq_sub_iff_add_eq, pr_eq_sum, pr_eq_sum, ← add_div, ← sum_add_distrib, div_eq_one_iff_eq hc,
    sum_congr rfl fun c _ => show _ = (1 : ℚ) by by_cases h : P c <;> simp [h]]
  simp
lemma card_le_pr {P : C → Prop} (S : Finset C) (h : ∀ c ∈ S, P c) : (S.card : ℚ) / Fintype.card C ≤ pr P := by
  classical
  rw [pr_eq_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sum_boole]
  exact Nat.cast_le.2 (card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, h c hc⟩)
/-- The count of pr_tuple is exact. -/
lemma le_pr_tuple {I : Type} [Fintype I] [DecidableEq I] (l : ℕ) (A : Finset I) :
    (A.card.descFactorial l : ℚ) / (Fintype.card I : ℚ) ^ l ≤ pr fun J : Fin l → I => Function.Injective J ∧ ∀ i, J i ∈ A := by
  have := card_le_pr (P := fun J : Fin l → I => Function.Injective J ∧ ∀ i, J i ∈ A)
    (univ.image fun e : Fin l ↪ A => fun i => (e i).1) fun J hJ => by
      obtain ⟨e, -, rfl⟩ := mem_image.1 hJ
      exact ⟨Subtype.val_injective.comp e.injective, fun i => (e i).2⟩
  rw [card_image_of_injective _ fun a b h => DFunLike.ext _ _ fun i => Subtype.ext (congrFun h i)] at this
  simpa using this
end pr

/-- Some prover wins p with probability at least r. -/
def Wins (r : ℚ) (p : Proto) : Prop := ∃ s, r ≤ value p s
lemma value_nonneg : ∀ (p : Proto) (s : Strat p), 0 ≤ value p s
  | .done w, _ => by unfold value; split_ifs <;> norm_num
  | @Proto.round _ C _ next, s => by
    unfold value
    exact div_nonneg (sum_nonneg fun c _ => value_nonneg _ _) (by positivity)
lemma value_done {w : Prop} (h : w) (s : Strat (.done w)) : value _ s = 1 := by unfold value; exact if_pos h
lemma Wins.mono {r r' p} (h : Wins r p) (e : r' ≤ r) : Wins r' p := let ⟨s, hs⟩ := h; ⟨s, e.trans hs⟩
lemma Wins.avg {M C : Type} [Fintype C] {next : M → C → Proto} (m) (f : C → ℚ) (h : ∀ c, Wins (f c) (next m c)) :
    Wins ((∑ c, f c) / Fintype.card C) (.round M C next) := by
  choose s hs using h
  refine ⟨⟨m, s⟩, ?_⟩
  show _ ≤ (∑ c, value (next m c) (s c)) / Fintype.card C
  exact div_le_div_of_nonneg_right (sum_le_sum fun c _ => hs c) (by positivity)
/-- A prover that wins with more than the sum of the errors refutes Doomed. -/
theorem Wins.not_doomed {r p es} (h : Wins r p) (h0 : ∀ e ∈ es, 0 ≤ e) (lt : es.sum < r) : ¬ Doomed p es := fun d =>
  let ⟨s, hs⟩ := h; absurd (hs.trans (d.value_le p es h0 s)) (not_le.2 lt)
/-- Grinding costs a prover that does not redraw at most the factor 2^(-g) in each round. -/
theorem Wins.gr : ∀ (p : Proto) (gs : List ℕ) (s : Strat p), Wins (value p s / 2 ^ gs.sum) (p.gr gs)
  | .done w, gs, s => ⟨by cases gs <;> exact (), by
      refine (div_le_self (value_nonneg _ _) (one_le_pow₀ (by norm_num))).trans (le_of_eq ?_)
      cases gs <;> rfl⟩
  | @Proto.round _ _ _ _, [], s => ⟨s, by simp [Proto.gr]⟩
  | @Proto.round M C _ next, g :: gs, s => by
    refine (Wins.avg (next := fun m (c : Fin (2 ^ g) × C) => if c.1 = 0 then (next m c.2).gr gs else .done False) s.1
      (fun c => if c.1 = 0 then value _ (s.2 c.2) / 2 ^ gs.sum else 0) fun c => ?_).mono (le_of_eq ?_)
    · split_ifs
      · exact Wins.gr _ gs _
      · exact ⟨(), value_nonneg _ _⟩
    · rw [Fintype.sum_prod_type, sum_eq_single 0 (fun a _ h => by simp [h]) (by simp)]
      simp only [if_true, value, ← sum_div, List.sum_cons, Fintype.card_prod, Fintype.card_fin]
      push_cast; rw [div_div, div_div, pow_add]; congr 1; ring
/-- The converse of Doomed.gr: grinding divides the errors by 2^g and by no more. -/
theorem Doomed.ungr : ∀ (p : Proto) (es : List ℚ) (gs : List ℕ), es.length = gs.length → Doomed (p.gr gs) es →
    Doomed p (List.zipWith (fun e g => e * 2 ^ g) es gs)
  | .done _, _, _, _, h => by simpa [Proto.gr, Doomed] using h
  | @Proto.round _ _ _ _, [], [], _, h => h.elim
  | @Proto.round _ _ _ _, [], _ :: _, hl, _ => by simp at hl
  | @Proto.round _ _ _ _, _ :: _, [], hl, _ => by simp at hl
  | @Proto.round M C _ next, e :: es, g :: gs, hl, h => fun m => by
    have := h m
    rw [pr_prod (fun (a : Fin (2 ^ g)) c => ¬ Doomed (if a = 0 then (next m c).gr gs else .done False) es),
      sum_eq_single 0 (fun a _ ha => pr_false fun c => by simp [ha, Doomed]) (by simp), Fintype.card_fin,
      div_le_iff₀ (by positivity)] at this
    refine (pr_mono fun c hc hd => hc (Doomed.ungr _ es gs (by simpa using hl) (by simpa using hd))).trans
      (this.trans (le_of_eq (by push_cast; rfl)))
/-- An accepted transcript refutes Doomed with zero errors. -/
theorem Acc.not_doomed {p tl} (h : Acc p tl) : ∀ es : List ℚ, (∀ e ∈ es, e = 0) → ¬ Doomed p es := by
  induction h with
  | done w => exact fun _ _ d => d w
  | @round M C _ next m c tl _ ih =>
    rintro (_ | ⟨e, es⟩) h0 d
    · exact d
    have := (card_le_pr {c} fun c' hc => by
      rw [mem_singleton.1 hc]; exact ih es fun e he => h0 e (List.mem_cons_of_mem _ he)).trans (d m)
    have hc : (0 : ℚ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.2 ⟨c⟩
    rw [h0 e List.mem_cons_self, card_singleton] at this
    exact absurd this (not_le.2 (by positivity))

/-- A prover that wins p on all coins gives one that wins p' with at least r. -/
def Lift (r : ℚ) (p p' : Proto) : Prop := Complete p → Wins r p'
lemma Lift.round {M C : Type} [Fintype C] [Nonempty C] {n n' : M → C → Proto} {r} (h : ∀ m c, Lift r (n m c) (n' m c)) :
    Lift r (.round M C n) (.round M C n') := fun ⟨m, hm⟩ => by
  have hc : (Fintype.card C : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [hc] using Wins.avg m (fun _ => r) fun c => h m c (hm c)
lemma alive {M C : Type} [Fintype C] [Nonempty C] {next : M → C → Proto} {es} (m : M) (bad : C → Prop)
    (h1 : pr bad < 1 / 2) (h2 : ∀ c, ¬ bad c → ¬ Doomed (next m c) es) : ¬ Doomed (.round M C next) (1 / 2 :: es) := fun d => by
  have := (pr_mono h2).trans (d m)
  rw [pr_not] at this; linarith
lemma alive' {M C : Type} [Fintype C] [Nonempty C] {next : M → C → Proto} {es} (m : M)
    (h : ∀ c, ¬ Doomed (next m c) es) : ¬ Doomed (.round M C next) (1 / 2 :: es) :=
  alive m (fun _ => False) (by rw [pr_false fun _ => id]; norm_num) fun c _ => h c

section stages
variable {L : Type} [Field L] [Fintype L] {Φ Ψ T U W : Type} [AddCommGroup Φ] [Module L Φ] [AddCommGroup Ψ] [Module L Ψ]
  [Fintype T] [DecidableEq T] [Fintype U] [Fintype W] {r : ℚ} {es : List ℚ}
lemma zc_lift (k k' : (T → Ψ) → (T → Φ) → (T → Φ) → L → Φ → Proto) (h : ∀ A B C s pw, Lift r (k A B C s pw) (k' A B C s pw)) :
    ∀ (m : ℕ) τ A B C ζ s pw, Lift r (zc k m τ A B C ζ s pw) (zc k' m τ A B C ζ s pw)
  | 0, _, _, _, _, _, _, _ => h _ _ _ _ _
  | m + 1, _, _, _, _, _, _, _ => .round fun _ _ => zc_lift k k' h m _ _ _ _ _ _ _
lemma desc_lift (k k' : (U → ℕ → L) → L → Proto) (h : ∀ c y, Lift r (k c y) (k' c y)) :
    ∀ (n : ℕ) ψ c y, Lift r (desc k n ψ c y) (desc k' n ψ c y)
  | 0, _, _, _ => h _ _
  | n + 1, _, _, _ => .round fun _ _ => desc_lift k k' h n _ _ _
lemma cs_lift : ∀ (κ : ℕ) k k' (a : W → Cube κ → L) y, (∀ a ρ y, Lift r (k a ρ y) (k' a ρ y)) →
    Lift r (cs κ k a y) (cs κ k' a y)
  | 0, _, _, _, _, h => h _ _ _
  | κ + 1, _, _, _, _, h => .round fun _ _ => cs_lift κ _ _ _ _ fun _ _ _ => h _ _ _
lemma zc_alive (k : (T → Ψ) → (T → Φ) → (T → Φ) → L → Φ → Proto) (h : ∀ A B C s pw, ¬ Doomed (k A B C s pw) es) :
    ∀ (m : ℕ) τ A B C ζ s pw, ¬ Doomed (zc k m τ A B C ζ s pw) (List.replicate m (1 / 2) ++ es)
  | 0, _, _, _, _, _, _, _ => h _ _ _ _ _
  | m + 1, _, _, _, _, _, _, _ => alive' 0 fun _ => zc_alive k h m _ _ _ _ _ _ _
lemma desc_alive (k : (U → ℕ → L) → L → Proto) (h : ∀ c y, ¬ Doomed (k c y) es) :
    ∀ (n : ℕ) ψ c y, ¬ Doomed (desc k n ψ c y) (List.replicate n (1 / 2) ++ es)
  | 0, _, _, _ => h _ _
  | n + 1, _, _, _ => alive' 0 fun _ => desc_alive k h n _ _ _
lemma cs_alive (hL : 2 < Fintype.card L) : ∀ (κ : ℕ) k (a : W → Cube κ → L) y (t : Cube κ → L), t ≠ 0 →
    (∀ a ρ y, mle ρ t ≠ 0 → ¬ Doomed (k a ρ y) es) → ¬ Doomed (cs κ k a y) (List.replicate κ (1 / 2) ++ es)
  | 0, _, _, _, t, ht, h => h _ _ _ fun z => ht (funext fun b => by
      rw [mle, sum_cube0, eqv0, one_mul] at z; rw [Subsingleton.elim b default]; exact z)
  | κ + 1, _, _, _, t, ht, h => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ht
    refine alive 0 (fun ρ => fold ρ t = 0) (((pr_mono fun ρ z => ?_).trans (pr_lin (t (Fin.cons false (Fin.tail b)))
      (t (Fin.cons true (Fin.tail b)) - t (Fin.cons false (Fin.tail b))) ?_)).trans_lt ?_) fun ρ z =>
      cs_alive hL κ _ _ _ (fold ρ t) z fun _ ρs _ e => h _ _ _ (by rwa [mle_tail, Fin.tail_cons, Fin.cons_zero])
    · have := congrFun z (Fin.tail b)
      simp only [fold, smul_eq_mul, Pi.zero_apply] at this
      linear_combination this
    · rintro ⟨h1, h2⟩; apply hb
      rw [← Fin.cons_self_tail b]
      cases b 0
      · exact h1
      · rw [h1, sub_zero] at h2; exact h2
    · exact one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast hL)
end stages

variable {S L P ι X Y Cj : Type} [Field S] [Fintype S] [Field L] [Fintype L] [Algebra S L]
  [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Cj]
  {n κ a m q η : ℕ} (pb : Pub S L P ι X Y n κ a m q) (J : Cj → Finset P) (good : Cj → Prop)

namespace Pub
lemma fin_lift (col Ps a' ρ y) : Lift (pr good) (pb.fin J (fun _ => True) col Ps True a' ρ y) (pb.fin J good col Ps True a' ρ y) := by
  rintro ⟨V, hV⟩
  rw [pr_eq_sum]
  refine Wins.avg V _ fun c => ⟨(), ?_⟩
  split_ifs with g
  exacts [(value_done ⟨g, (hV c).2⟩ _).ge, value_nonneg _ _]
lemma back_lift (col Ps f y G ε) :
    Lift (pr good) (pb.back J (fun _ => True) col Ps True f y G ε) (pb.back J good col Ps True f y G ε) :=
  desc_lift _ _ (fun _ _ => .round fun _ _ => desc_lift _ _ (fun _ _ => cs_lift _ _ _ _ _ (pb.fin_lift J good col Ps)) _ _ _ _)
    _ _ _ _
/-- Completeness with a test on the last coin: an honest table is accepted whenever that coin is good. -/
theorem complete_good (hh : Function.Injective pb.hp) (hq : Fintype.card ι = q + 1)
    (F : Fin n → S[X]) (M : Fin η → S[X]) (hF : ∀ w, (F w).natDegree ≤ pb.d) (hM : ∀ i, (M i).natDegree ≤ pb.d)
    (rel : pb.Rel F) : Wins (pr good)
      (pb.proto J good univ (fun p w => (F w).eval (pb.x p)) (fun p i => (M i).eval (pb.x p)) fun _ _ => True) := by
  refine (?_ : Lift _ _ _) (pb.complete (J := J) hh hq F M hF hM rel)
  exact .round fun _ _ => .round fun _ _ => .round fun _ _ => zc_lift _ _ (fun _ _ _ _ _ => .round fun _ _ => .round fun _ _ =>
    pb.back_lift J good _ _ _ _ _ _) _ _ _ _ _ _ _ _

/-- The error of the last round is attained. The prover commits to zeros, sends zeros, and ends with a multiple V of the
polynomial that vanishes on a set A of at most d positions. Allowing error 1/2 in every other round does not let the
last error fall below the chance that the coin is good and J lies in A. -/
theorem last_tight (hL : 2 < Fintype.card L) (A : Finset P) (hA : A.card ≤ pb.d)
    (hZ : pb.rd (∏ p ∈ A, (Polynomial.X - Polynomial.C (algebraMap S L (pb.x p)))) ≠ 0) (E) (hE : ∀ g, E g 0) (e : ℚ)
    (he : e < pr fun c => good c ∧ J c ⊆ A) :
    ¬ Doomed (pb.proto (η := η) J good univ 0 0 E) (1 / 2 :: 1 / 2 :: 1 / 2 :: (List.replicate m (1 / 2) ++ 1 / 2 :: 1 / 2 ::
      (List.replicate pb.n1 (1 / 2) ++ 1 / 2 :: (List.replicate pb.n2 (1 / 2) ++ (List.replicate κ (1 / 2) ++ [e]))))) := by
  suffices back : ∀ g f y G ε, ¬ Doomed (pb.back J good 0 (pass pb.x univ 0 0 g (0 : Fin η → S[X])) (E g 0) f y G ε)
      (List.replicate pb.n1 (1 / 2) ++ 1 / 2 :: (List.replicate pb.n2 (1 / 2) ++ (List.replicate κ (1 / 2) ++ [e]))) from
    alive' () fun g => alive' ⟨0, by simp⟩ fun _ => alive' 0 fun _ => zc_alive _ (fun _ _ _ _ _ => alive' 0 fun _ =>
      alive' (M := Cube a → L) 0 fun _ => back g _ _ _ _) _ _ _ _ _ _ _ _
  intro g f y0 G ε
  refine desc_alive _ (fun _ _ => alive' (M := L) 0 fun _ => desc_alive _ (fun _ _ =>
      cs_alive hL _ _ _ _ _ hZ fun a' ρ y h d => ?_) _ _ _ _) _ _ _ _
  set Z := ∏ p ∈ A, (Polynomial.X - Polynomial.C (algebraMap S L (pb.x p)))
  set y' := y - ∑ r, a' (.inr r) * ∑ j, eqv ρ j * pb.pubv r j
  have := d ⟨Polynomial.C (y' / mle ρ (pb.rd Z)) * Z, (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simpa using hA), by
      have : ∀ c j, pb.rd (Polynomial.C c * Z) j = c * pb.rd Z j := fun c j => by
        simp only [rd, coeff_C_mul, mul_sum, mul_left_comm]
      simp only [this, mul_left_comm _ (y' / _), ← mul_sum]
      exact div_mul_cancel₀ _ h⟩
  refine absurd ((pr_mono fun c hc w => w ⟨hc.1, fun p hp => ⟨by simp [pass, hank], ?_⟩, hE g⟩).trans this) (not_le.2 he)
  simp only [eval_mul, Z, eval_prod, Pi.zero_apply, map_zero, mul_zero, sum_const_zero]
  exact mul_eq_zero_of_right _ (prod_eq_zero (hc.2 hp) (by simp))
end Pub

/-- The extractor reads only the columns that are not erased. -/
theorem extr_erased (x : P → S) (D : Finset P) (col col' : P → Fin n → S) (mask mask' : P → Fin η → S)
    (h : ∀ p ∈ D, col p = col' p ∧ mask p = mask' p) (g R) : pass x D col mask g R ⊆ D ∧
      extr x D col mask g R = extr x D col' mask' g R := by
  classical
  have e : pass x D col mask g R = pass x D col' mask' g R := filter_congr fun p hp => by rw [(h p hp).1, (h p hp).2]
  refine ⟨filter_subset _ _, funext fun j => ?_⟩
  rw [extr, extr, ← e]
  exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun p hp => by rw [(h p (filter_subset _ _ hp)).1]
end AesProofSig
#print axioms AesProofSig.Pub.complete_good
#print axioms AesProofSig.Pub.last_tight
#print axioms AesProofSig.Wins.gr
#print axioms AesProofSig.Doomed.ungr
#print axioms AesProofSig.Acc.not_doomed
#print axioms AesProofSig.extr_erased
