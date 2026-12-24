import SemiHonest.Deterministic.Learner.ProductFormula

/-!
# When no query is heavy

The learner judges a query by its probability in a real execution whose parties are still *apart*, that is, have no query in
common that the learner has missed. If no query is heavy in this sense, then none is likely in the independent draws of the
product formula either (Step 2 of Appendix A). So the parties probably stay apart for one more computation (Step 3), and their
views are nearly independent (Step 5).
-/

noncomputable section
namespace SemiHonest.Deterministic
open Classical Finset Cryptography

variable {Z V S M α : Type}

/-- Draw two small sets independently, and condition on their meeting only inside `known`. If no other point is then likely to
be in either set, then none was likely before the conditioning. -/
theorem unlikely_before_conditioning {A B : Type} (μ : Law A) (ν : Law B) (D : A → Finset Z) (E : B → Finset Z)
    (known : Finset Z) {k : ℕ} {q p : ℝ} (few : ∀ y, #(E y) ≤ k) (hq : 0 ≤ q) (small : k * q ≤ 1 / 2)
    (apart : (μ.ex fun x => ν.pr fun y => D x ∩ E y ⊆ known) = p) (pos : 0 < p)
    (light : ∀ z ∉ known, (μ.ex fun x => ν.pr fun y => D x ∩ E y ⊆ known ∧ z ∈ D x ∪ E y) ≤ q * p)
    {z : Z} (hz : z ∉ known) : ν.pr (z ∈ E ·) ≤ 2 * q := by
  have most (y : B) : p / 2 ≤ μ.pr fun x => D x ∩ E y ⊆ known := by
    have meets := (μ.prod ν).pr_exists_mem_le_card_mul (E y \ known)
      (E := fun z w => D w.1 ∩ E w.2 ⊆ known ∧ z ∈ D w.1 ∪ E w.2) fun z hz => light z (mem_sdiff.1 hz).2
    have cases := (μ.prod ν).pr_le_add (E := fun w => D w.1 ∩ E w.2 ⊆ known) (F := fun w => D w.1 ∩ E y ⊆ known)
      (G := fun w => ∃ z ∈ E y \ known, D w.1 ∩ E w.2 ⊆ known ∧ z ∈ D w.1 ∪ E w.2) fun w hw =>
        or_iff_not_imp_left.2 fun meet => (not_subset.1 meet).imp fun z hz => by simp_all
    rw [Law.pr_prod μ ν fun w => D w.1 ∩ E w.2 ⊆ known, apart,
      ← Law.pr_map _ Prod.fst fun x => D x ∩ E y ⊆ known, Law.prod_map_fst] at cases
    have : (#(E y \ known) : ℝ) ≤ k := by grw [sdiff_subset, few y]
    nlinarith [mul_nonneg hq pos.le]
  have : ν.pr (z ∈ E ·) * (p / 2) ≤ q * p := by
    refine le_trans ?_ (light z hz)
    rw [← Law.pr_prod μ ν fun w => D w.1 ∩ E w.2 ⊆ known ∧ z ∈ D w.1 ∪ E w.2, Law.pr_prod', Law.pr_eq, ← Law.ex_mul_const]
    refine Law.ex_mono _ fun y => ?_
    split_ifs with hy
    · simpa [hy] using most y
    · simpa using Law.pr_nonneg _ _
  nlinarith

namespace Learner
variable (L : Learner Z V S M) (i : Bool) (next : S → QueryAlg Z V α) (h : List M) (σ : Table Z V)

/-- The parties ask at most `k` queries each, and the threshold is well below `1 / k`. -/
structure Fits (k : ℕ) : Prop where
  few : L.QueriesAtMost k
  pos : 0 < L.q
  small : 8 * k * L.q ≤ 1

/-- The queries of the party `i`, once it has also run `next`. -/
def extended (a : S) (H : Z → V) : Finset Z := L.queries i a h H ∪ ((next a).asked H).toFinset

theorem local_extended (a : S) : Local (L.extended i next h a) (L.extended i next h a) := fun H H' e => by
  rw [extended, L.local_queries i a h H H' fun z hz => e z (mem_union_left _ hz),
    QueryAlg.asked_congr fun z hz => e z (mem_union_right _ (List.mem_toFinset.2 hz)), extended]

theorem local_next (a : S) : Local (L.extended i next h a) fun H => (next a).run H := fun _ _ e =>
  QueryAlg.run_congr fun z hz => e z (mem_union_right _ (List.mem_toFinset.2 hz))

variable [Fintype Z]

/-- Every query that both parties asked during `h` is in `σ`. The paper writes `a ∼ b`. -/
def Apart (ω : Outcome Z V S) : Prop := L.asked false h ω ∩ L.asked true h ω ⊆ σ.dom

/-- The parties are still apart after the party `i` has run `next`. -/
def StayApart (ω : Outcome Z V S) : Prop := L.extended i next h (ω.2 i) ω.1 ∩ L.asked (!i) h ω ⊆ σ.dom

theorem apart_iff (ω : Outcome Z V S) : L.Apart h σ ω ↔ L.asked i h ω ∩ L.asked (!i) h ω ⊆ σ.dom := by
  cases i
  · rfl
  · rw [Apart, inter_comm]; rfl

variable [Finite V] [Nonempty V]

/-- Given that the parties have said `h` and are apart, one of them has asked `z` with probability above `q`. -/
def Heavy (z : Z) : Prop :=
  σ z = none ∧ L.q * ((L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω) <
    (L.world σ).pr fun ω => (L.Said h ω ∧ L.Apart h σ ω) ∧ z ∈ L.asked false h ω ∪ L.asked true h ω

def Light : Prop := ¬∃ z, L.Heavy h σ z

/-- The learner's guess at the view of the party `i`. -/
def guess : Law (S × Table Z V) := (L.side i h σ).map fun y => L.view i y.1 h y.2

variable {L h σ} {k : ℕ}

/-- **Step 2.** No query outside `σ` is likely in a party's independent draw. -/
theorem Light.unlikely (light : L.Light h σ) (fits : L.Fits k) (pos : 0 < (L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω)
    {z : Z} (hz : z ∉ σ.dom) : ((L.side (!i) h σ).pr fun y => z ∈ L.queries (!i) y.1 h y.2) ≤ 2 * L.q := by
  have formula := L.pr_queries i h σ (D := fun a => L.queries i a h) (L.local_queries i · h) (fun _ _ => Subset.refl _)
  have total := formula fun _ _ => True
  simp only [and_true, ← L.apart_iff i] at formula total
  have weight := L.weights_nonneg i h σ
  rw [total] at pos
  refine unlikely_before_conditioning (L.side i h σ) (L.side (!i) h σ) (fun x => L.queries i x.1 h x.2)
    (fun y => L.queries (!i) y.1 h y.2) σ.dom (fun y => fits.few (!i) y.1 h y.2) fits.pos.le (by linarith [fits.small]) rfl
    (pos_of_mul_pos_right pos weight) (fun z hz => ?_) hz
  have union (ω) : L.asked false h ω ∪ L.asked true h ω = L.asked i h ω ∪ L.asked (!i) h ω := by
    cases i
    · rfl
    · exact union_comm _ _
  have : ¬L.Heavy h σ z := fun heavy => light ⟨z, heavy⟩
  simp only [Heavy, Table.notMem_dom.1 hz, true_and, not_lt, union] at this
  rw [formula fun d e => z ∈ d ∪ e, total, mul_left_comm L.q] at this
  exact le_of_mul_le_mul_left this (pos_of_mul_pos_left pos (pos_of_mul_pos_right pos weight).le)

variable {next}

/-- Hence the other party's independent draw rarely meets the queries of the party `i`. -/
theorem Light.rarely_meet (light : L.Light h σ) (fits : L.Fits k) (few : ∀ a H, #((next a).asked H).toFinset ≤ k)
    (pos : 0 < (L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω) (a : S) (H : Z → V) :
    ((L.side (!i) h σ).pr fun y => ¬L.extended i next h a H ∩ L.queries (!i) y.1 h y.2 ⊆ σ.dom) ≤ 4 * k * L.q := by
  have card : (#(L.extended i next h a H \ σ.dom) : ℝ) ≤ k + k := by
    grw [sdiff_subset, extended, card_union_le, fits.few i a h H, few a H, Nat.cast_add]
  calc _ ≤ (L.side (!i) h σ).pr fun y => ∃ z ∈ L.extended i next h a H \ σ.dom, z ∈ L.queries (!i) y.1 h y.2 :=
        Law.pr_mono _ fun y meet => by grind
    _ ≤ _ := Law.pr_exists_mem_le_card_mul _ _ fun z hz => light.unlikely i fits pos (mem_sdiff.1 hz).2
    _ ≤ _ := by nlinarith [fits.pos]

/-- So the parties stay apart in almost all of the independent draws. -/
theorem Light.weight_le (light : L.Light h σ) (fits : L.Fits k) (few : ∀ a H, #((next a).asked H).toFinset ≤ k)
    (pos : 0 < (L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω) :
    L.weight i h σ * L.weight (!i) h σ * (1 - 4 * k * L.q) ≤
      (L.world σ).pr fun ω => L.Said h ω ∧ L.StayApart i next h σ ω := by
  have formula := L.pr_queries i h σ (L.local_extended i next h) (fun _ _ => subset_union_left) fun _ _ => True
  simp only [and_true] at formula
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (Law.const_le_ex _ fun x => ?_) (L.weights_nonneg i h σ)) formula.symm
  have := light.rarely_meet i fits few pos x.1 x.2
  rw [Law.pr_not] at this
  linarith

omit [Finite V] [Nonempty V] in
theorem StayApart.apart {ω : Outcome Z V S} (stay : L.StayApart i next h σ ω) : L.Apart h σ ω :=
  (L.apart_iff i h σ ω).2 ((inter_subset_inter_right subset_union_left).trans stay)

/-- **Step 3.** The next computation is unlikely to ask a query that only the other party knows. -/
theorem Light.pr_missed_le (light : L.Light h σ) (fits : L.Fits k) (few : ∀ a H, #((next a).asked H).toFinset ≤ k) :
    ((L.world σ).pr fun ω => (L.Said h ω ∧ L.Apart h σ ω) ∧ ¬L.StayApart i next h σ ω) ≤
      4 * k * L.q * (L.world σ).pr (L.Said h) := by
  have split := (L.world σ).pr_and_add_pr_and_not (fun ω => L.Said h ω ∧ L.Apart h σ ω) (L.StayApart i next h σ)
  rw [Law.pr_congr _ (F := fun ω => L.Said h ω ∧ L.StayApart i next h σ ω)
    fun ω => ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, e.2.apart⟩, e.2⟩⟩] at split
  have said := (L.world σ).pr_mono (E := fun ω => L.Said h ω ∧ L.Apart h σ ω) fun _ e => e.1
  have nonneg : 0 ≤ 4 * k * L.q := by positivity [fits.pos]
  suffices ((L.world σ).pr fun ω => L.Said h ω ∧ L.Apart h σ ω) * (1 - 4 * k * L.q) ≤
    (L.world σ).pr fun ω => L.Said h ω ∧ L.StayApart i next h σ ω by nlinarith
  rcases ((L.world σ).pr_nonneg fun ω => L.Said h ω ∧ L.Apart h σ ω).eq_or_lt with zero | pos
  · rw [← zero, zero_mul]; exact Law.pr_nonneg _ _
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith [fits.small])) (light.weight_le i fits few pos)
  have total := L.pr_queries i h σ (L.local_queries i · h) (fun _ _ => Subset.refl _) fun _ _ => True
  simp only [and_true, ← L.apart_iff i] at total
  rw [total]
  exact mul_le_of_le_one_right (L.weights_nonneg i h σ) (Law.ex_le_const _ fun _ => Law.pr_le_one _ _)

/-- **Step 5.** While the parties stay apart, the other party's real view can be replaced by the learner's guess. -/
theorem Light.ex_sub_guess_le (light : L.Light h σ) (fits : L.Fits k) (few : ∀ a H, #((next a).asked H).toFinset ≤ k)
    {ψ : S × α × (Z → V) → S × Table Z V → ℝ} (h0 : ∀ x v, 0 ≤ ψ x v) (h1 : ∀ x v, ψ x v ≤ 1) :
    ((L.world σ).ex fun ω => if L.Said h ω ∧ L.StayApart i next h σ ω then σ.law.ex fun G =>
        let x := (ω.2 i, (next (ω.2 i)).run ω.1, (L.asked (!i) h ω).piecewise G ω.1)
        ψ x (L.view (!i) (ω.2 !i) h ω.1) - (L.guess (!i) h σ).ex (ψ x) else 0) ≤
      8 * k * L.q * (L.world σ).pr (L.Said h) := by
  have nonneg : 0 ≤ 4 * k * L.q := by positivity [fits.pos]
  have said := (L.world σ).pr_nonneg (L.Said h)
  rcases ((L.world σ).pr_nonneg fun ω => L.Said h ω ∧ L.Apart h σ ω).eq_or_lt with zero | pos
  · refine Law.ex_le_const_support _ fun ω hω => ?_
    rw [ite_eq_right fun e => Law.pr_eq_zero_iff.1 zero.symm ω hω ⟨e.1, e.2.apart⟩]
    nlinarith
  have weight := L.weights_nonneg i h σ
  have weight_le : L.weight i h σ * L.weight (!i) h σ ≤ 2 * (L.world σ).pr (L.Said h) := by
    nlinarith [(light.weight_le i fits few pos).trans (Law.pr_mono _ (E' := L.Said h) fun _ e => e.1), fits.small]
  have formula := L.product_formula i h σ (L.local_extended i next h) (L.local_next i next h) (fun _ _ => subset_union_left)
    fun x v => ψ x v - (L.guess (!i) h σ).ex (ψ x)
  refine ((Law.ex_congr _ fun ω => ?_).trans formula).trans_le
    ((mul_le_mul_of_nonneg_left (Law.ex_le_const _ (c := 4 * k * L.q) fun x => ?_) weight).trans (by nlinarith))
  · exact if_congr .rfl rfl rfl
  -- Without the condition that the draws are apart, the mean would be zero.
  refine le_trans ?_ (light.rarely_meet i fits few pos x.1 x.2)
  let ψ' := ψ (x.1, (next x.1).run x.2, x.2)
  have mean : ((L.side (!i) h σ).ex fun y => ψ' (L.view (!i) y.1 h y.2) - (L.guess (!i) h σ).ex ψ') = 0 := by
    simp [Law.ex_sub, guess]
  rw [← zero_add (Law.pr _ _), Law.pr_eq]
  refine le_of_le_of_eq (Law.ex_mono _ fun y => ?_) ((Law.ex_add _ _ _).trans (congrArg (· + _) mean))
  have := (L.guess (!i) h σ).ex_le_const (φ := ψ') (h1 _)
  have := h0 (x.1, (next x.1).run x.2, x.2) (L.view (!i) y.1 h y.2)
  split_ifs <;> linarith

end Learner
end SemiHonest.Deterministic
