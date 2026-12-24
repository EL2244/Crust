import Bisection.Background.Domination
import Bisection.Rule.GridSums
import Bisection.Rule.Monotone

/-! # Following a message through the rounds (Section 7.4)

We keep numbers `p (x, z; m)` that are stochastically below the distribution of the message `favor c k`. Since a vertex
that hears more never says less, one round of the sums over the grid gives numbers that are below the next round. So
errors of rounding need no analysis: any mass that goes missing only makes the bound worse. -/

noncomputable section

open Finset MeasureTheory

namespace Bisection

def messages : Finset ℤ := Icc (-5) 5

theorem mem_messages {m : ℤ} : m ∈ messages ↔ -5 ≤ m ∧ m ≤ 5 := mem_Icc

/-- A function on the grid for each message. It is `δ` times the paper's `p (x, z; m)`. -/
abbrev Masses : Type := ℤ → Grid

/-- The mass of the messages from `m` up. -/
def massFrom (p : Masses) (m : ℤ) : Grid := fun x z => ∑ a ∈ Icc m 5, p a x z

/-- The masses are stochastically below the message after `k` rounds, as the color `c` sees it. -/
structure IsBelow (c : Bool) (k : ℕ) (p : Masses) : Prop where
  nonneg : ∀ m x z, 0 ≤ p m x z
  le : ∀ m ∈ messages, ∀ x z, massFrom p m x z ≤ (gridP x z).real {t | m ≤ favor c k t}

variable {c : Bool} {k : ℕ} {p r : Masses}

theorem IsBelow.mono {j : ℕ} (h : IsBelow c k p) (later : k ≤ j) : IsBelow c j p :=
  ⟨h.nonneg, fun m hm x z => (h.le m hm x z).trans <|
    measureReal_mono fun t (le : m ≤ favor c k t) => le.trans (favor_mono c later t)⟩

/-- The inequality (7.9). -/
theorem IsBelow.dominated (h : IsBelow c k p) (x z : ℤ) :
    Dominated (· ≤ ·) messages (p · x z) fun a => (gridP x z).real {t | favor c k t = a} := by
  refine .of_tails (h.nonneg · x z) (fun _ => measureReal_nonneg) fun m hm => (h.le m hm x z).trans_eq ?_
  rw [← sum_measureReal_mul_ind _ (fun a => measurable_favor c k (.singleton a))
    (fun t => mem_messages.2 (favor_range c k t)) (m ≤ ·), sum_mul_ind]
  congr 1
  ext a
  simp only [mem_filter, mem_messages, mem_Icc] at hm ⊢
  omega

/-- Every message is at least -5. -/
theorem gridP_from_least (c : Bool) (k : ℕ) (x z : ℤ) : (gridP x z).real {t | -5 ≤ favor c k t} = density x := by
  simp only [favor_range]
  exact gridP_univ x z

/-- All the mass is on the least message. -/
def leastMasses : Masses := fun m x _ => if m = -5 then density x else 0

theorem leastMasses_nonneg (m x z : ℤ) : 0 ≤ leastMasses m x z := by
  rw [leastMasses, ← gridP_univ x z]
  split
  exacts [measureReal_nonneg, le_rfl]

theorem isBelow_leastMasses (c : Bool) (k : ℕ) : IsBelow c k leastMasses := by
  refine ⟨leastMasses_nonneg, fun m hm x z => ?_⟩
  simp only [massFrom, leastMasses, sum_ite_eq', mem_Icc]
  split
  · obtain rfl : m = -5 := by have := mem_messages.1 hm; omega
    exact (gridP_from_least c k x z).ge
  · exact measureReal_nonneg

/-! ## What the top of a branch knows -/

/-- The label of a vertex and the two messages that it hears. The paper writes `(l, a, b)`. The label is the true
one, and the messages are as the color `c` sees them. -/
abbrev View : Type := Label × ℤ × ℤ

def views : Finset View := univ ×ˢ messages ×ˢ messages

/-- The same label, and messages that are at least as favorable. -/
def View.Le (v w : View) : Prop := v.1 = w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2

theorem View.Le.refl (v : View) : v.Le v := ⟨rfl, le_rfl, le_rfl⟩

/-- The message that the vertex sends on, as the color `c` sees it. -/
def View.sends (c : Bool) (v : View) : ℤ := Ψ (v.1.seenBy c) v.2.1 v.2.2

theorem View.Le.sends {v w : View} (h : v.Le w) (c : Bool) : v.sends c ≤ w.sends c := by
  rw [View.sends, h.1]
  exact Ψ_mono _ h.2.1 h.2.2

/-- The view from the top of a branch after `k` rounds. -/
def viewOf (c : Bool) (k : ℕ) (t : Branch) : View := (t [], favor c k (t.child false), favor c k (t.child true))

theorem viewOf_mem (c : Bool) (k : ℕ) (t : Branch) : viewOf c k t ∈ views := by
  simp [viewOf, views, mem_messages, favor_range]

theorem viewOf_eq (c : Bool) (k : ℕ) (l : Label) (a b : ℤ) :
    {t | viewOf c k t = (l, a, b)} = Branch.node l {t | favor c k t = a} {t | favor c k t = b} := by
  simp [viewOf, Branch.node]

theorem measurableSet_viewOf (c : Bool) (k : ℕ) (v : View) : MeasurableSet {t | viewOf c k t = v} := by
  rw [viewOf_eq]
  exact Branch.measurableSet_node _ (measurable_favor c k (.singleton _)) (measurable_favor c k (.singleton _))

/-- A pinned vertex does not listen, so nothing is lost if it is told the least messages. -/
def heardBy : Label → Masses → Masses
  | .blue, p | .red, p => p
  | .pinnedBlue, _ | .pinnedRed, _ => leastMasses

theorem IsBelow.heardBy (h : IsBelow c k p) : ∀ l, IsBelow c k (heardBy l p)
  | .blue | .red => h
  | .pinnedBlue | .pinnedRed => isBelow_leastMasses c k

/-- The mass of a view, with `p` for the first branch behind the vertex and `q` for the second. For `p = q` and an
unpinned label this is `δ` times the paper's `J (x, y; l, a, b)`, with the sum cut off at the box. -/
def viewMass (p q : Masses) (v : View) : Grid := vertexSum v.1 (heardBy v.1 p v.2.1) (heardBy v.1 q v.2.2)

theorem viewMass_nonneg (p₀ : ∀ m x z, 0 ≤ p m x z) (v : View) (x y : ℤ) : 0 ≤ viewMass p p v x y := by
  have heard : ∀ l m x z, 0 ≤ heardBy l p m x z
    | .blue | .red => p₀
    | .pinnedBlue | .pinnedRed => leastMasses_nonneg
  exact vertexSum_nonneg _ (heard _ _) (heard _ _) x y

private theorem sum_vertexSum_mul (l : Label) (p q : Masses) (g : ℤ → ℤ → ℝ) (x y : ℤ) :
    ∑ a ∈ messages, ∑ b ∈ messages, vertexSum l (p a) (q b) x y * g a b =
      ∑ x' ∈ box, ∑ x'' ∈ box, noise x (x' + x'') * chance l (x' + x'' + y) *
        ∑ a ∈ messages, ∑ b ∈ messages, p a x' (x'' + y) * q b x'' (x' + y) * g a b := by
  simp only [vertexSum, sum_mul, mul_sum, mul_assoc]
  exact sum_comm₂ ..

/-- The inequality (7.10). -/
theorem IsBelow.dominated_views (hp : IsBelow c k p) (x y : ℤ) :
    Dominated View.Le views (viewMass p p · x y) fun v => (gridD x y).real {t | viewOf c k t = v} := by
  refine ⟨(viewMass_nonneg hp.nonneg · x y), fun _ => measureReal_nonneg, fun g g₀ mono => ?_⟩
  simp only [views, sum_product, viewMass]
  refine sum_le_sum fun l _ => ?_
  let law : Masses := fun a x z => (gridP x z).real {t | favor c k t = a}
  trans ∑ a ∈ messages, ∑ b ∈ messages, vertexSum l (law a) (law b) x y * g (l, a, b)
  · rw [sum_vertexSum_mul, sum_vertexSum_mul]
    refine sum_le_sum fun x' _ => sum_le_sum fun x'' _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (noise_nonneg ..) (chance_nonneg ..))
    exact ((hp.heardBy l).dominated ..).le₂ ((hp.heardBy l).dominated ..) (fun a b => g (l, a, b)) (fun _ _ => g₀ _)
      (fun _ _ _ le => mono _ _ ⟨rfl, le, le_rfl⟩) fun _ _ _ le => mono _ _ ⟨rfl, le_rfl, le⟩
  · refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (g₀ _)
    rw [viewOf_eq]
    exact vertexSum_le (measurable_favor c k (.singleton a)) (measurable_favor c k (.singleton b)) l
      (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_nonneg) (fun _ _ => le_rfl) (fun _ _ => le_rfl) x y

/-! ## One round -/

/-- The right-hand side of (7.7): the mass of the messages from `m` up, one round later. It has one more factor `κ`
than in the paper, and for `m = -5` it is the total mass. -/
def nextFrom (c : Bool) (p q : Masses) (m : ℤ) : Grid := fun x z =>
  if m = -5 then density x else arcSum (fun x y => ∑ v ∈ views, viewMass p q v x y * ind (m ≤ v.sends c)) x z

/-- From masses below one round, the sums give tails below the next. This is Step 1 in the proof of Lemma 7.6. -/
theorem IsBelow.nextFrom_le (hp : IsBelow c k p) (m x z : ℤ) :
    nextFrom c p p m x z ≤ (gridP x z).real {t | m ≤ favor c (k + 1) t} := by
  unfold nextFrom
  split
  · rw [‹m = -5›, gridP_from_least]
  · refine arcSum_le (measurable_favor c (k + 1) (.of_discrete (s := {a | m ≤ a}))) (fun x y => ?_) x z
    refine ((hp.dominated_views x y).le _ (fun _ => ind_nonneg _)
      fun v w le => ind_mono fun h => h.trans (le.sends c)).trans_eq ?_
    exact sum_measureReal_mul_ind _ (measurableSet_viewOf c k) (viewOf_mem c k) (m ≤ ·.sends c)

/-- The inequality (7.7): a round leads from `p` and `q` to at least `r`. -/
def LeadsTo (c : Bool) (p q r : Masses) : Prop := ∀ m ∈ messages, ∀ x z, massFrom r m x z ≤ nextFrom c p q m x z

/-- **Lemma 7.6, the induction.** If `p` is below round `k` and a round leads from `p` to `r`, then `r` is below round
`k + 1`. -/
theorem IsBelow.next (hp : IsBelow c k p) (leads : LeadsTo c p p r) (r₀ : ∀ m x z, 0 ≤ r m x z) : IsBelow c (k + 1) r :=
  ⟨r₀, fun m hm x z => (leads m hm x z).trans (hp.nextFrom_le m x z)⟩

end Bisection
