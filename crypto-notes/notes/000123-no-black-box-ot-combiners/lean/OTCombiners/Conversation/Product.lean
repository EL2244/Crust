import OTCombiners.Conversation.Pasting
import OTCombiners.Background.Fibers
/-!
# The product form of the views (Lemma 6.5)

Given the history, the good states are distributed like two independent views that happen to be compatible. Where the
paper considers views in the middle of the next move, we let the mover's side carry a whole function `ω` of its own,
from which that move can be run.
-/
noncomputable section
namespace OTCombiners
open Cryptography Finset

variable {Item Val Msg Ann A B : Type}

/-- Nonnegative weights are a multiple of a law. -/
theorem exists_normalized {X : Type} {s : Finset X} (nonempty : s.Nonempty) {φ : X → ℝ} (nonneg : ∀ a, 0 ≤ φ a) :
    ∃ (α : Law X) (c : ℝ), 0 ≤ c ∧ α.support ⊆ s ∧ ∀ f, ∑ a ∈ s, φ a * f a = c * α.ex f := by
  classical
  rcases (sum_nonneg fun a (_ : a ∈ s) => nonneg a).eq_or_lt with zero | pos
  · refine ⟨unifOn s nonempty, 0, le_rfl, by rw [support_unifOn], fun f => ?_⟩
    rw [zero_mul]
    exact sum_eq_zero fun a ha => by rw [(sum_eq_zero_iff_of_nonneg fun a _ => nonneg a).1 zero.symm a ha, zero_mul]
  · refine ⟨.ofFinset s (fun a => φ a / ∑ a ∈ s, φ a) (fun a _ => div_nonneg (nonneg a) pos.le)
      (by rw [← sum_div, div_self pos.ne']), _, pos.le, fun a ha => ?_, fun f => ?_⟩
    · by_contra out
      exact Law.mem_support.1 ha (by rw [Law.mass_ofFinset, ite_eq_right out])
    · rw [Law.ex_ofFinset, mul_sum]
      exact sum_congr rfl fun a _ => by field_simp

/-- The paper's `a ∼ b`: the two memories have only public items in common. -/
def Compatible (P a b : Memory Item Val) : Prop := ∀ x ∈ items a, x ∈ items b → x ∈ items P

theorem good_iff_compatible {P : Memory Item Val} {memory : Party → Memory Item Val} (p : Party) :
    Good P memory ↔ Compatible P (memory p.other) (memory p) := by
  cases p <;> simp only [Good, Compatible, Party.forall_iff, Party.other] <;> grind

/-- A party's secret, and the items that it has touched. -/
structure PrivateView (Item Val A B : Type) where
  secret : A ⊕ B
  memory : Memory Item Val

def secretOf : Party → A × B → A ⊕ B
  | .alice, secrets => .inl secrets.1
  | .bob, secrets => .inr secrets.2

/-- `ω` agrees with the memory `a` outside the public items. -/
def AgreesPrivately (P a : Memory Item Val) (ω : Item → Val) : Prop := ∀ e ∈ a, e.1 ∉ items P → ω e.1 = e.2

namespace Conversation
variable (C : Conversation Item Val Msg Ann A B)

def privateView (i : ℕ) (p : Party) (w : Run Item Val A B) : PrivateView Item Val A B :=
  ⟨secretOf p w.1, (C.state i w).memory p⟩

theorem move_eq (secrets : A × B) (p : Party) : C.move secrets p = (secretOf p secrets).elim C.moveA C.moveB := by
  cases p <;> rfl

/-- The probability that the party has this secret. -/
def prSecret (p : Party) (secret : A ⊕ B) : ℝ := (C.secretA.prod C.secretB).pr (secretOf p · = secret)

theorem pr_secrets (p : Party) (a b : A ⊕ B) :
    ((C.secretA.prod C.secretB).pr fun s => secretOf p.other s = a ∧ secretOf p s = b) =
      C.prSecret p.other a * C.prSecret p b := by
  have key (a b : A ⊕ B) : ((C.secretA.prod C.secretB).pr fun s => secretOf .alice s = a ∧ secretOf .bob s = b) =
      C.prSecret .alice a * C.prSecret .bob b := by
    refine (Law.pr_prod_and _ _ (Sum.inl · = a) (Sum.inr · = b)).trans (congrArg₂ _ ?_ ?_)
    · exact congrArg (·.pr (Sum.inl · = a)) (Law.prod_map_fst C.secretA C.secretB).symm
    · exact congrArg (·.pr (Sum.inr · = b)) (Law.prod_map_snd C.secretA C.secretB).symm
  cases p
  · exact ((Law.pr_congr _ fun _ => and_comm).trans (key b a)).trans (mul_comm _ _)
  · exact key a b

variable {C} {i : ℕ} {σ : History Item Val Msg Ann} {p : Party} {a b : PrivateView Item Val A B}

variable (C i σ p) in
/-- The paper's `𝒱`: the party has this view in some state with the history `σ`. -/
def Occurs (a : PrivateView Item Val A B) : Prop := ∃ w, (C.state i w).history = σ ∧ C.privateView i p w = a

/-- A state arises if and only if the secrets are those of the two views and the values agree with it. -/
theorem Admissible.state_iff (hC : C.Admissible) (ha : C.Occurs i σ p.other a) (hb : C.Occurs i σ p b)
    (w : Run Item Val A B) :
    (C.state i w).history = σ ∧ C.privateView i p.other w = a ∧ C.privateView i p w = b ↔
      (secretOf p.other w.1 = a.secret ∧ secretOf p w.1 = b.secret) ∧
        AgreesPrivately σ.published a.memory w.2 ∧ Agrees w.2 (σ.published ++ b.memory) := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, fun e mem _ => C.agrees_memory i w _ e mem,
      agrees_append.2 ⟨C.agrees_published i w, C.agrees_memory i w p⟩⟩
  · rintro ⟨⟨secretA, secretB⟩, ownA, rest⟩
    obtain ⟨common, ownB⟩ := agrees_append.1 rest
    obtain ⟨wa, historyA, rfl⟩ := ha
    obtain ⟨wb, historyB, rfl⟩ := hb
    replace ownA : Agrees w.2 ((C.state i wa).memory p.other) := fun e mem => by
      by_cases h : e.1 ∈ items σ.published
      · obtain ⟨v, hv⟩ := h
        exact (common _ hv).trans ((C.agrees_published i wa _ (historyA ▸ hv)).symm.trans
          (C.agrees_memory i wa _ e mem))
      · exact ownA e mem h
    have both {F : Party → Run Item Val A B → Prop} (hb : F p wb) (ha : F p.other wa) (q : Party) :
        F q (if q = p then wb else wa) := by
      rcases p.eq_or_eq_other q with rfl | rfl <;> simpa
    have pasted := hC.paste (i := i) (w' := w) (fun q => if q = p then wb else wa)
      (both (F := fun _ u => (C.state i u).history = σ) historyB historyA)
      (both (F := fun q u => C.move w.1 q = C.move u.1 q) (by simp only [move_eq, secretB, privateView])
        (by simp only [move_eq, secretA, privateView]))
      common (both (F := fun q u => Agrees w.2 ((C.state i u).memory q)) ownB ownA)
    simp [privateView, pasted, secretA, secretB]

/-- The probability of a good state is a factor for one view times a factor for the other. The second factor can take
in any event that does not depend on the private items of the first view. -/
theorem Admissible.pr_state (hC : C.Admissible) (ha : C.Occurs i σ p.other a) (hb : C.Occurs i σ p b)
    {E : (Item → Val) → Prop} (blind : DependsOn E (items a.memory \ items σ.published)ᶜ)
    (compatible : Compatible σ.published a.memory b.memory) :
    C.runs.pr (fun w =>
        ((C.state i w).history = σ ∧ C.privateView i p.other w = a ∧ C.privateView i p w = b) ∧ E w.2) =
      C.prSecret p.other a.secret * C.values.pr (AgreesPrivately σ.published a.memory) *
        (C.prSecret p b.secret * C.values.pr fun ω => Agrees ω (σ.published ++ b.memory) ∧ E ω) := by
  have values := hC.independent (items a.memory \ items σ.published) (AgreesPrivately σ.published a.memory)
    (fun ω => Agrees ω (σ.published ++ b.memory) ∧ E ω)
    (dependsOn_of_imp fun ω ω' same h e mem hidden => (same e.1 ⟨⟨e.2, mem⟩, hidden⟩).trans (h e mem hidden))
    fun ω ω' same => congrArg₂ And (dependsOn_agrees _ fun x hx => same x fun ⟨mine, hidden⟩ => hidden <| by
      rw [items_append] at hx
      exact hx.elim id (compatible x mine)) (blind same)
  rw [mul_mul_mul_comm, ← values, ← pr_secrets, ← Law.pr_prod_and]
  exact Law.pr_congr _ fun w => by rw [hC.state_iff ha hb]; simp only [and_assoc]

/-- **Lemma 6.5.** Let `α` be the law of the other party's view, and `β` that of the view of `p` together with the
values. On the good states with the history `σ`, the true distribution is a multiple of `α × β`, for all events that do
not look up the other party's private items in `ω`. -/
theorem Admissible.product (hC : C.Admissible) (p : Party) (occurs : 0 < C.runs.pr fun w => GoodAt σ (C.state i w)) :
    ∃ (α : Law (PrivateView Item Val A B)) (β : Law (PrivateView Item Val A B × (Item → Val))) (c : ℝ), 0 ≤ c ∧
      (∀ a ∈ α.support, C.Occurs i σ p.other a) ∧ (∀ b ∈ β.support, C.Occurs i σ p b.1) ∧
      ∀ E : PrivateView Item Val A B → PrivateView Item Val A B → (Item → Val) → Prop,
        (∀ a b, DependsOn (E a b) (items a.memory \ items σ.published)ᶜ) →
        C.runs.pr (fun w => GoodAt σ (C.state i w) ∧ E (C.privateView i p.other w) (C.privateView i p w) w.2) =
          c * (α.prod β).pr fun x => Compatible σ.published x.1.memory x.2.1.memory ∧ E x.1 x.2.1 x.2.2 := by
  classical
  let 𝒱 (q : Party) := (C.runs.support.filter fun w => (C.state i w).history = σ).image (C.privateView i q)
  have mem (q : Party) {w} (hw : w ∈ C.runs.support) (h : (C.state i w).history = σ) : C.privateView i q w ∈ 𝒱 q :=
    mem_image_of_mem _ (mem_filter.2 ⟨hw, h⟩)
  have occ {q a} (h : a ∈ 𝒱 q) : C.Occurs i σ q a :=
    let ⟨w, hw, e⟩ := mem_image.1 h
    ⟨w, (mem_filter.1 hw).2, e⟩
  obtain ⟨w₀, hw₀, history₀, -⟩ := Law.pr_pos_iff.1 occurs
  obtain ⟨α, cA, nonnegA, supportA, sumA⟩ := exists_normalized ⟨_, mem p.other hw₀ history₀⟩
    (φ := fun a => C.prSecret p.other a.secret * C.values.pr (AgreesPrivately σ.published a.memory))
    fun _ => mul_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
  obtain ⟨β, cB, nonnegB, supportB, sumB⟩ := exists_normalized ⟨_, mem p hw₀ history₀⟩
    (φ := fun b => C.prSecret p b.secret * C.values.pr (Agrees · (σ.published ++ b.memory)))
    fun _ => mul_nonneg (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
  refine ⟨α, β.bind fun b => (C.values.cond (Agrees · (σ.published ++ b.memory))).map (Prod.mk b), cA * cB,
    mul_nonneg nonnegA nonnegB, fun a h => occ (supportA h), fun x h => ?_, fun E blind => ?_⟩
  · obtain ⟨b, hb, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 h
    exact occ (supportB hb)
  rw [pr_eq_sum_fibers_of_mem _ (fun w => (C.privateView i p.other w, C.privateView i p w)) (𝒱 p.other ×ˢ 𝒱 p)
    fun w hw h => mem_product.2 ⟨mem _ hw h.1.1, mem _ hw h.1.1⟩,
    sum_product, Law.pr_prod, mul_assoc, ← Law.ex_const_mul, ← sumA]
  refine sum_congr rfl fun a ha => ?_
  rw [Law.pr_bind, ← sumB, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [Law.pr_map, mul_assoc (C.prSecret p b.secret), Law.pr_mul_pr_cond]
  by_cases compatible : Compatible σ.published a.memory b.memory
  · simp only [compatible, true_and, Prod.mk.injEq]
    rw [← hC.pr_state (occ ha) (occ hb) (blind a b) compatible]
    refine Law.pr_congr _ fun w => ⟨?_, ?_⟩
    · rintro ⟨⟨rfl, rfl⟩, good, e⟩
      exact ⟨⟨good.1, rfl, rfl⟩, e⟩
    · rintro ⟨⟨history, rfl, rfl⟩, e⟩
      exact ⟨⟨rfl, rfl⟩, ⟨history, (good_iff_compatible p).2 compatible⟩, e⟩
  · simp only [compatible, false_and, and_false, Law.pr_false, mul_zero, Prod.mk.injEq]
    refine Law.pr_eq_zero _ ?_
    rintro w ⟨⟨rfl, rfl⟩, good, -⟩
    exact compatible ((good_iff_compatible p).1 good.2)

end Conversation
end OTCombiners
