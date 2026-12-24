import StatelessSigner.AbstractForgeryBound
/-! Counting preimages at an edge. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
open RandomFunctionGame (Ty)
theorem pr_fib {Ω κ : Type} [Fintype Ω] (f : Ω → κ) (s : Finset κ) (h : ∀ ω, f ω ∈ s) (E : Ω → Prop) :
    pr E = ∑ k ∈ s, pr fun ω => E ω ∧ f ω = k := by
  simp only [pr]; rw [← expect_sum_comm]; congr 1; funext ω
  by_cases g : E ω <;> simp [g, h ω]
theorem pr_split {Ω : Type} [Fintype Ω] (E F : Ω → Prop) :
    pr E = pr (fun ω => E ω ∧ F ω) + pr fun ω => E ω ∧ ¬ F ω := by
  simp only [pr]; rw [← expect_add_distrib]; congr 1; funext ω
  by_cases a : E ω <;> by_cases b : F ω <;> simp [a, b]
/-- A guess that reads x only through f x hits a light value g x rarely. -/
theorem light_count {X κ β : Type} [Fintype X] (K : ℝ) (hK : 1 ≤ K) (f : X → κ) (g : X → β) (E F : X → Prop)
    (h1 : ∀ x x', E x → f x' = f x → (E x' → g x' = g x) ∧ (g x' ≠ g x → F x'))
    (h2 : ∀ x, E x → K * pr (fun x' => f x' = f x ∧ g x' = g x) ≤ pr fun x' => f x' = f x) :
    (K - 1) * pr E ≤ pr F := by
  rw [pr_fib f (univ.image f) (by simp) E, pr_fib f (univ.image f) (by simp) F, mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases h : ∃ x, E x ∧ f x = k
  · obtain ⟨x, hx, rfl⟩ := h
    have a : pr (fun ω => E ω ∧ f ω = f x) ≤ _ :=
      pr_mono (F := fun x' => f x' = f x ∧ g x' = g x) fun y hy => ⟨hy.2, (h1 x y hx hy.2).1 hy.1⟩
    have b : _ ≤ pr (fun ω => F ω ∧ f ω = f x) :=
      pr_mono (E := fun x' => f x' = f x ∧ ¬ g x' = g x) fun y hy => ⟨(h1 x y hx hy.1).2 hy.2, hy.1⟩
    have c := pr_split (fun x' => f x' = f x) fun x' => g x' = g x
    nlinarith [h2 x hx]
  · have : pr (fun ω => E ω ∧ f ω = k) = 0 := by simp [pr, not_exists.1 h]
    rw [this, mul_zero]; exact pr_nonneg _
theorem pr_upd {B ι X : Type} [Fintype B] [Fintype ι] [Fintype X] [Nonempty X] (i : ι) (E : B × (ι → X) → Prop) :
    pr E = 𝔼 ω : B × (ι → X), pr fun x => E (ω.1, Function.update ω.2 i x) := by
  rw [← pr_fst (Ω' := X), ← pr_inj (fun ω : (B × (ι → X)) × X =>
    ((ω.1.1, Function.update ω.1.2 i ω.2), ω.1.2 i)) (Function.Involutive.injective fun ω => by simp), pr_prod]
namespace Setup
variable {t : Ty} {Tw Γ Sig C : Type} (Z : Setup t Tw Γ Sig C)
/-- The edge address under a start or FORS secret. -/
noncomputable def eadr (W : t.Ad → t.Val) (s : t.Sec) : t.Ad :=
  if Z.A.isF s then Z.A.leaf s else Z.X.cadr s (Z.a W s)
def edgeAt (l : Trc t) (op : t.Sec → Prop) (p : t.P) (W : t.Ad → t.Val) (x : t.Sec × t.Val) : Prop :=
  ¬ op x.1 ∧ Z.A.hid (Z.V W) (.inr x.1) ∧ (Z.eadr W x.1, [x.2]) ∈ l ∧ Z.th p (Z.eadr W x.1) [x.2] = W (Z.eadr W x.1)
noncomputable def pickE (l : Trc t) (op : t.Sec → Prop) (p : t.P) (W : t.Ad → t.Val) :=
  pick (l.filterMap fun e => match Z.X.ch e.1, Z.A.kids e.1, e.2 with
    | some c, _, [z] => some (c.1, z)
    | none, [.inr s], [z] => some (s, z)
    | _, _, _ => none) (Z.edgeAt l op p W)
theorem ch_leaf {s} (h : Z.A.isF s) : Z.X.ch (Z.A.leaf s) = none := by
  cases e : Z.X.ch (Z.A.leaf s) with
  | none => rfl
  | some x =>
    have := Z.X.kids_ch _ x.1 x.2 e
    rw [Z.A.leaf_kids _ h] at this
    split_ifs at this <;> simp at this
    exact absurd (this ▸ h) ((Z.X.ch_iff _ x.1 x.2).1 e).1
theorem eadr_cases {W s} (h : Z.A.hid (Z.V W) (.inr s)) : (Z.A.isF s ∧ Z.eadr W s = Z.A.leaf s) ∨
    (¬ Z.A.isF s ∧ Z.a W s < Z.X.w ∧ Z.eadr W s = Z.X.cadr s (Z.a W s)) := by
  by_cases g : Z.A.isF s
  · exact .inl ⟨g, if_pos g⟩
  · exact .inr ⟨g, ((Z.X.hid_inr _ _).1 h).resolve_left g, if_neg g⟩
theorem pickE_some {l op p W} (h : ∃ x, Z.edgeAt l op p W x) : ∃ x, Z.pickE l op p W = some x :=
  pick_some (h.imp fun x g => ⟨List.mem_filterMap.2 ⟨_, g.2.2.1, by
    rcases Z.eadr_cases g.2.1 with ⟨a, b⟩ | ⟨a, c, b⟩
    · simp [b, Z.ch_leaf a, Z.A.leaf_kids _ a]
    · simp [b, Z.ch_cadr a c]⟩, g⟩)
theorem eadr_pub {W s} (h : Z.A.hid (Z.V W) (.inr s)) : ¬ Z.A.hid (Z.V W) (.inl (Z.eadr W s)) ∧
    ∃ c ∈ Z.A.kids (Z.eadr W s), Z.A.hid (Z.V W) c := by
  rw [Z.X.hid_inl]
  rcases Z.eadr_cases h with ⟨a, b⟩ | ⟨a, c, b⟩
  · simp [b, Z.ch_leaf a, Z.A.leaf_kids _ a, h]
  · rw [b, Z.X.kids_ch _ _ _ (Z.ch_cadr a c), Z.ch_cadr a c]
    refine ⟨by rintro ⟨_, _, e, g⟩; cases e; exact lt_irrefl _ g, _, List.mem_singleton_self _, ?_⟩
    split_ifs with g
    · exact (Z.X.hid_inl _ _).2 ⟨_, _, Z.ch_cadr a g, Nat.lt_succ_self _⟩
    · exact h
theorem eadr_congr {W W' s} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T)
    (h : Z.A.hid (Z.V W) (.inr s)) : Z.eadr W' s = Z.eadr W s := by
  rcases Z.eadr_cases h with ⟨a, b⟩ | ⟨a, c, b⟩
  · simp only [eadr, if_pos a]
  · unfold eadr
    rw [Z.a_dep (W := W') (W' := W) (Z.ch_cadr a c) fun T x _ => hW T (by simp [Z.X.hid_inl, x])]
theorem edgeAt_congr (l op p) {W W'} (hW : ∀ T, ¬ Z.A.hid (Z.V W) (.inl T) → W' T = W T) :
    Z.edgeAt l op p W' = Z.edgeAt l op p W := by
  funext x; unfold edgeAt; rw [Z.hid_V hW]
  refine propext (and_congr_right fun _ => and_congr_right fun g => ?_)
  rw [Z.eadr_congr hW g, hW _ (Z.eadr_pub g).1]

variable {D Raw : Type} (G : Z.Play D) (ms : t.Sec → Raw → t.Val)
def EEq (d : D) (p : t.P) (S : t.Sec → t.Val) : Prop :=
  ∃ x, Z.pickE (G.tf d p (Z.tb p S) S) (G.op d p (Z.tb p S) S) p (Z.tb p S) = some x ∧
    [x.2] = Z.msg (Z.tb p S) S (Z.eadr (Z.tb p S) x.1)
def ENe (d : D) (p : t.P) (S : t.Sec → t.Val) : Prop :=
  ∃ x, Z.pickE (G.tf d p (Z.tb p S) S) (G.op d p (Z.tb p S) S) p (Z.tb p S) = some x ∧
    [x.2] ≠ Z.msg (Z.tb p S) S (Z.eadr (Z.tb p S) x.1)
/-- Secrets are cut from uniform words, to a width that may depend on the secret. -/
def sec (r : t.Sec → Raw) : t.Sec → t.Val := fun s => ms s (r s)
end Setup
end HashSigs.MarkingChances
