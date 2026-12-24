import CollisionNP.Tickets

/-!
# Certified samplers (Definition 8.1)

For one step of a run Merlin sends a token and a proof, and only the token enters the lottery. The relation `V a b v` says
that some proof gives the token `a` the answer `b` and a weight of at least `v`.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

/-- **Definition 8.1.** `V` is a certified sampler for `D` with error `ε`. -/
structure Sampler {T B : Type} (V : T → B → ℚ → Prop) (D : Law B) (ε : ℝ) where
  /-- The good tokens, each with its answer. -/
  good : Finset (T × B)
  /-- The bad tokens, which Merlin may be able to give any answer. -/
  bad : Finset T
  weight : T → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  complete : ∀ x ∈ good, ∀ v : ℚ, v ≤ weight x.1 → V x.1 x.2 v
  sound : ∀ a b v, V a b v → v ≤ weight a ∧ ((a, b) ∈ good ∨ a ∈ bad)
  /-- (i) A good token has one answer. -/
  unique : Set.InjOn Prod.fst (good : Set (T × B))
  /-- (ii) The good tokens give no answer more weight than `D` does. -/
  dominated : ∀ φ : B → ℝ, (∀ b, 0 ≤ φ b) → ∑ x ∈ good, weight x.1 * φ x.2 ≤ D.ex φ
  /-- (iii) -/
  good_weight : 1 - ε ≤ ∑ x ∈ good, weight x.1
  /-- (iv) -/
  bad_weight : ∑ a ∈ bad, weight a ≤ ε

namespace Sampler

variable {T T' B B' : Type} {V V' : T → B → ℚ → Prop} {D : Law B} {ε : ℝ} (S : Sampler V D ε)

theorem good_weight_le_one : ∑ x ∈ S.good, S.weight x.1 ≤ 1 := by
  simpa using S.dominated (fun _ => 1) fun _ => zero_le_one

/-- A good token of positive weight has an answer that can really occur. -/
theorem mem_support {x : T × B} (good : x ∈ S.good) (pos : 0 < S.weight x.1) : x.2 ∈ D.support := by
  classical
  have nonneg (b : B) : (0 : ℝ) ≤ if b = x.2 then 1 else 0 := by split_ifs <;> norm_num
  rw [Law.mem_support_iff_pos, Law.mass_def, Law.pr_eq]
  refine lt_of_lt_of_le (by simpa using pos) (le_trans (single_le_sum (fun y _ => ?_) good) (S.dominated _ nonneg))
  exact mul_nonneg (S.weight_nonneg _) (nonneg _)

/-- By (ii) and (iii), the good tokens miss at most `ε` of any event. -/
theorem ex_sub_le {φ : B → ℝ} (le : ∀ b, φ b ≤ 1) : D.ex φ - ε ≤ ∑ x ∈ S.good, S.weight x.1 * φ x.2 := by
  have rest := S.dominated (fun b => 1 - φ b) fun b => sub_nonneg.2 (le b)
  simp only [mul_sub, mul_one, sum_sub_distrib, Law.ex_sub, Law.ex_const] at rest
  linarith [S.good_weight]

theorem card_good_le [Fintype T] : #S.good ≤ Fintype.card T :=
  card_le_card_of_injOn (t := univ) Prod.fst (fun _ _ => mem_univ _) S.unique

/-- Only the meaning of `V` matters. -/
def congr (eq : ∀ a b v, V' a b v ↔ V a b v) : Sampler V' D ε :=
  { S with
    complete := fun x hx v hv => (eq ..).2 (S.complete x hx v hv)
    sound := fun a b v h => S.sound a b v ((eq ..).1 h) }

open Classical in
/-- The tokens may be given new names `i a`, and a function `f` may be applied to the answers. -/
def map (i : T → T') (inj : Function.Injective i) (f : B → B') :
    Sampler (fun a' b' v => ∃ a b, i a = a' ∧ f b = b' ∧ V a b v) (D.map f) ε :=
  have same (a : T) : Function.extend i S.weight 0 (i a) = S.weight a := inj.extend_apply ..
  have sum (φ : T' × B' → ℝ) : ∑ y ∈ S.good.image fun x => (i x.1, f x.2), φ y = ∑ x ∈ S.good, φ (i x.1, f x.2) :=
    sum_image fun x hx y hy h => S.unique hx hy (inj (congrArg Prod.fst h))
  { good := S.good.image fun x => (i x.1, f x.2)
    bad := S.bad.image i
    weight := Function.extend i S.weight 0
    weight_nonneg := fun a' => by
      by_cases named : ∃ a, i a = a'
      · obtain ⟨a, rfl⟩ := named
        exact (S.weight_nonneg a).trans (same a).ge
      · exact (Function.extend_apply' (f := i) S.weight (0 : T' → ℝ) a' named).ge
    complete := fun y hy v hv => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact ⟨x.1, x.2, rfl, rfl, S.complete x hx v (hv.trans (same _).le)⟩
    sound := by
      rintro _ _ v ⟨a, b, rfl, rfl, h⟩
      obtain ⟨le, mem⟩ := S.sound a b v h
      exact ⟨le.trans (same a).ge, mem.imp (fun h => mem_image.2 ⟨_, h, rfl⟩) fun h => mem_image.2 ⟨_, h, rfl⟩⟩
    unique := fun x' hx' y' hy' h => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hy'
      rw [S.unique hx hy (inj h)]
    dominated := fun φ nonneg => by simpa only [sum, same, Law.ex_map] using S.dominated _ fun b => nonneg (f b)
    good_weight := by simpa only [sum, same] using S.good_weight
    bad_weight := by
      rw [sum_image fun _ _ _ _ h => inj h]
      simpa only [same] using S.bad_weight }

end Sampler

variable {α : Type} {e : α → Tree} {β γ T : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (T a)]
  {D : ∀ a, Law (β a)} {valid valid' : α → Prop} {ε : α → ℝ}

/-- There is a sampler whose proofs can be checked in polynomial time, and which is certified for `D a` whenever `valid a`
holds. Its tokens are bit strings, padded to any large enough length. -/
def HasSampler (e : α → Tree) (D : ∀ a, Law (β a)) (ε : α → ℝ) (valid : α → Prop := fun _ => True) : Prop :=
  ∃ (V : ∀ a, List F2 → β a → ℚ → Prop) (ℓ₀ : α → ℕ),
    Provable (ext e fun a => List F2 × β a × Binary ℚ) (fun x => V x.1 x.2.1 x.2.2.1 x.2.2.2.val) ∧ PBound e ℓ₀ ∧
    ∀ a, valid a → ∀ ℓ ≥ ℓ₀ a, Nonempty (Sampler (fun t : Str ℓ => V a (List.ofFn t)) (D a) (ε a))

namespace HasSampler

/-- The tokens may be any short data. -/
theorem of_tokens (V : ∀ a, T a → β a → ℚ → Prop) (short : Bounded e T) (hT : Recognized e T)
    (hV : Provable (ext e fun a => T a × β a × Binary ℚ) fun x => V x.1 x.2.1 x.2.2.1 x.2.2.2.val)
    (certified : ∀ a, valid a → Sampler (V a) (D a) (ε a)) : HasSampler e D ε valid := by
  have ⟨ℓ₀, hℓ₀, le⟩ := short
  refine ⟨fun a l b v => ∃ t, List.ofFn (pad l.length t) = l ∧ V a t b v, ℓ₀, ?_, hℓ₀, fun a h ℓ large => ?_⟩
  · refine .ex (short.pull _ ptree_ext) (hT.pull _ ptree_ext) (.and (.of_pdec (by polytime)) ?_)
    exact hV.pull (fun y : Σ x : Σ a, List F2 × β a × Binary ℚ, T x.1 => ⟨y.1.1, y.2, y.1.2.2⟩)
      (PTree.self.fst.fst.node (PTree.self.snd.node PTree.self.fst.snd.snd))
  · have fits (t : T a) : codeLength t ≤ ℓ := (codeLength_eq t).trans_le ((le a t).trans large)
    refine ⟨((certified a h).map (pad ℓ) (fun t t' => pad_injective (fits t) (fits t')) id).congr fun s b v => ?_⟩
    dsimp only
    rw [List.length_ofFn]
    simp [List.ofFn_inj]

theorem map {f : ∀ a, β a → γ a} (h : HasSampler e D ε valid) (short : Bounded e β) (hβ : Recognized e β)
    (hf : PTime (ext e β) fun x => f x.1 x.2) : HasSampler e (fun a => (D a).map (f a)) ε valid := by
  obtain ⟨V, ℓ₀, hV, hℓ₀, certified⟩ := h
  refine ⟨fun a l c v => ∃ b, f a b = c ∧ V a l b v, ℓ₀, ?_, hℓ₀, fun a h ℓ large => ?_⟩
  · refine .ex (short.pull _ ptree_ext) (hβ.pull _ ptree_ext) (.and (.of_pdec (by polytime)) ?_)
    exact hV.pull (fun y : Σ x : Σ a, List F2 × γ a × Binary ℚ, β x.1 => ⟨y.1.1, y.1.2.1, y.2, y.1.2.2.2⟩)
      (PTree.self.fst.fst.node (PTree.self.fst.snd.fst.node (PTree.self.snd.node PTree.self.fst.snd.snd.snd)))
  · obtain ⟨S⟩ := certified a h ℓ large
    exact ⟨(S.map id Function.injective_id (f a)).congr fun s c v => by simp⟩

theorem mono (h : HasSampler e D ε valid) (imp : ∀ a, valid' a → valid a) : HasSampler e D ε valid' :=
  let ⟨V, ℓ₀, hV, hℓ, certified⟩ := h
  ⟨V, ℓ₀, hV, hℓ, fun a h => certified a (imp a h)⟩

end HasSampler

end CollisionNP
