import NoAdvice.Tools.Masks
import NoAdvice.PublicKeys.Garbling
import ThreeXors.IndependentFactors.ShallowCircuit.DecryptingGarbledRows

/-! # Garbling with a weak pseudorandom function

The pads of a key are values of the weak function, so its evaluation points (the *helpers*) are published with the
garbled rows. The rows that are not active look uniform even beside the helpers. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif
open Pke.Garble (UNet)

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {K M β : α → Type} [∀ a, Coded (K a)] [∀ a, Finite (K a)]
  [∀ a, Nonempty (K a)] [∀ a, Coded (M a)] [∀ a, Finite (M a)] [∀ a, AddCommGroup (M a)] [∀ a, Coded (β a)]

/-- Every post is a message plus a pad F of its owner, and the message depends only on keys of smaller rank. If the pads
of a key look uniform beside its helper G, then all the posts look uniform beside all the helpers. This is the first
part of Proposition 17.2 of the paper. -/
theorem secure_helped_posts {ι Post : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, Coded (Post a)]
    [∀ a, Fintype (Post a)] (G : ∀ a, ι a → K a → β a) (F : ∀ a, ι a → K a → Post a → M a) (rk : ∀ a, ι a → ℕ)
    (own : ∀ a, Post a → ι a) (g : ∀ a, (ι a → K a) → Post a → M a)
    (h : Secure (ext e ι) (fun i => law fun k => (G i.1 i.2 k, F i.1 i.2 k))
      fun i => law fun p : K i.1 × (Post i.1 → M i.1) => (G i.1 i.2 p.1, p.2))
    (dep : ∀ a p k k', (∀ j, rk a j < rk a (own a p) → k j = k' j) → g a k p = g a k' p)
    (hι : Unif.Listed e ι) (hK : Coins e K) (hM : Coins e M) (add : PAdd e M) (hown : PTime e own)
    (hrk : PTime (ext e ι) fun i => rk i.1 i.2)
    (hG : PTime (ext (ext e ι) fun i => K i.1) fun k => G k.1.1 k.1.2 k.2 := by ptime)
    (hF : PTime (ext (ext e ι) fun i => K i.1) fun k => F k.1.1 k.1.2 k.2 := by ptime)
    (hg : PTime (ext e fun a => ι a → K a) fun k => g k.1 k.2 := by ptime) :
    Secure e (fun a => law fun k : ι a → K a =>
        (fun i => G a i (k i), fun p => g a k p + F a (own a p) (k (own a p)) p))
      fun a => law fun p : (ι a → K a) × (Post a → M a) => (fun i => G a i (p.1 i), p.2) := by
  classical
  have := hown.listed
  -- The keys are replaced in the order of rank, each with the posts that it owns.
  have all := secure_in_order (e := e) rk
    (fun a k i (c : K a) => (G a i c, fun p => if own a p = i then g a k p + F a i c p else 0))
    (fun a i (c : K a × (Post a → M a)) => (G a i c.1, fun p => if own a p = i then c.2 p else 0))
    (fun a i k k' same => funext fun c => Prod.ext rfl (funext fun p =>
      if_ctx_congr .rfl (fun eq => by rw [dep a p k k' (eq ▸ same)]) fun _ => rfl))
    ((Secure.map (e := ext (ext e ι) fun i => ι i.1 → K i.1) h.weaken
      fun k y => (y.1, fun p => if own k.1.1 p = k.1.2 then g k.1.1 k.2 p + y.2 p else 0)).congr (fun _ => rfl)
      fun k => (law_comp_snd (fun _ => law_add_left (g k.1.1 k.2)) _).symm)
    hι hrk hK.weaken (by ptime) (by ptime) (by ptime)
  refine (all.map fun a y => (fun i => (y i).1, fun p => (y (own a p)).2 p)).congr (fun a => law_congr fun k => by simp)
    fun a => ?_
  have mine : (law fun (u : ι a → Post a → M a) p => u (own a p) p) = unif _ :=
    (law_equiv (Equiv.curry ..) _).symm.trans
      (law_restrict (e := fun p => (own a p, p)) fun _ _ h => congrArg Prod.snd h)
  exact ((law_comp_snd (fun _ => mine) _).symm.trans (law_equiv (Equiv.arrowProdEquivProdArrow ..) _).symm).trans
    (law_congr fun k => by simp [Equiv.arrowProdEquivProdArrow])

variable {R I Γ O : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (Γ a)]
  [∀ a, Fintype (Γ a)] [∀ a, DecidableEq (Γ a)] [∀ a, Coded (O a)] {N : ∀ a, Net (R a) (I a) (Γ a) (O a)}

/-- The nodes have the values ν and the active keys κ, and the active row of the gate w encrypts `live w`. Then all the
other rows look uniform, even beside the helpers of all keys. -/
theorem secure_inactive_rows {f : ∀ a, (R a → F2) → (I a → F2) → O a → F2} (computes : ∀ a, (N a).Computes (f a))
    (H : ∀ a, K a → Row (Γ a) × F2 → β a) (pad : ∀ a, K a → Row (Γ a) × F2 → M a) (ν : ∀ a, I a ⊕ Γ a → F2)
    (κ : ∀ a, I a ⊕ Γ a → K a) (msg : ∀ a, (F2 → K a) → Row (Γ a) → M a) (live : ∀ a, Γ a → M a)
    (h : Secure e (fun a => law fun k => (H a k, pad a k))
      fun a => law fun p : K a × (Row (Γ a) × F2 → M a) => (H a p.1, p.2))
    (active : ∀ a k w, k (ν a (.inr w)) = κ a (.inr w) → msg a k (activeRow (N a) (ν a) w) = live a w)
    (hmsg : PTime (ext e fun a => F2 → K a) fun k => msg k.1 k.2) (hν : PTime e ν) (hκ : PTime e κ)
    (hN : UNet e N := by ptime) (hI : Unif.Listed e I := by ptime) (hK : Coins e K := by ptime)
    (hM : Coins e M := by ptime) (add : PAdd e M := by ptime) (hH : PTime (ext e K) fun k => H k.1 k.2 := by ptime)
    (hpad : PTime (ext e K) fun k => pad k.1 k.2 := by ptime) (hlive : PTime e live := by ptime) :
    Secure e (fun a => law fun k => (WeakPrfs.helpers (N a) (H a) (plant₂ (κ a) (ν a) k),
        masked (N a) (pad a) (plant₂ (κ a) (ν a) k) fun τ => msg a (plant₂ (κ a) (ν a) k (.inr τ.1)) τ))
      fun a => law fun p : (I a ⊕ Γ a → F2 → K a) × (Row (Γ a) → M a) =>
        (WeakPrfs.helpers (N a) (H a) (plant₂ (κ a) (ν a) p.1), fun τ => if τ = activeRow (N a) (ν a) τ.1 then
          masked (N a) (pad a) (fun v _ => κ a v) (fun τ => live a τ.1) τ else p.2 τ) := by
  classical
  have hΓ := hlive.listed
  obtain ⟨rk, hrk, order⟩ := Garbling.exists_order computes hN hI hΓ
  obtain ⟨_, _, -, -⟩ := hN
  -- A row belongs to the source of larger rank among those whose key for this row is not active.
  obtain ⟨first, hfirst, iff⟩ : ∃ first : ∀ a, Row (Γ a) → Prop,
      PDec (ext e fun a => Row (Γ a)) (fun τ => first τ.1 τ.2) ∧
      ∀ a τ, first a τ ↔ τ.2.2 = ν a ((N a).right τ.1) ∨
        τ.2.1 ≠ ν a ((N a).left τ.1) ∧ rk a ((N a).right τ.1) < rk a ((N a).left τ.1) := by
    refine ⟨_, ?_, fun _ _ => Iff.rfl⟩
    ptime
  have key_congr (a k k' v b) (hk : b = ν a v ∨ k v = k' v) : plant₂ (κ a) (ν a) k v b = plant₂ (κ a) (ν a) k' v b := by
    rcases hk with hk | hk <;> simp [plant₂, hk]
  have key_idle (a k v b) (hb : b ≠ ν a v) : plant₂ (κ a) (ν a) k v b = k v (ν a v + 1) := by
    rw [F2.add_one_eq_of_ne hb, plant₂, ite_eq_right hb]
  -- A row is a post, whose message includes the pad of the source that does not own it.
  have main := secure_helped_posts (e := e) (fun a v (k : F2 → K a) => H a (k (ν a v + 1)))
    (fun a v k τ => pad a (k (ν a v + 1)) (τ, if first a τ then 0 else 1)) rk
    (fun a τ => if first a τ then (N a).left τ.1 else (N a).right τ.1)
    (fun a k τ => msg a (plant₂ (κ a) (ν a) k (.inr τ.1)) τ +
      if first a τ then pad a (plant₂ (κ a) (ν a) k ((N a).right τ.1) τ.2.2) (τ, 1)
      else pad a (plant₂ (κ a) (ν a) k ((N a).left τ.1) τ.2.1) (τ, 0))
    ((Secure.map (e := ext e fun a => I a ⊕ Γ a) h.weaken
      fun v y => (y.1, fun τ => y.2 (τ, if first v.1 τ then 0 else 1))).congr
      (fun v => law_comp (law_apply (K := fun _ : F2 => K v.1) (ν v.1 v.2 + 1))
        fun k => (H v.1 k, fun τ => pad v.1 k (τ, if first v.1 τ then 0 else 1)))
      fun v => (law_comp_fst (fun _ => law_apply (K := fun _ : F2 => K v.1) (ν v.1 v.2 + 1))
        fun p : K v.1 × (Row (Γ v.1) → M v.1) => (H v.1 p.1, p.2)).trans (law_comp_snd (fun _ =>
          law_restrict (e := fun τ => (τ, if first v.1 τ then (0 : F2) else 1))
            fun _ _ h => congrArg Prod.fst h) _).symm)
    (fun a τ k k' hk => by
      obtain ⟨ne, left, right⟩ := order a τ.1
      rw [show plant₂ (κ a) (ν a) k (.inr τ.1) = plant₂ (κ a) (ν a) k' (.inr τ.1) from
        funext fun b => key_congr a k k' _ b (.inr (hk _ (by split_ifs <;> assumption)))]
      split_ifs at hk ⊢ with hτ
      · rw [key_congr a k k' _ _ (((iff ..).1 hτ).imp_right fun lt => hk _ lt.2)]
      · rw [key_congr a k k' _ _ (or_iff_not_imp_left.2 fun hb => hk _
          ((le_of_not_gt fun lt => hτ ((iff ..).2 (.inr ⟨hb, lt⟩))).lt_of_ne ne))])
    (by ptime) (by ptime) hM add (by ptime) hrk (hg := by unfold plant₂; ptime)
  -- The reduction adds the helpers of the active keys, and the active rows.
  have helps (a) (k : I a ⊕ Γ a → F2 → K a) :
      WeakPrfs.helpers (N a) (H a) (plant₂ (κ a) (ν a) k) =
        WeakPrfs.helpers (N a) id (plant₂ (fun v => H a (κ a v)) (ν a) fun v _ => H a (k v (ν a v + 1))) := by
    funext τ
    rw [← plant₂_idle (κ a)]
    simp only [WeakPrfs.helpers, apply_plant₂ (H a), id]
  refine (main.map (fun a y => (WeakPrfs.helpers (N a) id (plant₂ (fun v => H a (κ a v)) (ν a) fun v _ => y.1 v),
    fun τ => if τ = activeRow (N a) (ν a) τ.1 then masked (N a) (pad a) (fun v _ => κ a v) (fun τ => live a τ.1) τ
      else y.2 τ)) (by unfold WeakPrfs.helpers plant₂ activeRow masked id; ptime)).congr
    (fun a => law_congr fun k => Prod.ext (helps a k) (funext fun τ => ?_))
    fun a => law_congr fun p => Prod.ext (helps a p.1) rfl
  dsimp only
  split_ifs with on hτ
  · have values : τ.2.1 = ν a ((N a).left τ.1) ∧ τ.2.2 = ν a ((N a).right τ.1) :=
      ⟨congrArg (·.2.1) on, congrArg (·.2.2) on⟩
    simp only [masked, ← active a (plant₂ (κ a) (ν a) k (.inr τ.1)) τ.1 (ite_eq_left rfl), ← on]
    simp only [plant₂, values, ite_true]
  · rw [← key_idle a k _ _ (((iff ..).1 hτ).elim (fun hb ha => on (Prod.ext rfl (Prod.ext ha hb))) And.left), masked,
      add_right_comm]
  · rw [← key_idle a k _ _ fun hb => hτ ((iff ..).2 (.inl hb)), masked]

end NoAdvice
