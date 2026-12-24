import Vrf.Hash.Bias.Proof.Chance
/-! What a set of plain entries opens, and the chance that a new answer or new outputs make it show a wanted list. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Function
variable {X Y Key In Lab : Type}
namespace Paths
variable (S : Paths X Y Key In) (E : X → Y → Prop) (place : Lab → Option (Key × In))
def Clash : Prop := ∃ x x' y, S.Plain x ∧ S.Plain x' ∧ x ≠ x' ∧ E x y ∧ E x' y
/-- The entries E and the digests δ open a to s. -/
def Opened (δ : S.Dg → Y) (a : Key × In) (s : S.Sec) : Prop := ∃ H T, S.Opens H a s T ∧
  (∀ x ∈ T, S.Plain x → E x (H x)) ∧ ∀ d, H (S.keyed (a, .inl d)) = δ d
def Shown (ω : Lab × (S.Dg ⊕ S.Sec) → Y) (W : List (Lab × Y) → Prop) : Prop := ∃ w, W w ∧ ∀ z ∈ w, ∃ a ∈ place z.1, ∃ s,
  S.Opened E (fun d => ω (z.1, .inl d)) a s ∧ ω (z.1, .inr s) = z.2
variable {S E place} {E' : X → Y → Prop} {γ : ℝ}
theorem Clash.mono (h : S.Clash E) (i : ∀ x y, S.Plain x → E x y → E' x y) : S.Clash E' :=
  let ⟨x, x', y, a, b, c, d, e⟩ := h; ⟨x, x', y, a, b, c, i _ _ a d, i _ _ b e⟩
theorem Shown.mono {ω W} (h : S.Shown E place ω W) (i : ∀ x y, S.Plain x → E x y → E' x y) : S.Shown E' place ω W :=
  let ⟨w, a, b⟩ := h; ⟨w, a, fun z hz => let ⟨u, c, s, ⟨H, T, o, p, d⟩, e⟩ := b z hz
    ⟨u, c, s, ⟨H, T, o, fun x hx k => i _ _ k (p x hx k), d⟩, e⟩⟩
variable [Fintype Y] [Nonempty Y]
/-- With no collision an input has one secret. -/
theorem Ok.unique (ok : S.Ok γ) (tab : ∀ x y y', E x y → E x y' → y = y') (free : ¬ S.Clash E) {δ a s s'}
    (h : S.Opened E δ a s) (h' : S.Opened E δ a s') : s = s' := by
  obtain ⟨H, T, o, p, d⟩ := h
  obtain ⟨H', T', o', p', d'⟩ := h'
  let G x := if x ∈ T then H x else H' x
  have e (x) (hx : x ∈ T) : G x = H x := if_pos hx
  have e' (x) (hx : x ∈ T') : G x = H' x := by
    by_cases k : x ∈ T
    · rw [e x k]
      rcases ok.reads _ _ _ _ o x k with c | ⟨c, rfl⟩
      · exact tab x _ _ (p x k c) (p' x hx c)
      · rw [d, d']
    · exact if_neg k
  have all (x) (hx : x ∈ T ++ T') (c : S.Plain x) : E x (G x) := by
    rcases List.mem_append.1 hx with k | k
    · rw [e x k]; exact p x k c
    · rw [e' x k]; exact p' x k c
  obtain ⟨π, o⟩ := o
  obtain ⟨π', o'⟩ := o'
  rcases ok.binds G a s T s' T' ⟨π, run_congr o e⟩ ⟨π', run_congr o' e'⟩ with k | ⟨x, hx, x', hx', c, c', n, k⟩
  · exact k
  · exact absurd ⟨x, x', _, c, c', n, all x hx c, k ▸ all x' hx' c'⟩ free
/-- Fresh digests and outputs show a wanted list no more often than a random function holds one. -/
theorem Ok.fresh [Fintype Lab] [Fintype S.Dg] [Fintype S.Sec] (ok : S.Ok γ) (tab : ∀ x y y', E x y → E x y' → y = y')
    (free : ¬ S.Clash E) (W : List (Lab × Y) → Prop) :
    mean (unif (Lab × (S.Dg ⊕ S.Sec) → Y)) (fun ω => ind (S.Shown E place ω W)) ≤ mean (unif (Lab → Y)) fun f => ind (Meets W f) := by
  obtain ⟨s₀⟩ := ok.finite.2.2
  rw [mean_split]
  refine mean_le _ fun δ _ => ?_
  let P l s := ∃ a ∈ place l, S.Opened E (fun d => δ (l, d)) a s
  let sel l : Lab × S.Sec := (l, if h : ∃ s, P l s then h.choose else s₀)
  have inj : Injective sel := fun l l' h => congrArg Prod.fst h
  refine le_of_le_of_eq ?_ (mean_comp inj _)
  refine mean_ind_mono _ fun o _ ⟨w, hw, h⟩ => ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨a, ha, s, op, hs⟩ := h z hz
  have k : ∃ s, P z.1 s := ⟨s, a, ha, op⟩
  obtain ⟨a', ha', op'⟩ := k.choose_spec
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  show o (z.1, dite ..) = _
  rw [dif_pos k, ok.unique tab free op' op]; exact hs
/-- A new plain entry matters only if its answer feeds a point or a key. -/
theorem Ok.feeds (ok : S.Ok γ) {ω W x y} (h : S.Shown (fun a b => E a b ∨ (a = x ∧ b = y)) place ω W)
    (n : ¬ S.Shown E place ω W) : (∃ x', (x' = x ∨ S.Plain x' ∧ ∃ y', E x' y') ∧ S.feeds x y (.inl x')) ∨
      ∃ l, ∃ a ∈ place l, S.feeds x y (.inr a.1) := by
  by_contra c
  obtain ⟨w, hw, h⟩ := h
  refine n ⟨w, hw, fun z hz => ?_⟩
  obtain ⟨a, ha, s, ⟨H, T, o, p, d⟩, hs⟩ := h z hz
  refine ⟨a, ha, s, ⟨H, T, o, fun u hu k => (p u hu k).resolve_right ?_, d⟩, hs⟩
  rintro ⟨rfl, rfl⟩
  rcases ok.linked _ _ _ _ o u hu k with f | ⟨x', hx', k', f⟩
  · exact c (.inr ⟨_, a, ha, f⟩)
  · exact c (.inl ⟨x', (p x' hx' k').elim (fun e => .inr ⟨k', _, e⟩) fun e => .inl e.1, f⟩)
/-- An answer meets one of the given answers or places. -/
theorem Ok.meets (ok : S.Ok γ) {ι : Type} (D : Finset ι) (v : ι → Y) (t : ι → X ⊕ Key) (x : X) :
    pr (unif Y) (fun y => S.feeds x y (.inl x) ∨ ∃ d ∈ D, y = v d ∨ S.feeds x y (t d)) ≤
      (D.card + 1) * (1 / Fintype.card Y + γ) := by
  have := pr_exists D (unif Y) (fun d y => y = v d ∨ S.feeds x y (t d)) (c := 1 / Fintype.card Y + γ) fun d _ =>
    (pr_or ..).trans (add_le_add (pr_eq_value _).le (ok.rare.2 ..))
  have h : (0 : ℝ) ≤ 1 / Fintype.card Y := by positivity
  exact (pr_or ..).trans (by linarith [ok.rare.2 x (.inl x)])
omit [Fintype Y] [Nonempty Y] in
theorem Clash.new {x y} (h : S.Clash fun a b => E a b ∨ (a = x ∧ b = y)) (n : ¬ S.Clash E) : ∃ x', S.Plain x' ∧ E x' y := by
  obtain ⟨a, b, c, p, p', d, e | ⟨rfl, rfl⟩, e' | ⟨rfl, e'⟩⟩ := h
  · exact absurd ⟨a, b, c, p, p', d, e, e'⟩ n
  · exact ⟨a, p, e' ▸ e⟩
  · exact ⟨b, p', e'⟩
  · exact absurd rfl d
/-- The name of a point under a placed label. -/
def spot (S : Paths X Y Key In) (place : Lab → Option (Key × In)) (x : X) : Option (Lab × (S.Dg ⊕ S.Sec)) :=
  if h : ∃ u : Lab × (S.Dg ⊕ S.Sec), ∃ a ∈ place u.1, x = S.keyed (a, u.2) then some h.choose else none
omit [Fintype Y] [Nonempty Y]
theorem spot_some {x u} (h : S.spot place x = some u) : ∃ a ∈ place u.1, x = S.keyed (a, u.2) := by
  unfold spot at h; split at h
  · cases h; exact Exists.choose_spec ‹∃ _, _›
  · cases h
theorem spot_keyed (inj : ∀ l l' u, u ∈ place l → u ∈ place l' → l = l') {l a} (ha : a ∈ place l) (t) :
    S.spot place (S.keyed (a, t)) = some (l, t) := by
  have h : ∃ u : Lab × (S.Dg ⊕ S.Sec), ∃ b ∈ place u.1, S.keyed (a, t) = S.keyed (b, u.2) := ⟨(l, t), a, ha, rfl⟩
  rw [spot, dif_pos h]
  obtain ⟨b, hb, e⟩ := h.choose_spec
  obtain ⟨rfl, e⟩ := Prod.ext_iff.1 (S.keyed.injective e)
  exact congrArg some (Prod.ext (inj _ _ _ hb ha) e.symm)
theorem spot_plain {x} (h : S.Plain x) : S.spot place x = none :=
  dif_neg fun ⟨_, _, _, e⟩ => h ⟨_, e.symm⟩
/-- What a checked run shows is shown by its plain entries. -/
theorem shown_of {H : X → Y} {T : List X} {L : List (Lab × Y)} {ω W} (b : ∀ z ∈ L, ∃ a ∈ place z.1, S.Backs H T a z.2)
    (p : ∀ x ∈ T, S.Plain x → E x (H x)) (k : ∀ l, ∀ a ∈ place l, ∀ t, H (S.keyed (a, t)) = ω (l, t)) (h : Holds W L) :
    S.Shown E place ω W :=
  let ⟨w, hw, i⟩ := h; ⟨w, hw, fun z hz => let ⟨a, ha, s, T', _, e, o, c⟩ := b z (i hz)
    ⟨a, ha, s, ⟨H, T', o, fun x hx u => p x (c x hx u) u, fun _ => k _ a ha _⟩, (k _ a ha _).symm.trans e⟩⟩
end Paths
end Vrf.Hash.Bias
