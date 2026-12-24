import Vrf.Transparency.Proof.Plan
/-! # The requests of an orderly front hold witnesses -/
noncomputable section
namespace Vrf.Transparency.Labelling
open Classical Common Vrf.Nizk Vrf.Core Function
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K) (a : Plan N) (lo lo' : Low V S (Key × Key) P τ)

/-- The keys in hand agree with the record. -/
structure Kept (m : Rec X U Y Pub N) (s : Held X Y Key Pub N) : Prop where
  new : ∀ j, m.gens j = none → s.keys j = none ∧ s.fakes j = none ∧ s.tables j = []
  ideal : ∀ j l p, m.gens j = some (l, p) → a.ideal j l → s.fakes j = some p
  real : ∀ j l p, m.gens j = some (l, p) → ¬ a.ideal j l → ∃ k, s.keys j = some (k, p) ∧ L.opens p k ∧ L.fits j p
  mark : ∀ j l p, m.gens j = some (l, p) → a.mark j l → p ∈ s.marked
theorem kept_empty : L.Kept a (Rec.empty : Rec X U Y Pub N) Held.empty :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, nofun, nofun, nofun⟩
variable {L a} in
theorem Kept.congr {m m' : Rec X U Y Pub N} {s : Held X Y Key Pub N} (h : L.Kept a m s) (e : m'.gens = m.gens) : L.Kept a m' s :=
  ⟨e ▸ h.new, e ▸ h.ideal, e ▸ h.real, e ▸ h.mark⟩
theorem gens_update {g : Fin N → Option (Bool × Pub)} {i j : Fin N} {v w : Bool × Pub} (e : update g j (some v) i = some w) :
    i = j ∧ v = w ∨ i ≠ j ∧ g i = some w := by
  by_cases h : i = j
  · subst h; exact .inl ⟨rfl, by simpa using e⟩
  · exact .inr ⟨h, by simpa [h] using e⟩
theorem gens_none {g : Fin N → Option (Bool × Pub)} {i j : Fin N} {v : Bool × Pub} (e : update g j (some v) i = none) :
    i ≠ j ∧ g i = none := by
  have h : i ≠ j := by rintro rfl; simp at e
  exact ⟨h, by simpa [h] using e⟩
theorem pubOf_kept {m : Rec X U Y Pub N} {s : Held X Y Key Pub N} {j : Fin N} (late : Bool) (h0 : m.gens j = none) (h : L.Kept a m s) :
    Leaves (fun r => L.Kept a { m with gens := update m.gens j (some (late, r.1)) } r.2 ∧ (∀ i ≠ j, r.2.keys i = s.keys i) ∧
      s.marked ⊆ r.2.marked) (L.pubOf a j late s) := by
  have sub (s' : Held X Y Key Pub N) c p (e : s'.marked = s.marked := by rfl) : s.marked ⊆ (s'.note c p).marked := by
    rw [Held.note_marked, e]; split <;> simp
  have mem (s : Held X Y Key Pub N) {c : Prop} p (h : c) : p ∈ (s.note c p).marked := by simp [Held.note_marked, h]
  rw [pubOf]; split <;> rename_i c <;> rw [leaves_map_iff]
  · refine leaves_mono (Hop.leaves_true _) fun p _ => ⟨⟨fun i e => ?_, fun i l q e d => ?_, fun i l q e d => ?_, fun i l q e d => ?_⟩,
      by simp, sub _ _ _⟩
    · simpa [(gens_none e).1] using h.new i (gens_none e).2
    all_goals rcases gens_update e with ⟨rfl, e⟩ | ⟨n, e⟩
    · cases e; simp
    · simpa [n] using h.ideal i l q e d
    · cases e; exact absurd c d
    · simpa using h.real i l q e d
    · cases e; exact mem _ _ d
    · exact sub _ _ _ (by rfl) (h.mark i l q e d)
  · rw [(h.new j h0).1]
    refine leaves_mono (L.honest j) fun p o => ⟨⟨fun i e => ?_, fun i l q e d => ?_, fun i l q e d => ?_, fun i l q e d => ?_⟩,
      fun i n => by simp [n], sub _ _ _⟩
    · simpa [(gens_none e).1] using h.new i (gens_none e).2
    all_goals rcases gens_update e with ⟨rfl, e⟩ | ⟨n, e⟩
    · cases e; exact absurd d c
    · simpa [n] using h.ideal i l q e d
    · cases e; exact ⟨p.1, by simp, o⟩
    · simpa [n] using h.real i l q e d
    · cases e; exact mem _ _ d
    · exact sub _ _ _ (by rfl) (h.mark i l q e d)
theorem labelOf_leaves (j : Fin N) (late : Bool) (x : X) (s : Held X Y Key Pub N) :
    Leaves (fun r => r.2.keys = s.keys ∧ r.2.fakes = s.fakes ∧ r.2.marked = s.marked ∧ ∀ i ≠ j, r.2.tables i = s.tables i)
      (L.labelOf a j late x s) := by
  rw [labelOf]; split
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => ⟨rfl, rfl, rfl, fun i n => by simp [n]⟩
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
/-- One call keeps the agreement, the keys of the generations that have begun, and the marks. -/
theorem uni_kept (c : Back ((G ⊕ X) ⊕ Z) X S N) (m : Rec X U Y Pub N) (u : Held X Y Key Pub N × Γ.σ × τ) (ok : Rec.ok L rel pubs sup c m)
    (h : L.Kept a m u.1) : Leaves (fun r => L.Kept a (Rec.next c m r.1) r.2.1 ∧
      (∀ i, m.gens i ≠ none → r.2.1.keys i = u.1.keys i ∧ (Rec.next c m r.1).gens i = m.gens i) ∧ u.1.marked ⊆ r.2.1.marked)
      (L.uni Γ a lo c u) := by
  rcases c with (((c | c) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [uni]
  iterate 3 exact Hop.leaves_map _ fun _ => ⟨h.congr rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  · refine leaves_map_iff.2 (leaves_left (leaves_left (leaves_mono (L.pubOf_kept a l ok h) fun r e => ⟨e.1, fun i n => ?_, e.2.2⟩)))
    have : i ≠ j := fun e => n (e ▸ ok)
    exact ⟨e.2.1 i this, update_of_ne this ..⟩
  · refine leaves_map_iff.2 (leaves_left (leaves_mono (L.labelOf_leaves a j l x u.1) fun r e =>
      ⟨⟨fun i n => ?_, e.2.1 ▸ h.ideal, e.1 ▸ h.real, e.2.2.1 ▸ h.mark⟩, fun _ _ => ⟨congrFun e.1 _, rfl⟩, e.2.2.1 ▸ fun _ => id⟩))
    obtain ⟨p, o⟩ := ok
    rw [e.1, e.2.1, e.2.2.2 i (by rintro rfl; cases o.symm.trans n)]; exact h.new i n
  · exact ⟨h.congr rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩
  · exact Hop.leaves_map _ fun _ => ⟨h.congr rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => id⟩

variable (E : Env G R) (νX : X → PMF U) (ν : (z : Z) → PMF (V z))
/-- The table of inputs. -/
def table (e : (world E νX ν).σ) : X → Option U := e.1.2
theorem table_call {x : X} {e r} (h : r ∈ ((world E νX ν).answer (.inl (.inr x)) e).support) :
    table E νX ν r.2 = update (table E νX ν e) x (some r.1) ∧ ∀ v, table E νX ν e x = some v → r.1 = v := by
  obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨r, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
  exact mem_ro νX h₂
theorem table_grows (p : World (Pubs R X U) V α) (e) : ∀ r ∈ (lawWith (world E νX ν).answer p e).support,
    ∀ x u, table E νX ν e x = some u → table E νX ν r.2 x = some u := by
  refine lawWith_inv (Inv := fun e' => ∀ x u, table E νX ν e x = some u → table E νX ν e' x = some u) (fun c s i r h x u t => ?_) p
    fun _ _ => id
  rcases c with (g | y) | z
  · obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨r, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    exact i x u t
  · rw [(table_call E νX ν h).1]
    by_cases e : x = y
    · subst e; simp [(table_call E νX ν h).2 u (i x u t)]
    · simpa [e] using i x u t
  · obtain ⟨r, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact i x u t
theorem table_start {e} (h : e ∈ (world E νX ν).start.support) : table E νX ν e = fun _ => none := by
  obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨s, -, h₂⟩ := (PMF.mem_support_bind_iff ..).1 h₁
  obtain ⟨r, h₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
  exact (PMF.mem_support_pure_iff ..).1 h₃
theorem table_possible (p : World (Pubs R X U) V α) (e) (h : ∀ x v, table E νX ν e x = some v → v ∈ (νX x).support) :
    ∀ r ∈ (lawWith (world E νX ν).answer p e).support, ∀ x v, table E νX ν r.2 x = some v → v ∈ (νX x).support := by
  refine lawWith_inv (Inv := fun e => ∀ x v, table E νX ν e x = some v → v ∈ (νX x).support) (fun c s i r h => ?_) p h
  rcases c with (g | y) | z <;> obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  · obtain ⟨r, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    exact i
  · obtain ⟨r, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    replace h₂ : r ∈ (ro νX y (table E νX ν s)).support := h₂
    show ∀ x v, r.2 x = some v → _
    cases e : table E νX ν s y
    · rw [ro_none _ e] at h₂
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
      intro x w hx
      by_cases n : x = y
      · subst n; simp at hx; exact hx ▸ hv
      · exact i x w (by simpa [n] using hx)
    · rw [ro_some _ e] at h₂
      cases (PMF.mem_support_pure_iff ..).1 h₂; exact i
  · exact i

/-- Only real generations enter the requests that go to the layer below. -/
def Plan.Real (a : Plan N) : Prop :=
  ∀ j j' late l, a.who j j' late = .ask → (late = false → l = false) → ¬ a.ideal j l ∧ ¬ a.ideal j' late
/-- Whether requests without a witness are refused makes no difference. -/
theorem game_check (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u) (ha : Plan.Real a) (e₁ : lo.hash = lo'.hash) (e₂ : ∀ σ w t, Sound rel σ w → lo.prove σ w t = lo'.prove σ w t)
    {F : Front R X U Y Key Pub V P S N α} {Post} (hF : Orderly L rel pubs sup Post F) (t : τ) :
    (world E νX ν).law (L.game Γ a lo t F) = (world E νX ν).law (L.game Γ a lo' t F) := by
  refine bind_congr_support _ fun e he => congrArg _ ?_
  rw [game, game, lawWith_serve, lawWith_serve]
  refine congrArg _ (Order.Keeps.law_eq (Inv := fun m (u : (Held X Y Key Pub N × Γ.σ × τ) × (world E νX ν).σ) =>
    L.Kept a m u.1.1 ∧ ((∀ x v, table E νX ν u.2 x = some v → v ∈ (νX x).support) ∧ ∀ r ∈ m.us, table E νX ν u.2 r.1 = some r.2) ∧ ∀ j x y, (j, x, y) ∈ m.labels → ∃ l p, m.gens j = some (l, p) ∧
      (¬ a.ideal j l → ∀ k, u.1.1.keys j = some k → ∃ v, table E νX ν u.2 x = some v ∧ L.label k.1 k.2 v = y))
    (fun c m u ok i => ?_) (fun c m u ok i r hr => ?_) hF ⟨L.kept_empty a, ⟨by simp [table_start E νX ν he], nofun⟩, nofun⟩)
  · suffices L.uni Γ a lo c u.1 = L.uni Γ a lo' c u.1 by rw [this]
    rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [uni, e₁]
    cases w : a.who j j' l <;> simp only [proveOf, e₁]
    obtain ⟨l₀, p, p', g, g', ea, ho, -⟩ := ok
    obtain ⟨n, n'⟩ := ha j j' l l₀ w fun e => ea e _ _ _ g
    obtain ⟨k, hk, o⟩ := i.1.real _ _ _ g n
    obtain ⟨k', hk', o'⟩ := i.1.real _ _ _ g' n'
    have fair {j l p k} (g : m.gens j = some (l, p)) (n : ¬ a.ideal j l) (hk : u.1.1.keys j = some (k, p)) x y
        (h : (j, x, y) ∈ m.labels) : ∃ v, table E νX ν u.2 x = some v ∧ L.label k p v = y := by
      obtain ⟨l, p, g', h⟩ := i.2.2 j x y h
      cases g.symm.trans g'; exact h n _ hk
    rw [e₂ σ _ _ ⟨(k, k'), by simp [Held.wit, hk, hk'], ho _ k k' (fun x v h => hs x v (i.2.1.1 x v h)) i.2.1.2
      ⟨o.1, o.2, fair g n hk⟩ ⟨o'.1, o'.2, fair g' n' hk'⟩ ?_⟩]
    rintro rfl; cases hk.symm.trans hk'; rfl
  · obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    replace hr := hr'
    have k := lawWith_leaves (L.uni_kept Γ a lo c m u.1 ok i.1) _ r hr
    have gr := table_grows E νX ν _ _ r hr
    have old j x y (h : (j, x, y) ∈ m.labels) : ∃ l p, (Rec.next c m r.1.1).gens j = some (l, p) ∧
        (¬ a.ideal j l → ∀ k, r.1.2.1.keys j = some k → ∃ v, table E νX ν r.2 x = some v ∧ L.label k.1 k.2 v = y) := by
      obtain ⟨l, p, g, h⟩ := i.2.2 j x y h
      have := k.2.1 j (by simp [g])
      refine ⟨l, p, this.2.trans g, fun n k hk => ?_⟩
      obtain ⟨v, hv, e⟩ := h n k (this.1.symm.trans hk)
      exact ⟨v, gr _ _ hv, e⟩
    have old' : ∀ x ∈ m.us, table E νX ν r.2 x.1 = some x.2 := fun x hx => gr _ _ (i.2.1.2 x hx)
    have pos := table_possible E νX ν _ _ i.2.1.1 r hr
    refine ⟨k.1, ?_⟩
    rcases c with (((c | x) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
    case pass.inl.inr =>
      refine ⟨⟨pos, List.forall_mem_cons.2 ⟨?_, old'⟩⟩, old⟩
      obtain ⟨r, h₁, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at h₁
      simp [(table_call E νX ν h₁).1]
    case label =>
      refine ⟨⟨pos, old'⟩, fun j₁ x₁ y₁ h => (List.mem_cons.1 h).elim (fun e => ?_) (old _ _ _)⟩
      cases e
      obtain ⟨p, g⟩ := ok
      refine ⟨l, p, g, fun n k₁ hk => ?_⟩
      rw [(k.2.1 j (by simp [g])).1] at hk
      simp only [uni, labelOf, if_neg n, hk, key_some, left_pure, pure_bind, left_map, left_call, Functor.map_map] at hr
      obtain ⟨r, h₁, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at h₁
      exact ⟨r.1, by simp [(table_call E νX ν h₁).1], rfl⟩
    all_goals exact ⟨⟨pos, old'⟩, old⟩
end Vrf.Transparency.Labelling
