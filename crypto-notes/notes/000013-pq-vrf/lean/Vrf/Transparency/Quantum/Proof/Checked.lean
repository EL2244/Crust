import Vrf.Transparency.Proof.Honest
import Vrf.Transparency.Quantum.Statement.Privacy
/-! # The requests of an orderly front hold witnesses, for any oracles of the proofs (after `Proof/Honest.lean`) -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Function Labelling
variable {G X U Y Key Pub Z P K S α β τ : Type} {R : G → Type} {V : Z → Type} {N : ℕ}
  (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K) (a : Plan N) (lo lo' : Low V S (Key × Key) P τ)
variable (E : Env G R) (νX : X → PMF U) (ν : Env Z V)
/-- The table of inputs. -/
def inputs (e : (Post.world E νX ν).σ) : X → Option U := e.1.2
theorem inputs_call {x : X} {e r} (h : r ∈ ((Post.world E νX ν).answer (.inl (.inr x)) e).support) :
    inputs E νX ν r.2 = update (inputs E νX ν e) x (some r.1) ∧ ∀ v, inputs E νX ν e x = some v → r.1 = v := by
  obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨r, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
  exact mem_ro νX h₂
theorem inputs_grows (p : World (Pubs R X U) V α) (e) : ∀ r ∈ (lawWith (Post.world E νX ν).answer p e).support,
    ∀ x u, inputs E νX ν e x = some u → inputs E νX ν r.2 x = some u := by
  refine lawWith_inv (Inv := fun e' => ∀ x u, inputs E νX ν e x = some u → inputs E νX ν e' x = some u) (fun c s i r h x u t => ?_) p
    fun _ _ => id
  rcases c with (g | y) | z
  · obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨r, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    exact i x u t
  · rw [(inputs_call E νX ν h).1]
    by_cases e : x = y
    · subst e; simp [(inputs_call E νX ν h).2 u (i x u t)]
    · simpa [e] using i x u t
  · obtain ⟨r, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact i x u t
theorem inputs_start {e} (h : e ∈ (Post.world E νX ν).start.support) : inputs E νX ν e = fun _ => none := by
  obtain ⟨r, h₁, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨s, -, h₂⟩ := (PMF.mem_support_bind_iff ..).1 h₁
  obtain ⟨r, h₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
  exact (PMF.mem_support_pure_iff ..).1 h₃
theorem inputs_possible (p : World (Pubs R X U) V α) (e) (h : ∀ x v, inputs E νX ν e x = some v → v ∈ (νX x).support) :
    ∀ r ∈ (lawWith (Post.world E νX ν).answer p e).support, ∀ x v, inputs E νX ν r.2 x = some v → v ∈ (νX x).support := by
  refine lawWith_inv (Inv := fun e => ∀ x v, inputs E νX ν e x = some v → v ∈ (νX x).support) (fun c s i r h => ?_) p h
  rcases c with (g | y) | z <;> obtain ⟨r, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  · obtain ⟨r, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    exact i
  · obtain ⟨r, h₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    replace h₂ : r ∈ (ro νX y (inputs E νX ν s)).support := h₂
    show ∀ x v, r.2 x = some v → _
    cases e : inputs E νX ν s y
    · rw [ro_none _ e] at h₂
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
      intro x w hx
      by_cases n : x = y
      · subst n; simp at hx; exact hx ▸ hv
      · exact i x w (by simpa [n] using hx)
    · rw [ro_some _ e] at h₂
      cases (PMF.mem_support_pure_iff ..).1 h₂; exact i
  · exact i

/-- Whether requests without a witness are refused makes no difference. -/
theorem checked (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u) (ha : Plan.Real a) (e₁ : lo.hash = lo'.hash) (e₂ : ∀ σ w t, Transparency.Sound rel σ w → lo.prove σ w t = lo'.prove σ w t)
    {F : Front R X U Y Key Pub V P S N α} {Po} (hF : Orderly L rel pubs sup Po F) (t : τ) :
    (Post.world E νX ν).law (L.game Γ a lo t F) = (Post.world E νX ν).law (L.game Γ a lo' t F) := by
  refine bind_congr_support _ fun e he => congrArg _ ?_
  rw [game, game, lawWith_serve, lawWith_serve]
  refine congrArg _ (Order.Keeps.law_eq (Inv := fun m (u : (Held X Y Key Pub N × Γ.σ × τ) × (Post.world E νX ν).σ) =>
    L.Kept a m u.1.1 ∧ ((∀ x v, inputs E νX ν u.2 x = some v → v ∈ (νX x).support) ∧ ∀ r ∈ m.us, inputs E νX ν u.2 r.1 = some r.2) ∧ ∀ j x y, (j, x, y) ∈ m.labels → ∃ l p, m.gens j = some (l, p) ∧
      (¬ a.ideal j l → ∀ k, u.1.1.keys j = some k → ∃ v, inputs E νX ν u.2 x = some v ∧ L.label k.1 k.2 v = y))
    (fun c m u ok i => ?_) (fun c m u ok i r hr => ?_) hF ⟨L.kept_empty a, ⟨by simp [inputs_start E νX ν he], nofun⟩, nofun⟩)
  · suffices L.uni Γ a lo c u.1 = L.uni Γ a lo' c u.1 by rw [this]
    rcases c with ((c | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩) <;> simp only [uni, e₁]
    cases w : a.who j j' l <;> simp only [proveOf, e₁]
    obtain ⟨l₀, p, p', g, g', ea, ho, -⟩ := ok
    obtain ⟨n, n'⟩ := ha j j' l l₀ w fun e => ea e _ _ _ g
    obtain ⟨k, hk, o⟩ := i.1.real _ _ _ g n
    obtain ⟨k', hk', o'⟩ := i.1.real _ _ _ g' n'
    have fair {j l p k} (g : m.gens j = some (l, p)) (n : ¬ a.ideal j l) (hk : u.1.1.keys j = some (k, p)) x y
        (h : (j, x, y) ∈ m.labels) : ∃ v, inputs E νX ν u.2 x = some v ∧ L.label k p v = y := by
      obtain ⟨l, p, g', h⟩ := i.2.2 j x y h
      cases g.symm.trans g'; exact h n _ hk
    rw [e₂ σ _ _ ⟨(k, k'), by simp [Held.wit, hk, hk'], ho _ k k' (fun x v h => hs x v (i.2.1.1 x v h)) i.2.1.2
      ⟨o.1, o.2, fair g n hk⟩ ⟨o'.1, o'.2, fair g' n' hk'⟩ ?_⟩]
    rintro rfl; cases hk.symm.trans hk'; rfl
  · obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    replace hr := hr'
    have k := lawWith_leaves (L.uni_kept Γ a lo c m u.1 ok i.1) _ r hr
    have gr := inputs_grows E νX ν _ _ r hr
    have old j x y (h : (j, x, y) ∈ m.labels) : ∃ l p, (Rec.next c m r.1.1).gens j = some (l, p) ∧
        (¬ a.ideal j l → ∀ k, r.1.2.1.keys j = some k → ∃ v, inputs E νX ν r.2 x = some v ∧ L.label k.1 k.2 v = y) := by
      obtain ⟨l, p, g, h⟩ := i.2.2 j x y h
      have := k.2.1 j (by simp [g])
      refine ⟨l, p, this.2.trans g, fun n k hk => ?_⟩
      obtain ⟨v, hv, e⟩ := h n k (this.1.symm.trans hk)
      exact ⟨v, gr _ _ hv, e⟩
    have old' : ∀ x ∈ m.us, inputs E νX ν r.2 x.1 = some x.2 := fun x hx => gr _ _ (i.2.1.2 x hx)
    have pos := inputs_possible E νX ν _ _ i.2.1.1 r hr
    refine ⟨k.1, ?_⟩
    rcases c with (((c | x) | z) | ⟨j, l⟩ | ⟨j, l, x⟩ | j | ⟨σ, j, j', l⟩)
    case pass.inl.inr =>
      refine ⟨⟨pos, List.forall_mem_cons.2 ⟨?_, old'⟩⟩, old⟩
      obtain ⟨r, h₁, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at h₁
      simp [(inputs_call E νX ν h₁).1]
    case label =>
      refine ⟨⟨pos, old'⟩, fun j₁ x₁ y₁ h => (List.mem_cons.1 h).elim (fun e => ?_) (old _ _ _)⟩
      cases e
      obtain ⟨p, g⟩ := ok
      refine ⟨l, p, g, fun n k₁ hk => ?_⟩
      rw [(k.2.1 j (by simp [g])).1] at hk
      simp only [uni, labelOf, if_neg n, hk, key_some, left_pure, pure_bind, left_map, left_call, Functor.map_map] at hr
      obtain ⟨r, h₁, rfl⟩ := mem_lawWith_map.1 hr
      rw [lawWith_call] at h₁
      exact ⟨r.1, by simp [(inputs_call E νX ν h₁).1], rfl⟩
    all_goals exact ⟨⟨pos, old'⟩, old⟩
end Vrf.Transparency.Post
