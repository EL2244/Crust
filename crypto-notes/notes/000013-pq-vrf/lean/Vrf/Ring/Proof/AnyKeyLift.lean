import Vrf.Ring.Proof.TrialBase
/-! # Exact couplings, and hosts of programs as hosts on distributions -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
variable {Q Q' α β γ δ σ τ υ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Every test of `p` is at most the mean under `q` of any test that dominates it along `Rel`. -/
def Lift (Rel : α → β → Prop) (p : PMF α) (q : PMF β) : Prop :=
  ∀ F F', (∀ a b, Rel a b → F a ≤ F' b) → mean p F ≤ mean q F'
namespace Lift
variable {Rel : α → β → Prop} {Rel' : γ → δ → Prop} {p : PMF α} {q : PMF β}
theorem mono {Rel₂ : α → β → Prop} (c : Lift Rel p q) (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b → Rel₂ a b) :
    Lift Rel₂ p q := fun F F' i => by
  have := c (fun a => if a ∈ p.support then F a else 0) (fun b => if b ∈ q.support then F' b else ⊤) fun a b r => by
    split_ifs with ha hb
    exacts [i a b (h a ha b hb r), le_top, zero_le, zero_le]
  rwa [mean_congr p (g' := F) fun a ha => if_pos ha, mean_congr q (g' := F') fun b hb => if_pos hb] at this
theorem of_supports (h : ∀ a ∈ p.support, ∀ b ∈ q.support, Rel a b) : Lift Rel p q := fun _ _ i =>
  mean_le _ fun a ha => le_mean _ fun b hb => i a b (h a ha b hb)
theorem pure {a : α} {b : β} (h : Rel a b) : Lift Rel (.pure a) (.pure b) :=
  of_supports fun _ ha _ hb => by cases (PMF.mem_support_pure_iff ..).1 ha; cases (PMF.mem_support_pure_iff ..).1 hb; exact h
theorem bind {f : α → PMF γ} {g : β → PMF δ} (c : Lift Rel p q) (h : ∀ a b, Rel a b → Lift Rel' (f a) (g b)) :
    Lift Rel' (p.bind f) (q.bind g) := fun F F' i => by
  rw [mean_bind, mean_bind]; exact c _ _ fun a b r => h a b r F F' i
theorem map {f : α → γ} {g : β → δ} (c : Lift (fun a b => Rel' (f a) (g b)) p q) : Lift Rel' (p.map f) (q.map g) :=
  fun F F' i => by rw [mean_map, mean_map]; exact c _ _ fun a b r => i _ _ r
theorem map_right {g : β → δ} {Rel : α → δ → Prop} (c : Lift (fun a b => Rel a (g b)) p q) : Lift Rel p (q.map g) :=
  fun F F' i => by rw [mean_map]; exact c _ _ fun a b r => i _ _ r
theorem same (p : PMF α) {f : α → γ} {g : α → δ} (h : ∀ a ∈ p.support, Rel' (f a) (g a)) : Lift Rel' (p.map f) (p.map g) :=
  fun F F' i => by rw [mean_map, mean_map]; exact mean_mono _ fun a ha => i _ _ (h a ha)
theorem left {f : α → PMF γ} {q : PMF δ} (h : ∀ a ∈ p.support, Lift Rel' (f a) q) : Lift Rel' (p.bind f) q :=
  fun F F' i => by rw [mean_bind]; exact mean_le _ fun a ha => h a ha F F' i
theorem right {p : PMF γ} {g : β → PMF δ} (h : ∀ b ∈ q.support, Lift Rel' p (g b)) : Lift Rel' p (q.bind g) :=
  fun F F' i => by rw [mean_bind]; exact le_mean _ fun b hb => h b hb F F' i
/-- One program under two hosts that keep a relation. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (hh : ∀ x s t, Inv s t → Lift (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t)) (p : Prog Q R α) {s : σ} {t : τ}
    (hs : Inv s t) : Lift (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact pure ⟨rfl, hs⟩
  | draw l k ih => exact bind (Rel := Eq) (fun F F' i => mean_mono _ fun a _ => i a a rfl) fun a b e => e ▸ ih a hs
  | ask x k ih => exact (hh x s t hs).bind fun r r' e => e.1 ▸ ih r.1 e.2
theorem event (c : Lift Rel p q) {E : α → Prop} {E' : β → Prop} (h : ∀ a b, Rel a b → E a → E' b) :
    mean p (fun a => ind (E a)) ≤ mean q fun b => ind (E' b) := c _ _ fun a b r => ind_mono (h a b r)
end Lift

/-- A host of programs over a host below, read as one host whose state holds both states. -/
theorem lawWith_serve_as {g : (y : Q') → τ → PMF (R' y × τ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h : (x : Q) → υ → PMF (R x × υ)} (a : υ → σ) (b : υ → τ)
    (e : ∀ x u, lawWith g (k x (a u)) (b u) = (h x u).map fun r => ((r.1, a r.2), b r.2)) (p : Prog Q R α) (u : υ) :
    lawWith g (p.serve k (a u)) (b u) = (lawWith h p u).map fun r => ((r.1, a r.2), b r.2) := by
  induction p generalizing u with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw q f ih => exact (congrArg q.bind (funext fun c => ih c u)).trans (PMF.map_bind ..).symm
  | ask x f ih =>
    refine (lawWith_bind (k x (a u)) _ _).trans ?_
    rw [e]; simp only [lawWith, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem lawWith_under (g : (y : Q') → τ → PMF (R' y × τ)) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (s : σ)
    (t : τ) : lawWith g (p.serve k s) t = (lawWith (under g k) p (s, t)).map fun r => ((r.1, r.2.1), r.2.2) :=
  lawWith_serve k p s t

section Side
variable {G Z : Type} {RG : G → Type} {V : Z → Type}
/-- One call of a random oracle with table `T`. -/
def ro (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : PMF (V z × Tab V) := (Env.random ν).answer z T
/-- A host for the first family, and random oracles beside it. -/
def side (h : (g : G) → σ → PMF (RG g × σ)) (ν : (z : Z) → PMF (V z)) :
    (c : G ⊕ Z) → σ × Tab V → PMF (Two RG V c × σ × Tab V)
  | .inl g, u => (h g u.1).map fun r => (r.1, r.2, u.2)
  | .inr z, u => (ro ν z u.2).map fun r => (r.1, u.1, r.2)
variable (h : (g : G) → σ → PMF (RG g × σ)) (ν : (z : Z) → PMF (V z))
theorem lawWith_aside (p : Prog (G ⊕ Z) (Two RG V) α) (s : σ) :
    lawWith h (aside ν p) s = (lawWith (side h ν) p (s, fun _ => none)).map fun r => (r.1, r.2.1) := by
  rw [aside, lawWith_map]
  have := lawWith_serve_as (g := h) (k := keeps ν) (h := side h ν) Prod.snd Prod.fst (fun c u => by
    cases c with
    | inl g => simp only [keeps, side, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    | inr z =>
      simp only [keeps, side, ro, Env.random]
      cases u.2 z with
      | some v => simp [PMF.pure_map]
      | none => simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl) p (s, fun _ => none)
  exact (congrArg _ this).trans (PMF.map_comp ..)
theorem lawWith_own (p : Prog Z V α) (s : σ) (T : Tab V) :
    lawWith (side h ν) (own p) (s, T) = (lawWith (ro ν) p T).map fun r => (r.1, s, r.2) := by
  rw [own, lawWith_via]
  exact (lawWith_abs (s, ·) (fun z T => by rw [lawWith_call]; rfl) p T).symm
theorem rom_answer (E : Env G RG) : (rom E ν).answer = side E.answer ν := by
  funext c u; cases c <;> rfl
end Side

/-- Under a host that answers as `g` does and keeps `Inv`, results are results at `g`. -/
theorem mem_fixed {g : (x : Q) → R x} {h : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop}
    (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, r.1 = g x ∧ Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    ∀ r ∈ (lawWith h p s).support, r.1 ∈ (fixed g p).support ∧ Inv r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨by simp [fixed], hs⟩
  | draw l k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, (ih b hs r hr).1⟩, (ih b hs r hr).2⟩
  | ask x k ih =>
    intro r hr
    obtain ⟨⟨a, s'⟩, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨rfl, i⟩ := hh x s hs _ hb
    exact ih _ i r hr
/-- A computation on the public oracles, run through such a host, gives its value. -/
theorem mem_calc {W : Ideal.World} {ω : W.Ω} (c : Calc W α) {h : (x : Q) → σ → PMF (R x × σ)} {k : (z : W.Z) → Prog Q R (W.R z)}
    {Inv : σ → Prop} (hh : ∀ z s, Inv s → ∀ r ∈ (lawWith h (k z) s).support, r.1 = W.g ω z ∧ Inv r.2) {s : σ} (hs : Inv s) :
    ∀ r ∈ (lawWith h (c.prog.via k) s).support, r.1 = c.val ω ∧ Inv r.2 := fun r hr => by
  rw [lawWith_via] at hr
  have := mem_fixed hh c.prog hs r hr
  rw [c.runs, PMF.mem_support_pure_iff] at this
  exact this

/-- A game on a world, by any host that answers as the world does. -/
theorem worldPr_eq (W : Ideal.World) (p : W.Ω → Prog W.Z W.R Prop) :
    W.Pr p = (mean W.μ fun ω => mean (lawWith (fun z (u : Unit) => .pure (W.g ω z, u)) (p ω) ()) fun r => ind r.1).toReal := by
  rw [Ideal.World.Pr, ← mean_ind_true, mean_bind]
  refine congrArg _ (congrArg _ (funext fun ω => ?_))
  rw [fixed_eq_lawWith, mean_map]; rfl

@[simp] theorem forEach_nil (f : α → Prog Q R β) : forEach [] f = pure [] := rfl
theorem forEach_cons (a : α) (l : List α) (f : α → Prog Q R β) :
    forEach (a :: l) f = f a >>= fun b => forEach l f >>= fun bs => pure (b :: bs) := rfl

end Vrf.Ring
