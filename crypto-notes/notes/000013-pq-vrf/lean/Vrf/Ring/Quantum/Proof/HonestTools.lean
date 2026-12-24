import Vrf.Ring.Proof.SharedBound
import Vrf.Qrom.Proof.Normal.Aside
import Vrf.Qrom.Plant
import Vrf.Qrom.Played
import Vrf.Math.Tables
/-! # Tools for parts 3 and 4: drawn tables, entries that were not read, and the hiding lemma for hosts with an invariant -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom
open Quantum (Tabled Still)
open scoped ENNReal
variable {Q Q' Z ι B α β σ Ω Ω' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b s)
  | ask x k ih => exact (Math.fixed_seq g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))

/-! ## Drawn tables -/
def Drawn (E : Env Q R) (τ : PMF Ω) (tab : Ω → (x : Q) → R x) : Prop :=
  ∀ (α : Type) (p : Prog Q R α) φ, mean (E.law p) φ = mean τ fun w => mean (fixed (tab w) p) φ
theorem drawn_fixed (g : (x : Q) → R x) : Drawn (.fixed g) (.pure ()) fun _ => g := fun _ p φ => by rw [Env.law_fixed, mean_pure]
theorem drawn_world (W : Ideal.World) : Drawn W.env W.μ W.g := fun _ p φ =>
  (congrArg (mean · φ) (Core.Proof.law_table W.μ W.g p)).trans (mean_bind ..)
theorem drawn_random {A Y : Type} [Fintype A] [Fintype Y] [Nonempty Y] [Fintype (A → Y)] :
    Drawn (.random (R := fun _ : A => Y) fun _ => unif Y) (unif (A → Y)) id := fun _ p φ => by
  obtain ⟨τ, e, -, law, -⟩ := randomTable A (fun _ => Y) fun _ => unif Y
  have : τ = unif (A → Y) := PMF.ext fun g => by
    have : Fintype.card (A → Y) = Fintype.card Y ^ Fintype.card A := by convert Fintype.card_fun (α := A) (β := Y)
    rw [e, unif_apply, this]; simp [ENNReal.inv_pow]
  rw [law, Core.Proof.law_table, this, mean_bind]
theorem Drawn.mean_beside {E : Env Q R} {E' : Env Q' R'} {τ : PMF Ω} {τ' : PMF Ω'} {tab tab'} (d : Drawn E τ tab) (d' : Drawn E' τ' tab')
    (p : Prog _ (Two R R') α) (φ) : mean ((Core.beside E E').law p) φ =
      mean τ fun w => mean τ' fun w' => mean (fixed (Math.join (tab w) (tab' w')) p) φ := by
  rw [← Core.Proof.law_inline, d]; congr 1; funext w
  rw [← Env.law_fixed, Core.Proof.law_inline, Core.Proof.law_swap, ← Core.Proof.law_inline, d']; congr 1; funext w'
  congr 1
  rw [Core.Proof.inline, Math.fixed_seq, Math.fixed_sample]
  refine (PMF.pure_bind ..).trans ?_
  erw [serve_via, Math.fixed_map, fixed_serve, fixed_eq_lawWith]
  congr 2; funext c u
  rcases c with x | x <;> simp only [Core.Proof.swap, serve_call, Math.fixed_map, Math.fixed_call, Math.fixed_sample, PMF.pure_map] <;> rfl
theorem Drawn.beside {E : Env Q R} {E' : Env Q' R'} {τ : PMF Ω} {τ' : PMF Ω'} {tab tab'} (d : Drawn E τ tab) (d' : Drawn E' τ' tab') :
    Drawn (Core.beside E E') (τ.bind fun w => τ'.map (w, ·)) fun u => Math.join (tab u.1) (tab' u.2) := fun _ p φ => by
  rw [d.mean_beside d', mean_bind]; simp only [mean_map]
/-- A chance that depends on the environment through one program. -/
def Rep (x : Env Q R → ℝ) : Prop := ∃ p : Prog Q R Prop, ∀ E, x E = E.Pr p
theorem Rep.le {x x' : Env Q R → ℝ} (r : Rep x) (r' : Rep x') {c : ℝ} (h : ∀ g, x (.fixed g) ≤ x' (.fixed g) + c) {E} (hE : Tabled E all) :
    x E ≤ x' E + c := by
  obtain ⟨p, e⟩ := r; obtain ⟨p', e'⟩ := r'
  have := (Math.steady_of_tabled hE).le (p := p) (q := p') (a := 1) (c := c) fun g => by have := h g; rw [e, e'] at this; linarith
  rw [e, e']; linarith
theorem Rep.eq {x x' : Env Q R → ℝ} (r : Rep x) (r' : Rep x') (h : ∀ g, x (.fixed g) = x' (.fixed g)) {E} (hE : Tabled E all) :
    x E = x' E := le_antisymm (by simpa using r.le r' (c := 0) (fun g => by simp [h g]) hE)
      (by simpa using r'.le r (c := 0) (fun g => by simp [h g]) hE)
theorem law_left (E : Env Q R) (E' : Env Q' R') (p : Prog _ (Two R R') α) :
    (Core.beside E E').law p = E'.law (Core.Proof.inline E (p.via Core.Proof.swap)) := by
  rw [Core.Proof.law_swap, Core.Proof.law_inline]

/-! ## Bad calls and entries that were not read -/
section
variable {h : (x : Q) → σ → PMF (R x × σ)} {bad : Q → σ → Prop}
theorem inv_until {Inv : σ → Prop} (e : ∀ x s, Inv s → ¬ bad x s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α)
    {φ ψ : α × σ → ℝ≥0∞} (h1 : ∀ r, φ r ≤ 1) (le : ∀ r, Inv r.2 → φ r ≤ ψ r) : ∀ s, Inv s →
    mean (lawWith h p s) φ ≤ mean (lawWith h p s) ψ + ever h bad p s := by
  induction p with
  | ret a => exact fun s i => by simpa [lawWith, ever] using le (a, s) i
  | draw l k ih => intro s i; simp only [lawWith, mean_bind, ever, ← mean_add]; exact mean_mono _ fun b _ => ih b s i
  | ask x k ih =>
    intro s i; simp only [ever]
    split
    · exact (mean_le_one _ h1).trans le_add_self
    · rename_i b
      simp only [lawWith, mean_bind, ← mean_add]
      exact mean_mono _ fun r hr => ih r.1 _ (e x s i b r hr)
theorem ever_le_one (p : Prog Q R α) : ∀ s, ever h bad p s ≤ 1 := by
  induction p with
  | ret a => exact fun _ => zero_le
  | draw l k ih => exact fun s => mean_le_one _ fun b => ih b s
  | ask x k ih => intro s; simp only [ever]; split; exacts [le_rfl, mean_le_one _ fun r => ih r.1 r.2]
end
section Hidden
variable [Fintype B] [Nonempty B] [Finite ι] [Fintype (ι → B)] (h : (ι → B) → (x : Q) → σ → PMF (R x × σ))
  (seen : σ → Set ι) (reads : Q → σ → Set ι)
  (sub : ∀ x s, seen s ⊆ reads x s) (loc : ∀ t t' x s, (∀ e ∈ reads x s, t e = t' e) → h t x s = h t' x s)
  (next : ∀ t x s, ∀ r ∈ (h t x s).support, seen r.2 = reads x s)
include sub loc next
omit [Finite ι] in
theorem step_hidden [Finite ι] (x s t) (F : (ι → B) → R x × σ → ℝ≥0∞) (c : ℝ≥0∞)
    (ih : ∀ r : R x × σ, ∀ t, mean (unif (ι → B)) (fun g => F (merge (seen r.2) t g) r) ≤ c) :
    mean (unif (ι → B)) (fun g => mean (h (merge (seen s) t g) x s) (F (merge (seen s) t g))) ≤ c := by
  rw [← mean_merge (reads x s)]
  refine mean_le _ fun a _ => ?_
  have m (b) : merge (seen s) t (merge (reads x s) a b) = merge (reads x s) (merge (seen s) t a) b := by
    funext e; have := sub x s (a := e); simp only [merge]; split <;> split <;> simp_all
  have l (b) : h (merge (reads x s) (merge (seen s) t a) b) x s = h (merge (seen s) t a) x s :=
    loc _ _ _ _ fun e he => if_pos he
  simp only [m, l]
  rw [mean_comm]
  refine mean_le _ fun r hr => ?_
  rw [← next _ _ _ r hr]; exact ih r _
/-- `Vrf.Ring.ever_hidden`, with calls counted on the paths that can occur. -/
theorem ever_hidden (bad : (ι → B) → Q → σ → Prop) (o : Q → Bool) (ε : ℝ≥0∞)
    (rare : ∀ t x s, mean (unif (ι → B)) (fun g => ind (bad (merge (seen s) t g) x s)) ≤ (o x).toNat * ε)
    (p : Prog Q R α) : ∀ n s t, Law.Calls o p n →
    mean (unif (ι → B)) (fun g => ever (h (merge (seen s) t g)) (bad (merge (seen s) t g)) p s) ≤ n * ε := by
  induction p with
  | ret a => intro n s t _; simp [ever]
  | draw l k ih => intro n s t c; simp only [ever]; rw [mean_comm]; exact mean_le _ fun b hb => ih b n s t (c b hb)
  | ask x k ih =>
    intro n s t c
    let F (t : ι → B) := mean (h t x s) fun r => ever (h t) (bad t) (k r.1) r.2
    calc _ ≤ mean (unif (ι → B)) fun g => ind (bad (merge (seen s) t g) x s) + F (merge (seen s) t g) :=
          mean_mono _ fun g _ => by
            simp only [ever]; split
            · rename_i b; rw [ind_pos b]; exact le_self_add
            · exact le_add_self
      _ ≤ (o x).toNat * ε + (n - (o x).toNat : ℕ) * ε := by
          rw [mean_add]
          exact add_le_add (rare ..) (step_hidden h seen reads sub loc next x s t (fun t r => ever (h t) (bad t) (k r.1) r.2) _
            fun r t => ih r.1 _ r.2 _ (c.2 r.1))
      _ = n * ε := by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' c.1]
/-- The same for a test at the end. -/
theorem end_hidden (φ : (ι → B) → α × σ → ℝ≥0∞) (ε : ℝ≥0∞)
    (rare : ∀ t r, mean (unif (ι → B)) (fun g => φ (merge (seen r.2) t g) r) ≤ ε) (p : Prog Q R α) : ∀ s t,
    mean (unif (ι → B)) (fun g => mean (lawWith (h (merge (seen s) t g)) p s) (φ (merge (seen s) t g))) ≤ ε := by
  induction p with
  | ret a => intro s t; simpa [lawWith] using rare t (a, s)
  | draw l k ih => intro s t; simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_le _ fun b _ => ih b s t
  | ask x k ih =>
    intro s t; simp only [lawWith, mean_bind]
    exact step_hidden h seen reads sub loc next x s t (fun t r => mean (lawWith (h t) (k r.1) r.2) (φ t)) _ fun r t => ih r.1 r.2 t
end Hidden
theorem merge_empty (t g : ι → B) : merge ∅ t g = g := funext fun _ => if_neg id

/-! ## The hiding lemma for hosts with an invariant -/
section Hide
variable (start : PMF σ) (H : Bool → (x : Q) → σ → PMF (R x × σ)) {a o : Q → Bool} (still : ∀ b, Still a (H b))
  (Inv : σ → Prop) (guess bad : Q → σ → Prop)
@[reducible] def games : Games R (fun _ : Empty => Unit) where
  σ := σ
  start := sample start
  host b x s := if h : a x then (·, s) <$> pure (still b x s h).choose else sample (H b x s)
  hit s x := pure (¬ Inv s ∨ if a x then guess x s else bad x s)
theorem games_host (g b x s) : fixed g ((games start H still Inv guess bad).host b x s) = H b x s := by
  simp only [games]; split
  · rename_i h; exact (still b x s h).choose_spec.symm
  · exact Math.fixed_sample ..
/-- The second host, with a flag. -/
def flagged (x : Q) (u : σ × Prop) : PMF (R x × σ × Prop) :=
  (H false x u.1).map fun r => (r.1, r.2, u.2 ∨ (¬ a x ∧ (¬ Inv u.1 ∨ bad x u.1)))
theorem games_watch (g x u) : fixed g ((games start H still Inv guess bad).watch a x u) = flagged H (a := a) Inv bad x u := by
  unfold Games.watch flagged
  by_cases h : a x
  · rw [if_pos h, pure_bind, Math.fixed_seq, games_host]; simp [h]; rfl
  · simp only [if_neg h, Math.fixed_seq, games_host, Math.fixed_pure]
    simp only [games, if_neg h, Math.fixed_pure, PMF.pure_bind, h]; simp; rfl
include still in
theorem hide_hosts (first : ∀ s ∈ start.support, Inv s) (free : ∀ x s, a x → ¬ o x → H true x s = H false x s)
    (agree : ∀ x s, Inv s → ¬ (if a x then guess x s else bad x s) → H true x s = H false x s)
    (keep : ∀ x s, Inv s → ¬ (¬ a x ∧ bad x s) → ∀ r ∈ (H false x s).support, Inv r.2) {ε : ℝ} (hε : 0 ≤ ε)
    (hid : ∀ P : Prog Q R Q, mean start (fun s => mean (lawWith (H false) P s) fun r => ind (guess r.1 r.2)) ≤ .ofReal ε)
    {p : Prog Q R α} {q d h} (c : Counted a o 1 q d h p) (out : α × σ → Prop) :
    let P b := mean start fun s => mean (lawWith (H b) p s) fun r => ind (out r)
    let δ := .ofReal √(Core.work q d h * ε) + mean start (ever (H false) (fun x s => ¬ a x ∧ bad x s) p)
    P true ≤ P false + δ ∧ P false ≤ P true + δ := by
  intro P δ
  let G := games start H still Inv guess bad
  have pr (p : Prog Empty (fun _ => Unit) Prop) : Env.closed.Pr p = (mean (fixed (fun _ => ()) p) ind).toReal := by
    rw [Env.closed, Math.fixed_pr, mean_ind_true]
  have run {τ β : Type} (k : (x : Q) → τ → Prog Empty (fun _ => Unit) (R x × τ)) (k') (e : ∀ x u, fixed (fun _ => ()) (k x u) = k' x u)
      (i : σ → τ) (P : Prog Q R β) (f : β × τ → Prog Empty (fun _ => Unit) Prop) :
      Env.closed.Pr (sample start >>= fun s => P.serve k (i s) >>= f) =
        (mean start fun s => mean (lawWith k' P (i s)) fun r => mean (fixed (fun _ => ()) (f r)) ind).toReal := by
    simp only [pr, Math.fixed_seq, mean_bind, fixed_serve, e, Math.fixed_sample]
  have fl {β : Type} (P : Prog Q R β) (s) : (lawWith (flagged H (a := a) Inv bad) P (s, False)).map (fun r => (r.1, r.2.1)) =
      lawWith (H false) P s := lawWith_abs (h := flagged H (a := a) Inv bad) Prod.fst (fun x u => (PMF.map_comp ..).trans (PMF.map_id _)) P _
  have ok : G.Ok a o := ⟨fun b x s h => ⟨pure _, trivial, dif_pos h⟩, fun _ _ => trivial, fun g x s h => by
    rw [games_host, games_host]
    refine h.elim (fun h => free x s h.1 h.2) fun h => ?_
    have := Qrom.Normal.pure_inj h
    exact agree x s (by_contra fun n => this.mp (.inl n)) fun n => this.mp (.inr n)⟩
  have hidden : G.Hidden .closed a o ε := fun P => by
    refine (run _ _ (games_watch start H still Inv guess bad _) (·, False) P _).trans_le ?_
    refine ENNReal.toReal_le_of_le_ofReal hε (le_trans (mean_mono _ fun s hs => ?_) (hid P))
    rw [← fl, mean_map]
    refine mean_mono _ fun r hr => ?_
    have inv := lawWith_inv (h := flagged H (a := a) Inv bad) (Inv := fun u => ¬ u.2 → Inv u.1) (fun x u i r hr n => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      have i' := i fun e => n (.inl e)
      exact keep x u.1 i' (fun e => n (.inr ⟨e.1, .inr e.2⟩)) y hy) P (s := (s, False)) (fun _ => first s hs) r hr
    simp only [G, pure_bind, Math.fixed_pure, mean_pure]
    exact ind_mono fun ⟨ha, _, n, e⟩ => by simpa [inv n, ha] using e
  have chance (b) : G.chance .closed b p (fun a s => pure (out (a, s))) = (P b).toReal := by
    refine (run _ _ (games_host start H still Inv guess bad _ b) id p _).trans ?_
    simp only [Math.fixed_pure, mean_pure]; rfl
  have event : ENNReal.ofReal (G.event .closed a p) ≤ mean start (ever (H false) (fun x s => ¬ a x ∧ bad x s) p) := by
    refine (congrArg _ (run _ _ (games_watch start H still Inv guess bad _) (·, False) p _)).trans_le ?_
    refine ENNReal.ofReal_toReal_le.trans (mean_mono _ fun s hs => ?_)
    simp only [Math.fixed_pure, mean_pure]
    have i := first s hs
    clear hs c chance
    induction p generalizing s with
    | ret b => simp [lawWith]
    | draw l k ih => simp only [lawWith, mean_bind, ever]; exact mean_mono _ fun b _ => ih b s i
    | ask x k ih =>
      simp only [ever]; split
      · exact mean_ind_le_one ..
      · rename_i n
        have : (¬ a x ∧ (¬ Inv s ∨ bad x s)) = False := eq_false fun e => n ⟨e.1, e.2.resolve_left (not_not.2 i)⟩
        simp only [lawWith, mean_bind, flagged, mean_map, this, or_self]
        exact mean_mono _ fun r hr => ih r.1 r.2 (keep x s i n r hr)
  have main := (hide _ _ _ _ _ G .closed p (fun a s => pure (out (a, s))) a o 1 q d h ε hε
    (stillTabled _ _ _ _ fun _ _ _ => ⟨(), rfl⟩) ok hidden c).2
  rw [chance, chance, Nat.cast_one, one_mul, abs_sub_le_iff] at main
  have top (b) : P b ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
  have e0 : 0 ≤ G.event .closed a p := Env.pr_nonneg ..
  have fin (b b') (m : (P b).toReal - (P b').toReal ≤ √(Core.work q d h * ε) + G.event .closed a p) : P b ≤ P b' + δ := by
    refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl event))
    rw [← ENNReal.ofReal_toReal (top b), ← ENNReal.ofReal_toReal (top b'), ← ENNReal.ofReal_add (by positivity) e0,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨fin _ _ main.1, fin _ _ main.2⟩
end Hide
theorem ever_abs {τ : Type} (abs : σ → τ) {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (e : ∀ x s, (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (bad : Q → τ → Prop) (p : Prog Q R α) :
    ∀ s, ever h' bad p (abs s) = ever h (fun x s => bad x (abs s)) p s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => intro s; simp only [ever, ih]
  | ask x k ih => intro s; simp only [ever, ← e, mean_map, ih]
/-- The same, for hosts that read a draw. -/
theorem hide_family (ω : PMF Ω) (s₀ : σ) (H : Bool → Ω → (x : Q) → σ → PMF (R x × σ)) {a o : Q → Bool} (still : ∀ b w, Still a (H b w))
    (Inv : Ω → σ → Prop) (guess bad : Ω → Q → σ → Prop) (first : ∀ w, Inv w s₀)
    (free : ∀ w x s, a x → ¬ o x → H true w x s = H false w x s)
    (agree : ∀ w x s, Inv w s → ¬ (if a x then guess w x s else bad w x s) → H true w x s = H false w x s)
    (keep : ∀ w x s, Inv w s → ¬ (¬ a x ∧ bad w x s) → ∀ r ∈ (H false w x s).support, Inv w r.2) {ε : ℝ} (hε : 0 ≤ ε)
    (hid : ∀ P : Prog Q R Q, mean ω (fun w => mean (lawWith (H false w) P s₀) fun r => ind (guess w r.1 r.2)) ≤ .ofReal ε)
    {p : Prog Q R Prop} {q d h} (c : Counted a o 1 q d h p) :
    let P b := mean ω fun w => mean (lawWith (H b w) p s₀) fun r => ind r.1
    let δ := .ofReal √(Core.work q d h * ε) + mean ω fun w => ever (H false w) (fun x s => ¬ a x ∧ bad w x s) p s₀
    P true ≤ P false + δ ∧ P false ≤ P true + δ := by
  let H' (b) (x : Q) (u : Ω × σ) := (H b u.1 x u.2).map fun r => (r.1, u.1, r.2)
  have law (b) (w) {β : Type} (P : Prog Q R β) : lawWith (H' b) P (w, s₀) = (lawWith (H b w) P s₀).map fun r => (r.1, w, r.2) :=
    (lawWith_abs (w, ·) (fun _ _ => rfl) P s₀).symm
  have := hide_hosts (ω.map (·, s₀)) H' (a := a) (o := o) (fun b x u hx => let ⟨r, e⟩ := still b u.1 x u.2 hx; ⟨r, by
      simp only [H', e, PMF.pure_map]⟩) (fun u => Inv u.1 u.2) (fun x u => guess u.1 x u.2) (fun x u => bad u.1 x u.2)
    (fun u hu => by obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact first w)
    (fun x u h h' => congrArg (PMF.map _) (free u.1 x u.2 h h')) (fun x u h h' => congrArg (PMF.map _) (agree u.1 x u.2 h h'))
    (fun x u h h' r hr => by obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact keep u.1 x u.2 h h' y hy) hε
    (fun P => by simpa only [mean_map, law] using hid P) c (·.1)
  have ev (w bad) : ever (H' false) bad p (w, s₀) = _ := ever_abs (h := H false w) (w, ·) (fun _ _ => rfl) bad p s₀
  simpa only [mean_map, law, ev] using this
end Vrf.Ring.QHonest
