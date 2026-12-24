import Vrf.Transparency.Statement.Known
import Vrf.Transparency.Proof.Histories.Finder
/-! # Extraction before the challenge -/
noncomputable section
namespace Vrf.Transparency.Game
open Classical Common Vrf.Nizk Function ENNReal
section Rom
variable {G Z α β τ : Type} {RG : G → Type} {V : Z → Type} (E : (g : G) → τ → PMF (RG g × τ)) (ν : (z : Z) → PMF (V z))
/-- The host of `rom`, and that of `beside` with a random oracle, with their states written out. -/
def rh : (c : G ⊕ Z) → τ × Tab V → PMF (Two RG V c × τ × Tab V)
  | .inl g, u => (E g u.1).map fun r => (r.1, r.2, u.2)
  | .inr z, u => (ro ν z u.2).map fun r => (r.1, u.1, r.2)
theorem rh_inl (g : G) (u : τ × Tab V) : rh E ν (.inl g) u = (E g u.1).map fun r => (r.1, r.2, u.2) := rfl
theorem rh_inr (z : Z) (u : τ × Tab V) : rh E ν (.inr z) u = (ro ν z u.2).map fun r => (r.1, u.1, r.2) := rfl
theorem rom_early (z₀ : Z) (p : World RG V α) (s : τ) (T : Tab V) (h₀ : T z₀ = none) (φ : α → ℝ≥0∞) :
    mean (lawWith (rh E ν) p (s, T)) (fun r => φ r.1) =
      mean (ν z₀) fun v => mean (lawWith (rh E ν) p (s, update T z₀ (some v))) fun r => φ r.1 := by
  induction p generalizing s T with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b s T h₀)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases x with g | x
    · simp only [rh_inl, mean_map]
      rw [mean_comm]; exact congrArg _ (funext fun b => ih _ _ T h₀)
    simp only [rh_inr, mean_map]
    by_cases hx : x = z₀
    · subst hx
      rw [ro_none ν h₀, mean_map]
      refine congrArg _ (funext fun v => ?_)
      rw [ro_some ν (by simp : update T x (some v) x = some v), mean_pure]
    · have e : ∀ v : V z₀, update T z₀ (some v) x = T x := fun v => update_of_ne hx _ _
      rcases h : T x with _ | w
      · rw [ro_none ν h, mean_map]
        simp only [fun v => ro_none ν ((e v).trans h), mean_map]
        rw [mean_comm]
        refine congrArg _ (funext fun w => ?_)
        rw [ih w s (update T x (some w)) (by rw [update_of_ne (Ne.symm hx)]; exact h₀)]
        refine congrArg _ (funext fun v => ?_)
        rw [update_comm (Ne.symm hx)]
      · rw [ro_some ν h, mean_pure, ih w s T h₀]
        refine congrArg _ (funext fun v => ?_)
        rw [ro_some ν ((e v).trans h), mean_pure]
/-- A program that calls only the random oracles changes nothing for what follows. -/
theorem rom_idle {v : World RG V β} (hv : Law.Calls Sum.isLeft v 0) (p : World RG V α) (φ : α → ℝ≥0∞) (u : τ × Tab V) :
    mean (lawWith (rh E ν) v u) (fun r => mean (lawWith (rh E ν) p r.2) fun r => φ r.1) =
      mean (lawWith (rh E ν) p u) fun r => φ r.1 := by
  induction v generalizing u with
  | ret a => exact mean_pure _ _
  | draw l k ih => rw [lawWith, mean_bind, mean_congr _ fun b hb => ih b (hv b hb) u, mean_const]
  | ask x k ih =>
    rcases x with g | x
    · exact absurd hv.1 (by simp)
    rw [lawWith, mean_bind, mean_congr _ fun r _ => ih r.1 (hv.2 r.1) r.2, rh_inr, mean_map]
    rcases h : u.2 x with _ | w
    · rw [ro_none ν h, mean_map]; exact (rom_early E ν x p u.1 u.2 h φ).symm
    · rw [ro_some ν h, mean_pure]
def Ext (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Ext.trans {T T' T'' : Tab V} (h : Ext T T') (h' : Ext T' T'') : Ext T T'' := fun z v e => h' z v (h z v e)
theorem ro_ext {z : Z} {T : Tab V} {r} (h : r ∈ (ro ν z T).support) : Ext T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, o⟩ := mem_ro ν h
  refine ⟨fun y v q => ?_, by simp [e]⟩
  by_cases a : y = z
  · subst a; simp [e, o v q]
  · rw [e, update_of_ne a, q]
variable {E ν}
theorem rom_step {c u r} (h : r ∈ (rh E ν c u).support) : Ext u.2 r.2.2 ∧ (c.isLeft = false → r.2.1 = u.1) := by
  rcases c with g | z
  · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨fun _ _ => id, nofun⟩
  · obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨(ro_ext ν m).1, fun _ => rfl⟩
theorem rom_run {v : World RG V β} (hv : Law.Calls Sum.isLeft v 0) {u r} (h : r ∈ (lawWith (rh E ν) v u).support) :
    Ext u.2 r.2.2 ∧ r.2.1 = u.1 := by
  induction v generalizing u with
  | ret a => obtain rfl := mem_lawWith_pure.1 h; exact ⟨fun _ _ => id, rfl⟩
  | draw l k ih => obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b (hv b hb) h
  | ask x k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    have := ih b.1 (Law.calls_mono (hv.2 b.1) (by omega)) h
    exact ⟨(rom_step hb).1.trans this.1, this.2.trans ((rom_step hb).2 (by simpa using hv.1))⟩
variable (E ν) in
/-- On each table that extends `T` the program returns `b`. -/
def Pin (T : Tab V) (v : Prog Z V β) (b : β) : Prop :=
  ∀ u : τ × Tab V, Ext T u.2 → ∀ r ∈ (lawWith (rh E ν) (own v) u).support, r.1 = b
theorem Pin.mono {T T' : Tab V} {v : Prog Z V β} {b : β} (h : Pin E ν T v b) (e : Ext T T') : Pin E ν T' v b :=
  fun u x => h u (e.trans x)
theorem Pin.eq (s : τ) {T : Tab V} {v : Prog Z V β} {b b' : β} (h : Pin E ν T v b) (h' : Pin E ν T v b') : b = b' :=
  let ⟨r, m⟩ := (lawWith (rh E ν) (own v) (s, T)).support_nonempty
  (h _ (fun _ _ => id) r m).symm.trans (h' _ (fun _ _ => id) r m)
theorem own_left (v : Prog Z V β) : Law.Calls Sum.isLeft (own v : World RG V β) 0 :=
  calls_via_zero (g := fun z => call (R := Two RG V) (.inr z)) (fun _ => Hop.calls_call _ le_rfl) v
theorem pinned {v : Prog Z V β} (hv : NoDraw v) {u r} (h : r ∈ (lawWith (rh E ν) (own v) u).support) : Pin E ν r.2.2 v r.1 := by
  induction v generalizing u with
  | ret a => obtain rfl := mem_lawWith_pure.1 h; exact fun u' _ r m => (congrArg Prod.fst ((PMF.mem_support_pure_iff (a, u') r).1 m) :)
  | draw l k ih => exact hv.elim
  | ask x k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    intro u' e r' h'
    obtain ⟨b', hb', h'⟩ := (PMF.mem_support_bind_iff ..).1 h'
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    obtain ⟨a', ha', rfl⟩ := (PMF.mem_support_map_iff ..).1 hb'
    have : a'.1 = a.1 := (mem_ro ν ha').2 _ (e _ _ ((rom_run (own_left _) h).1 _ _ (ro_ext ν ha).2))
    exact ih a.1 (hv _) h (u'.1, a'.2) (e.trans (ro_ext ν ha').1) r' (this ▸ h')
variable {S W P K : Type} {rel : S → W → Prop} {Γ : System rel V P K}
theorem verdicts_left (l : List (S × P)) : Law.Calls Sum.isLeft (Γ.verdicts l : World RG V _) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [System.verdicts_cons]; exact Hop.calls_add (n := 0) (m := 0) (own_left _) fun _ => Law.calls_map.2 ih
theorem verdicts_pinned (hv : ∀ s π, NoDraw (Γ.verify s π)) {l : List (S × P)} {u r}
    (h : r ∈ (lawWith (rh E ν) (Γ.verdicts l) u).support) : List.Forall₂ (fun x => Pin E ν r.2.2 (Γ.verify x.1 x.2)) l r.1 := by
  induction l generalizing u r with
  | nil => obtain rfl := mem_lawWith_pure.1 h; exact .nil
  | cons x l ih =>
    rw [System.verdicts_cons] at h
    obtain ⟨a, ha, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 h
    exact .cons ((pinned (hv _ _) ha).mono (rom_run (verdicts_left l) hb).1) (ih hb)
/-- What a list of checks shows in the simulated world. -/
theorem checks_run (hv : ∀ s π, NoDraw (Γ.verify s π)) (l : List (S × P)) {t : Γ.State} (h0 : ∀ z, Γ.set t.sim z = none) {u r}
    (h : r ∈ (lawWith (rh E ν) ((checks l).serve (Γ.idealHost true) t) u).support) :
    (Ext u.2 r.2.2 ∧ r.2.1 = u.1) ∧ List.Forall₂ (fun x => Pin E ν r.2.2 (Γ.verify x.1 x.2)) l (r.1.1.map Prod.fst) ∧
      r.1.2.sim = t.sim ∧ r.1.2.simulated = t.simulated ∧
      (r.1.2.failed ↔ t.failed ∨ ¬ List.Forall₂ (fun x => Γ.Good t.simulated x.1) l r.1.1) := by
  have m : (r.1.1.map Prod.fst, r.2) ∈ (lawWith (rh E ν) (Γ.verdicts l) u).support :=
    System.checks_fst true l h0 ▸ mem_lawWith_map.2 ⟨r, h, rfl⟩
  exact ⟨rom_run (verdicts_left l) m, verdicts_pinned hv m, lawWith_leaves (System.checks_state true l t) u r h⟩
end Rom

variable {G X Y S W Z P K α Br τ : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} {Γ : System rel V P K}
  {E : (g : G) → τ → PMF (RG g × τ)} {μ : PMF Y} {ν : (z : Z) → PMF (V z)} {pok : X → List (S × P)} {bad : X → List W → Y → Prop}
variable (Γ E μ ν pok) in
/-- What is known of the answers to the checks of `pok x`. -/
def Read (t : Γ.State) (T : Tab V) (x : X) (ρ : List (Bool × Option W)) : Prop :=
  (t.failed ∨ List.Forall₂ (fun x => Γ.Good [] x.1) (pok x) ρ) ∧
    List.Forall₂ (fun x => Pin (rh E fun _ : X => μ) ν T (Γ.verify x.1 x.2)) (pok x) (ρ.map Prod.fst)
theorem Read.mono {t t' : Γ.State} {T T' : Tab V} {x ρ} (h : Read Γ E μ ν pok t T x ρ) (f : t.failed → t'.failed) (e : Ext T T') :
    Read Γ E μ ν pok t' T' x ρ := ⟨h.1.imp f id, h.2.imp fun _ _ p => p.mono e⟩
variable (Γ E μ ν pok bad) in
structure Inv (N : Asked X W Y) (t : Γ.State) (C : Tab fun _ : X => Y) (T : Tab V) : Prop where
  sim : t.sim = Γ.start
  none : t.simulated = []
  read : ∀ e ∈ N, Read Γ E μ ν pok t T e.1 e.2.1 ∧ ¬ bad e.1 (e.2.1.filterMap (·.2)) e.2.2
  table : ∀ x γ, C x = some γ → ∃ e ∈ N.find? (·.1 = x), ¬ bad x (e.2.1.filterMap (·.2)) γ
theorem Inv.mono {N t t' C T T'} (h : Inv Γ E μ ν pok bad N t C T) (a : t'.sim = t.sim) (b : t'.simulated = t.simulated)
    (f : t.failed → t'.failed) (e : Ext T T') : Inv Γ E μ ν pok bad N t' C T' :=
  ⟨a.trans h.sim, b.trans h.none, fun x m => ⟨(h.read x m).1.mono f e, (h.read x m).2⟩, h.table⟩
theorem all_true {β : Type} {Q : β → Bool → Prop} (u : ∀ x b b', Q x b → Q x b' → b = b') {l l' : List β} {r r' : List Bool}
    (h : List.Forall₂ Q l r) (h' : List.Forall₂ Q l' r') (s : l' ⊆ l) (ok : ∀ v ∈ r, v = true) : ∀ v ∈ r', v = true := by
  have a : ∀ x ∈ l, Q x true := by
    clear s; induction h with
    | nil => nofun
    | cons q _ ih => exact List.forall_mem_cons.2 ⟨ok _ (.head _) ▸ q, ih fun v m => ok v (.tail _ m)⟩
  induction h' with
  | nil => nofun
  | cons q _ ih => exact List.forall_mem_cons.2 ⟨u _ _ _ q (a _ (s (.head _))), ih fun _ m => s (.tail _ m)⟩

section Means
variable (Γ E μ ν pok) (l : α → List (S × P)) (win : α → Prop) (End : ((α × Asked X W Y) × List (Bool × Option W)) × Γ.State → Prop)
def realM (p : World (Two RG fun _ : X => Y) V α) (u : (τ × Tab fun _ : X => Y) × Tab V) : ℝ≥0∞ :=
  mean (lawWith (rh (rh E fun _ : X => μ) ν) (p >>= fun a => (a, ·) <$> Γ.verdicts (l a)) u)
    fun r => ind ((∀ v ∈ r.1.2, v = true) ∧ win r.1.1)
def idealM (p : World (Two RG fun _ : X => Y) V α) (N : Asked X W Y) (t : Γ.State) (u : (τ × Tab fun _ : X => Y) × Tab V) : ℝ≥0∞ :=
  mean (lawWith (rh (rh E fun _ : X => μ) ν)
    ((p.serve (early pok) N >>= fun a => (a, ·) <$> checks (l a.1)).serve (Γ.idealHost true) t) u) fun r => ind (End r.1)
theorem realM_ask (c f u) : realM Γ E μ ν l win (.ask c f) u =
    mean (rh (rh E fun _ : X => μ) ν c u) fun r => realM Γ E μ ν l win (f r.1) r.2 := mean_bind ..
theorem idealM_ask (c f N t u) : idealM Γ E μ ν pok l End (.ask c f) N t u = mean (lawWith (rh (rh E fun _ : X => μ) ν)
    ((early pok c N).serve (Γ.idealHost true) t) u) fun r => idealM Γ E μ ν pok l End (f r.1.1.1) r.1.1.2 r.1.2 r.2 := by
  show mean (lawWith _ (Prog.serve _ ((early pok c N >>= _) >>= _) _) _) _ = _
  rw [LawfulMonad.bind_assoc, serve_seq, mean_lawWith_seq]; rfl
theorem realM_idle {β : Type} {v : World (Two RG fun _ : X => Y) V β} (hv : Law.Calls Sum.isLeft v 0) (p u) :
    realM Γ E μ ν l win p u = mean (lawWith (rh (rh E fun _ : X => μ) ν) v u) fun r => realM Γ E μ ν l win p r.2 :=
  (rom_idle _ ν hv _ (fun r : α × List Bool => ind ((∀ v ∈ r.2, v = true) ∧ win r.1)) u).symm
end Means
variable (h0 : ∀ z, Γ.set Γ.start z = none) (hv : ∀ s π, NoDraw (Γ.verify s π)) {ε : ℝ≥0∞}
  (hb : ∀ x ws, mean μ (fun γ => ind (bad x ws γ)) ≤ ε) {o : (G ⊕ X) ⊕ Z → Bool} (ho : ∀ x, o (.inl (.inr x)) = true)
  (l : α → List (S × P)) {win : α → Prop} {End : ((α × Asked X W Y) × List (Bool × Option W)) × Γ.State → Prop}
  (fin : ∀ a N ρ (t : Γ.State), win a → (∀ v ∈ ρ.map Prod.fst, v = true) → (t.failed ∨ List.Forall₂ (fun x => Γ.Good [] x.1) (l a) ρ ∧
    ∀ e ∈ N, ¬ bad e.1 (e.2.1.filterMap (·.2)) e.2.2 ∧ (pok e.1 ⊆ l a → (∀ v ∈ e.2.1.map Prod.fst, v = true) ∧
      List.Forall₂ (fun x => Γ.Good [] x.1) (pok e.1) e.2.1)) → End (((a, N), ρ), t))
include h0 hv hb ho fin
theorem early_le (p : World (Two RG fun _ : X => Y) V α) {n : ℕ} (k : Law.Calls o p n) {N t}
    {u : (τ × Tab fun _ : X => Y) × Tab V} (I : Inv Γ E μ ν pok bad N t u.1.2 u.2) :
    realM Γ E μ ν l win p u ≤ idealM Γ E μ ν pok l End p N t u + n * ε := by
  induction p generalizing n N t u with
  | ret a =>
    refine le_trans ?_ le_self_add
    show mean (lawWith _ (_ <$> _) _) _ ≤ mean (lawWith _ (Prog.serve _ (_ <$> _) _) _) _
    rw [← System.checks_fst true (l a) (t := t) (I.sim ▸ h0), serve_map, mean_lawWith_map, mean_lawWith_map, mean_lawWith_map]
    refine mean_mono _ fun r m => ind_mono fun ⟨ok, w⟩ => fin _ _ _ _ w ok ((Classical.em _).imp id fun nf => ?_)
    obtain ⟨e, pin, -, -, f⟩ := checks_run hv (l a) (I.sim ▸ h0) m
    rw [f, I.none, not_or, not_not] at nf
    exact ⟨nf.2, fun x mx => ⟨(I.read x mx).2, fun s => ⟨all_true (fun _ _ _ => Pin.eq u.1) pin
      ((I.read x mx).1.mono id e.1).2 s ok, (I.read x mx).1.1.resolve_left nf.1⟩⟩⟩
  | draw q f ih =>
    show mean (PMF.bind _ _) _ ≤ mean (PMF.bind _ _) _ + _
    rw [mean_bind, mean_bind, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b (k b hb) I
  | ask c f ih =>
    have le : ((n - (o c).toNat : ℕ) : ℝ≥0∞) * ε ≤ n * ε := mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le ..)) _
    rw [idealM_ask]
    rcases c with (g | x) | z
    · simp only [early, serve_map, serve_call, System.idealHost, mean_lawWith_map, lawWith_call]
      rw [realM_ask, ← mean_add_const]
      refine mean_mono _ fun r m => (ih r.1 (k.2 _) (N := N) (t := t) ?_).trans (add_le_add le_rfl le)
      obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
      exact I
    · have tail (ρ t) (u : (τ × Tab fun _ : X => Y) × Tab V) (I : Inv Γ E μ ν pok bad N t u.1.2 u.2) (rd : Read Γ E μ ν pok t u.2 x ρ)
          (old : ∀ γ, u.1.2 x = some γ → ¬ bad x (ρ.filterMap (·.2)) γ) : realM Γ E μ ν l win (.ask (.inl (.inr x)) f) u ≤
          mean (rh (rh E fun _ : X => μ) ν (.inl (.inr x)) u) (fun r =>
            idealM Γ E μ ν pok l End (f r.1) ((x, ρ, r.1) :: N) t r.2) + n * ε := by
        rw [realM_ask]
        refine (mean_le_add_bad _ (B := fun r => bad x (ρ.filterMap (·.2)) r.1) (fun _ => mean_ind_le_one ..) fun r m nb =>
          ih r.1 (k.2 _) (N := (x, ρ, r.1) :: N) (t := t) ?_).trans ?_
        · obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
          obtain ⟨a, ma, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
          refine ⟨I.sim, I.none, List.forall_mem_cons.2 ⟨⟨rd, nb⟩, I.read⟩, fun y γ e => ?_⟩
          rw [show a.2 = _ from (mem_ro (fun _ => μ) ma).1] at e
          by_cases q : y = x
          · subst q; simp only [update_self, Option.some.injEq] at e; exact ⟨(y, ρ, a.1), by simp, e ▸ nb⟩
          · simp only [update_of_ne q] at e; simpa [Ne.symm q] using I.table y γ e
        · rw [mean_add_const, add_assoc]
          refine add_le_add le_rfl (le_trans (add_le_add le_rfl (?_ : _ ≤ ε)) ?_)
          · rw [rh_inl, rh_inr, mean_map, mean_map]
            rcases h : u.1.2 x with _ | w
            · rw [ro_none _ h, mean_map]; exact hb _ _
            · rw [ro_some _ h, mean_pure, ind_neg (old w h)]; exact zero_le
          · have := k.1
            rw [ho, Bool.toNat_true] at this ⊢
            rw [← add_one_mul, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
      simp only [early, serve_seq, mean_lawWith_seq, serve_call, serve_pure, System.idealHost, mean_lawWith_map, lawWith_call,
        mean_lawWith_pure]
      rcases fd : N.find? (·.1 = x) with _ | e
      · rw [realM_idle Γ E μ ν l win (verdicts_left (Γ := Γ) (pok x)), ← System.checks_fst true (pok x) (t := t) (I.sim ▸ h0),
          mean_lawWith_map, show (N.find? (·.1 = x)).elim (checks (pok x)) _ = checks (pok x) by rw [fd]; rfl, ← mean_add_const]
        refine mean_mono _ fun r m => ?_
        obtain ⟨e, pin, a, b, fl⟩ := checks_run hv (pok x) (I.sim ▸ h0) m
        refine tail r.1.1 r.1.2 r.2 (e.2 ▸ I.mono a b (fun h => fl.2 (.inl h)) e.1)
          ⟨(Classical.em _).imp id fun nf => not_not.1 fun q => nf (fl.2 (.inr (I.none ▸ q))), pin⟩ fun γ q => ?_
        rw [e.2] at q; simpa [fd] using I.table x γ q
      · have m := List.mem_of_find?_eq_some fd
        have q : e.1 = x := by simpa using List.find?_some fd
        rw [show (N.find? (·.1 = x)).elim (checks (pok x)) _ = pure e.2.1 by rw [fd]; rfl, serve_pure, mean_lawWith_pure]
        exact tail e.2.1 t u I (q ▸ (I.read e m).1) fun γ q => by simpa [fd] using I.table x γ q
    · simp only [early, serve_map, serve_call, mean_lawWith_map]
      rw [realM_ask, ← lawWith_call (h := rh (rh E fun _ : X => μ) ν), ← System.hash_fst true z (t := t) (I.sim ▸ h0), mean_lawWith_map, ← mean_add_const]
      refine mean_mono _ fun r m => (ih r.1.1 (k.2 _) (N := N) (t := r.1.2) ?_).trans (add_le_add le_rfl le)
      have kp := lawWith_leaves (Γ.step true (.hash z) t) u r m
      have rn := rom_run (own_left _) m
      exact rn.2 ▸ I.mono kp.1 kp.2.1 (fun h => kp.2.2.2.1 ▸ h) rn.1
omit h0 hv hb ho fin
theorem rom_eq (E : Env G RG) : (rom (Core.beside E (.random fun _ : X => μ)) ν).answer = rh (rh E.answer fun _ : X => μ) ν := by
  funext c u; rcases c with (g | x) | z <;> rfl
theorem wins_early (E : Env G RG) (h0 : ∀ z, Γ.set Γ.start z = none) (hv : ∀ s π, NoDraw (Γ.verify s π)) {ε : ℝ} (e0 : 0 ≤ ε)
    (hb : ∀ x ws, mean μ (fun γ => ind (bad x ws γ)) ≤ .ofReal ε) (ho : ∀ x, o (.inl (.inr x)) = true)
    {B : World (Two RG fun _ : X => Y) V α} {n : ℕ} (k : Law.Calls o B n) {seen : α → X → Y → Prop}
    (hs : Leaves (fun r => ∀ x γ, seen r.1 x γ → ∃ ρ, (x, ρ, γ) ∈ r.2) (B.serve (early (W := W) (K := K) pok) []))
    {sus : α → List W → List Br} {holds : Br → Prop}
    (h : ∀ a (w : List {x : S × W // rel x.1 x.2}) (ks : List W), w.map (·.1.1) = (l a).map (·.1) → w.map (·.1.2) ⊆ ks → win a →
      (∀ x γ, seen a x γ → pok x ⊆ l a → ∃ v : List {x : S × W // rel x.1 x.2}, v.map (·.1.1) = (pok x).map (·.1) ∧
        v.map (·.1.2) ⊆ ks ∧ ¬ bad x (v.map (·.1.2)) γ) → ∃ b ∈ sus a ks, holds b) :
    wins Γ (rom (Core.beside E (.random fun _ => μ)) ν) B l win ≤
      Γ.simExt (rom (Core.beside E (.random fun _ => μ)) ν) (earlyExtractor pok B l) + n * ε +
      (rom (Core.beside E (.random fun _ => μ)) ν).Pr ((·.isSome) <$> earlyFinder Γ pok B l sus holds) := by
  let End : ((α × Asked X W Y) × List (Bool × Option W)) × Γ.State → Prop := fun r =>
    (∀ x γ, seen r.1.1.1 x γ → ∃ ρ, (x, ρ, γ) ∈ r.1.1.2) → r.2.failed ∨
      ((sus r.1.1.1 ((r.1.2 ++ r.1.1.2.flatMap (·.2.1)).filterMap (·.2))).find? holds).isSome
  have one : wins Γ (rom (Core.beside E (.random fun _ => μ)) ν) B l win ≤
      (rom (Core.beside E (.random fun _ => μ)) ν).Pr (End <$> Γ.ideal true (earlyExtractor pok B l)) + n * ε := by
    rw [show wins Γ _ B l win = (rom (Core.beside E (.random fun _ => μ)) ν).Pr ((fun r => (∀ v ∈ r.2, v = true) ∧ win r.1) <$> (B >>= fun a => (a, ·) <$> Γ.verdicts (l a))) by
      simp [wins], Env.pr_eq_mean, Env.pr_eq_mean]
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_ind_le_one ..) (by positivity) ?_
    rw [← mean_add_const, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    refine mean_mono _ fun u hu => ?_
    rw [mean_lawWith_map, mean_lawWith_map, rom_eq]
    refine early_le (E := E.answer) (u := u) (bad := bad) (End := End) h0 hv hb ho l (fun a N ρ t w ok r s => r.imp id fun ⟨g, r⟩ => ?_) B k
      ⟨rfl, rfl, nofun, fun x γ e => ?_⟩
    · obtain ⟨w', e1, e2⟩ := witnesses g ok
      obtain ⟨b, m, hb⟩ := h a w' ((ρ ++ N.flatMap (·.2.1)).filterMap (·.2)) e1 (by simp [e2]) w fun x γ sn sub => by
        obtain ⟨ρ', m⟩ := s x γ sn
        obtain ⟨v, f1, f2⟩ := witnesses ((r _ m).2 sub).2 ((r _ m).2 sub).1
        refine ⟨v, f1, f2 ▸ List.filterMap_subset _ fun y my => ?_, f2 ▸ (r _ m).1⟩
        exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, my⟩)
      exact List.find?_isSome.2 ⟨b, m, by simpa using hb⟩
    · obtain ⟨_, hs', rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      obtain ⟨_, _, hs'⟩ := (PMF.mem_support_bind_iff ..).1 hs'
      obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs'
      obtain rfl := (PMF.mem_support_pure_iff ..).1 m
      cases e
  refine one.trans ?_
  rw [add_right_comm (Γ.simExt _ _), earlyFinder, Functor.map_map]
  refine add_le_add (pr_le_add_leaves _ (leaves_mono
    (leaves_served (A := fun r : (α × Asked X W Y) × List (Bool × Option W) => ∀ x γ, seen r.1.1 x γ → ∃ ρ, (x, ρ, γ) ∈ r.1.2)
      (Hop.leaves_bind hs fun _ h => Hop.leaves_map _ fun _ => h) _ _) fun _ s e => e s)) le_rfl
theorem early_calls {o' : Try (G ⊕ X) Z S P → Bool} {x : X} {a : ℕ}
    (h : Law.Calls o' (checks (pok x) : Trier (Two RG fun _ : X => Y) V S W P K _) a) (N) :
    Law.Calls o' (early (RG := RG) (V := V) (Y := Y) (W := W) (K := K) pok (.inl (.inr x)) N) (a + (o' (.other (.inr x))).toNat) := by
  refine Hop.calls_add ?_ fun _ => ⟨le_rfl, fun _ => trivial⟩
  cases N.find? (·.1 = x)
  · exact h
  · trivial
theorem early_step (pok : X → List (S × P)) (m : ℕ) (hm : ∀ x, (pok x).length ≤ m) (ho : ∀ x, o (.inl (.inr x)) = true) (c N) :
    (early (RG := RG) (V := V) (Y := Y) (W := W) (K := K) pok c N).Fits c.isRight.toNat 0 (m * (o c).toNat) ∧
      (∀ o' : Try (G ⊕ X) Z S P → Bool, (∀ g, o' (.other g) = false) → (∀ z, o' (.hash z) = false) → (∀ s π, o' (.check s π) = false) →
        Law.Calls o' (early (RG := RG) (V := V) (Y := Y) (W := W) (K := K) pok c N) 0) ∧
      ∀ o, Law.Calls (Try.others o) (early (RG := RG) (V := V) (Y := Y) (W := W) (K := K) pok c N) (Sum.elim o (fun _ => false) c).toNat := by
  rcases c with (g | x) | z
  · exact ⟨((Trier.Fits.other _).map _).mono le_rfl le_rfl zero_le, fun _ a _ _ => ⟨by simp [a], fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact ⟨⟨early_calls (Trier.Fits.checks _).1 N, early_calls (Trier.Fits.checks _).2.1 N,
      Law.calls_mono (early_calls (Trier.Fits.checks _).2.2 N) (by simpa [ho] using hm x)⟩,
      fun _ a _ b => Law.calls_mono (early_calls (checks_guesses b _) N) (by simp [a]),
      fun _ => Law.calls_mono (early_calls (checks_others _) N) (zero_add _).le⟩
  · exact ⟨((Trier.Fits.hash _).map _).mono le_rfl le_rfl zero_le, fun _ _ a _ => ⟨by simp [a], fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem early_costs {β : Type} {B : World (Two RG fun _ : X => Y) V β} {B' : World (Two RG fun _ : X => Y) V α} {size : β → ℕ}
    {sus : α → List W → List Br} {holds : Br → Prop} {n m q' : ℕ} (hm : ∀ x, (pok x).length ≤ m)
    (ho : ∀ x, o (.inl (.inr x)) = true) (h0 : Law.Calls o B' q') (h1 : ∀ q, Law.Calls Sum.isRight B q → Law.Calls Sum.isRight B' q)
    (h2 : ∀ p, Leaves (size · ≤ p) B → Leaves (fun a => (l a).length ≤ p) B')
    (h3 : ∀ o k, Law.Calls (Sum.elim o fun _ => false) B k → Law.Calls (Sum.elim o fun _ => false) B' (k + n)) :
    FinderCosts Γ B size (m * q') (earlyExtractor pok B' l : Trier _ V S W P K _) (earlyFinder Γ pok B' l sus holds) n := by
  intro q p hq hp
  have st := early_step (RG := RG) (V := V) (Y := Y) (W := W) (K := K) pok m hm ho
  have f : (earlyExtractor pok B' l : Trier _ V S W P K _).Fits q 0 (p + m * q') :=
    ⟨Hop.calls_add (m := 0) (calls_serve_le (fun c N => (st c N).1.1) (h1 q hq) _) fun a => Law.calls_map.2 (Trier.Fits.checks _).1,
      Hop.calls_add (n := 0) (m := 0) (calls_serve_zero (fun c N => (st c N).1.2.1) _ _) fun a => Law.calls_map.2 (Trier.Fits.checks _).2.1,
      add_comm p _ ▸ calls_bind_leaves (calls_serve_one (fun c N => (st c N).1.2.2) h0 _) (leaves_served (h2 p hp) _ _) fun a le =>
        Law.calls_map.2 (Law.calls_mono (Trier.Fits.checks (l a.1)).2.2 le)⟩
  exact ⟨f, Hop.calls_add (n := 0) (m := 0) (calls_serve_zero (fun c N => (st c N).2.1 _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl) _ _)
      fun a => Law.calls_map.2 (checks_guesses (fun _ _ => rfl) _),
    fun g np nv ns lw => Law.calls_map.2 (by simpa using lw.ideal_calls true f), fun o k hk => Law.calls_map.2 (Γ.ideal_others true
      (Hop.calls_add (m := 0) (calls_serve_le (fun c N => (st c N).2.2 o) (h3 o k hk) _) fun a => Law.calls_map.2 (checks_others _)))⟩
end Vrf.Transparency.Game
