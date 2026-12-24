import Vrf.Ring.Quantum.Proof.HonestRare
/-! # Parts 3 and 4: the sums -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open Quantum (Tabled)
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y α τ : Type} {S : Scheme W K X M V} {U : ℕ} (L : S.Listed) [Fintype K] [Nonempty K]

/-! ## The judge as a player -/
abbrev Log (Y : Type) (U : ℕ) := ((L.vrf Y).system U false).Log
def bareHost : (c : L.Call' Y U) → (Fin U → V) × (Fin U → K) → Prog _ (S.Hashes Y) (L.Reply c × (Fin U → V) × (Fin U → K)) :=
  ((L.vrf Y).system U false).bare.host
theorem judged_eq {last : (Fin U → V) → α × Log L Y U → Prog _ (L.Reply (Y := Y) (U := U)) Prop} {win : ((L.vrf Y).system U false).Goal α}
    (e : ∀ pk k a l, Prod.fst <$> (last pk (a, l)).serve (bareHost L) (pk, k) = win a (pk, k, l))
    (A : L.Player Y U α) (E) : ((L.vrf Y).system U false).chance E win A =
      ((L.vrf Y).system U false).real E fun pk => (A pk).serve L.noting [] >>= last pk := by
  have step (x : L.Call' Y U) (pk k) (l : Log L Y U) : ∃ (p : Prog _ (S.Hashes Y) (L.Reply x × (Fin U → K))) (nt : L.Reply x → Log L Y U),
      ((L.vrf Y).system U false).host x (pk, k, l) = (fun r => (r.1, pk, r.2, nt r.1)) <$> p ∧
      (L.noting x l).serve (bareHost L) (pk, k) = (fun r => ((r.1, nt r.1), pk, r.2)) <$> p := by
    rcases x with x | x | x | p
    · exact ⟨(·, k) <$> call x, fun _ => l, rfl, rfl⟩
    · refine ⟨(·, k) <$> ((L.vrf Y).system U false).output pk x k, fun r => ⟨.output x, r⟩ :: l, by rw [Functor.map_map]; rfl, ?_⟩
      rw [Listed.noting, serve_map, serve_call]
      exacts [(Functor.map_map ..).trans (by rw [Functor.map_map]), nofun]
    · refine ⟨((L.vrf Y).system U false).act pk x k, fun r => ⟨.act x, r⟩ :: l, rfl, ?_⟩
      rw [Listed.noting, serve_map, serve_call]
      exacts [Functor.map_map .., nofun]
    · exact p.elim
  have key (pk) (p : Prog _ (L.Reply (Y := Y) (U := U)) α) : ∀ k l, p.serve ((L.vrf Y).system U false).host (pk, k, l) >>= (fun r => win r.1 r.2) =
      Prod.fst <$> (p.serve L.noting l >>= last pk).serve (bareHost L) (pk, k) := by
    induction p using Prog.induction_do with
    | hp a => exact fun k l => (e pk k a l).symm
    | hs _ d f ih => exact fun k l => congrArg (Prog.draw d) (funext fun b => ih b k l)
    | hc x f ih =>
      intro k l
      obtain ⟨p, nt, e, e'⟩ := step x pk k l
      simp only [serve_seq, serve_call, LawfulMonad.bind_assoc, _root_.map_bind, e, e', bind_map_left] at ih ⊢
      simp only [ih]
  refine congrArg E.Pr ?_
  refine (bind_map_left ..).trans (Eq.trans (bind_congr fun y => ?_) (bind_map_left ..).symm)
  exact (key y.1 _ y.2 []).trans (bind_pure_comp ..).symm
theorem serve_up (p : Prog _ (S.Hashes Y) α) (y) : (up p : Prog _ (L.Reply (Y := Y) (U := U)) α).serve (bareHost L) y = (·, y) <$> p := by
  rw [up, serve_via]; exact (serve_still (fun x => call x) p y).trans (by rw [via_self])
theorem forges_eq (A : L.Player Y U _) (E) : ((L.vrf Y).system U false).chance E (L.vrf Y).forges A =
    ((L.vrf Y).system U false).real E (L.forging A) :=
  judged_eq L (fun _ _ _ _ => by rw [serve_up, Functor.map_map]; exact id_map _) A E
theorem frames_eq (A : L.Player Y U _) (E) : ((L.vrf Y).system U false).chance E (L.vrf Y).frames A =
    ((L.vrf Y).system U false).real E (L.framing A) :=
  judged_eq L (fun _ _ _ _ => by
    simp only [serve_seq, serve_up, serve_call, bind_map_left, _root_.map_bind, serve_pure, map_pure]
    exact bind_congr fun v => bind_map_left ..) A E

/-! ## The ideal world -/
variable (T : S.Told) (g : (z : S.Z) → S.RZ z) (ω : W.Ω) (f : Fin U × Option X → V) (H : X × V → Y)
abbrev Made (T : S.Told) (U : ℕ) := T.τ × List (Fin U × S.St × S.T.Path)
/-- The run with its log. -/
abbrev story (p : Prog _ (L.Reply (Y := Y) (U := U)) α) :=
  lawWith (under (plain L (idealP g T ω) ω f H) L.noting) p ([], [], [], T.start, [])
theorem story_abs (p : Prog _ (L.Reply (Y := Y) (U := U)) α) (φ) :
    mean (lawWith (plain L (idealP g T ω) ω f H) p ([], [], T.start, [])) φ = mean (story L T g ω f H p) fun r => φ (r.1, r.2.2) := by
  rw [← lawWith_abs (h := under (plain L (idealP g T ω) ω f H) L.noting) Prod.snd (fun c u => ?_) p ([], [], [], T.start, []), mean_map]
  rcases c with c | c | c | p
  case inr.peek => exact p.elim
  all_goals simp only [under, Listed.noting, lawWith_map, lawWith_call, PMF.map_comp]; exact PMF.map_id _
/-- A simulated statement comes from a request that counts as carried out. -/
theorem story_served (p : Prog _ (L.Reply (Y := Y) (U := U)) α) : ∀ r ∈ (story L T g ω f H p).support, ∀ e ∈ r.2.2.2.2.2, ∃ l g',
    (.prove e.1 l e.2.1.x e.2.1.m (), true) ∈ Core.System.acts r.2.1 ∧ L.ring l = some g' ∧ e.2.1.root = (S.T.root g').val ω ∧
      e.2.1.v = f (e.1, some e.2.1.x) := by
  refine lawWith_inv (Inv := fun u : Log L Y U × Mid U X (Made T U) => ∀ e ∈ u.2.2.2.2, ∃ l g',
    (.prove e.1 l e.2.1.x e.2.1.m (), true) ∈ Core.System.acts u.1 ∧ L.ring l = some g' ∧ e.2.1.root = (S.T.root g').val ω ∧
      e.2.1.v = f (e.1, some e.2.1.x)) (fun c u i r hr => ?_) _ (s := ([], [], [], T.start, [])) nofun
  have old (b) (e) (he : e ∈ u.2.2.2.2) : ∃ l g', (.prove e.1 l e.2.1.x e.2.1.m (), true) ∈ b :: Core.System.acts u.1 ∧
      L.ring l = some g' ∧ e.2.1.root = (S.T.root g').val ω ∧ e.2.1.v = f (e.1, some e.2.1.x) :=
    let ⟨l, g', h, h'⟩ := i e he; ⟨l, g', List.mem_cons_of_mem _ h, h'⟩
  rcases c with ((z | z) | a) | e | ⟨j, l, x, m, a⟩ | j | p <;>
    simp only [under, Listed.noting, lawWith_map, lawWith_call, plain, model, PMF.pure_map] at hr
  case inr.act.prove =>
    split at hr
    · rcases e' : L.ring l with _ | g' <;> simp only [e', Option.elim, PMF.pure_map, idealP, PMF.map_comp] at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact old _
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        intro e he
        rcases List.mem_append.1 he with he | he
        · exact old _ e he
        · obtain rfl := List.mem_singleton.1 he
          exact ⟨l, g', List.mem_cons_self, e', rfl, rfl⟩
    · simp only [PMF.pure_map] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact old _
  case inr.act.corrupt => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact old _
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact i
def stm (u : S.Sub) : S.St := ⟨(S.T.root u.ring).val ω, u.x, u.m, u.v⟩
/-- The verdict on a statement. -/
def verdict (t : Made T U) (s : S.St) (π : S.Pf) : PMF Bool := fixed ((idealP g T ω).ask t) (S.Γ.verify (s, (S.inst s).val ω) π)
theorem law_up (p : Prog _ (S.Hashes Y) α) (s : Mid U X (Made T U)) : lawWith (plain L (idealP g T ω) ω f H) (up p) s =
    (fixed (tab ω ((idealP g T ω).ask s.2.2) H) p).map (·, s) := by
  rw [up, lawWith_via]
  exact Core.Proof.lawWith_fixedAt (fun c => by rw [lawWith_call]; rcases c with (z | z) | a <;> rfl) p
theorem check_law (t : Made T U) (c : (L.vrf Y).Claim) : fixed (tab ω ((idealP g T ω).ask t) H) ((L.vrf Y).check c) =
    (L.sub c).elim (.pure none) fun u => (verdict T g ω t (stm ω u) u.π).map fun ok => if ok then some (H (u.x, u.v)) else none := by
  obtain ⟨l, x, m, π⟩ := c
  simp only [Core.Ring.check, Listed.sub]
  rcases L.ring l with _ | g'
  · rfl
  rcases π with _ | ⟨v, π⟩
  · rfl
  simp only [Math.fixed_seq, tab_up, base_up, PMF.pure_bind, Scheme.verify, fixed_own, Option.bind_some, Option.map_some, Option.elim]
  refine congrArg _ (funext fun ok => ?_)
  cases ok <;> rfl
/-- The chance that the liar wins from the end of a run. -/
def lie (t : Made T U) (s : S.St) (π : S.Pf) : ℝ≥0∞ := mean (verdict T g ω t s π) fun ok =>
  ind (ok = true ∧ s ∉ (t.2.map (·.2.1)).reverse ∧ ¬ ∃ w, S.rel (s, (S.inst s).val ω) w)
variable [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
theorem lies_eq (hT : T.Lifts) (c claim) (A : L.Player Y U α) : T.lies (outerHash X V Y) (.fixed g) (L.forger c claim A) =
    across W fun ω H => mean (unif (Fin U × Option X → V)) fun f => mean (story L T g ω f H (A fun i => f (i, none))) fun r =>
      (L.sub (claim r.1)).elim (lie T g ω r.2.2.2.2 c.1 c.2) fun u => lie T g ω r.2.2.2.2 (stm ω u) u.π := by
  rw [Told.lies, wide_pr]; congr 1; funext ω H
  rw [Math.fixed_seq, mean_bind, fixed_serve, Listed.forger, plays_eq, mean_lawWith_seq, mean_lawWith_seq]
  refine (mean_lawWith_sample ..).trans (congrArg _ (funext fun f => ?_))
  refine ((liar_ideal g L T ω H hT f).law A (T.start, []) _).trans ((story_abs ..).trans (congrArg _ (funext fun r => ?_)))
  have fin (s π) : mean (fixed (Math.join (Math.join (W.g ω) H) g) do
      let x ← S.full (RG := Outs X V Y) s
      let ok ← own ((S.Γ.verify x π).via (T.ask (fun _ => none) r.2.2.2.2.1))
      pure (ok = true ∧ s ∉ (r.2.2.2.2.2.map (·.2.1)).reverse ∧ ¬ ∃ w, S.rel x w)) ind = lie T g ω r.2.2.2.2 s π := by
    simp only [Math.fixed_seq, fixed_full, PMF.pure_bind, fixed_own, mean_bind, Math.fixed_pure, mean_pure]
    rw [fixed_via fun z => Hop.fixed_eval g (ask_noDraw T hT _ _ z)]; rfl
  dsimp only
  cases L.sub (claim r.1) with
  | none => exact (mean_pure ..).trans (fin ..)
  | some u =>
    simp only [Option.elim, mean_lawWith_map]
    erw [calc_at ω fun z => ((liar_ideal g L T ω H hT f).oracle r.2.2.2.2 (.inl (.inl z))), mean_pure]
    exact fin ..
omit [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
theorem sub_eq {c : (L.vrf Y).Claim} {u} (e : L.sub c = some u) : L.ring c.1 = some u.ring ∧ u.x = c.2.1 ∧ u.m = c.2.2.1 := by
  obtain ⟨g', h, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨h, rfl, rfl⟩
omit [Fintype K] [Nonempty K] [Nonempty V] in
theorem across_le {φ ψ : W.Ω → (X × V → Y) → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (one : ∀ ω H, ψ ω H ≤ 1)
    (h : ∀ ω, mean (unif (X × V → Y)) (φ ω) ≤ mean (unif (X × V → Y)) (ψ ω) + .ofReal c) : across W φ ≤ across W ψ + c :=
  toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ (one _)) hc ((mean_mono _ fun ω _ => h ω).trans (mean_add_const ..).le)
omit [Fintype X] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y] in
theorem lie_le_one (o : Option S.Sub) (t : Made T U) (c : S.St × S.Pf) :
    o.elim (lie T g ω t c.1 c.2) (fun u => lie T g ω t (stm ω u) u.π) ≤ 1 := by cases o <;> exact mean_ind_le_one ..

theorem forge_ideal (hT : T.Lifts) (R : L.Read) (c) (A : L.Player Y U _) {E₀} (hE : Tabled E₀ all) :
    tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.teller T (L.forging A)) ≤
      T.lies (outerHash X V Y) E₀ (L.forger c id A) + U * Fintype.card K / Fintype.card V := by
  refine (rep_by _ _).le (rep_wide _ _) (fun g => ?_) hE
  refine (tellIdeal_eq g L T _ hT).trans_le (le_trans ?_ (add_le_add (lies_eq L T g hT c id A).ge le_rfl))
  refine across_le (by positivity) (fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => lie_le_one ..) fun ω => ?_
  rw [← mean_add_const]; refine mean_mono _ fun H _ => ?_
  refine le_trans ?_ ((mean_add ..).trans_le (add_le_add le_rfl (rare_key (S := S) ω)))
  refine mean_mono _ fun f _ => ?_
  rw [yes, Listed.forging, mean_lawWith_seq, mean_lawWith_serve, ← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  simp only [law_up, Core.Ring.forges, Math.fixed_seq, mean_map, mean_bind, Math.fixed_pure, mean_pure, id]
  erw [check_law]
  rcases e : L.sub r.1 with _ | u
  · simp [ind]
  obtain ⟨e₁, e₂, e₃⟩ := sub_eq L e
  simp only [Option.elim, mean_map, lie, ← mean_add_const]
  refine mean_mono _ fun ok _ => le_trans (ind_mono fun ⟨a, b, new⟩ => ?_) (ind_or_le ..)
  by_cases w : ∃ w, S.rel (stm ω u, (S.inst (stm ω u)).val ω) w
  · obtain ⟨w, hw⟩ := w
    obtain ⟨i, hi⟩ := (b _ ((L.keys _ _ e₁ _).1 (R.closed ω _ _ _ (S.sound ω _ w hw).1))).1
    exact .inr ⟨i, _, hi.symm⟩
  · refine .inl ⟨by by_contra n; simp [n] at a, fun m => ?_, w⟩
    obtain ⟨y, hy, s⟩ := List.mem_map.1 (List.mem_reverse.1 m)
    obtain ⟨l, g', h1, h2, h3, -⟩ := story_served L T g ω f H _ r hr y hy
    rw [s] at h1 h3
    obtain rfl := R.one ω _ _ _ _ e₁ h2 h3
    exact new y.1 () (by rw [← e₂, ← e₃]; exact h1)
omit [Fintype Y] [Nonempty Y] in
theorem rare_table (A : L.Player Y U α) (pt : α → Fin U × X) {n} (hn : Sends Sum.isLeft A n) :
    mean (unif (Fin U × Option X → V)) (fun f => mean (lawWith (plain L (idealP g T ω) ω f H) (A fun i => f (i, none)) ([], [], T.start, []))
      fun r => ind (f ((pt r.1).1, some (pt r.1).2) ∈ rare (S := S) ω (pt r.1) fun e => f (e.1, some e.2))) ≤
      .ofReal ((n + 1) * (Fintype.card K + U) / Fintype.card V) := by
  refine (split_table fun pk f => mean (lawWith (model L (idealP g T ω) ω pk f (fun e => H (e.2, f e)) fun _ => H)
    (A pk) ([], [], T.start, [])) fun r => ind (f (pt r.1) ∈ rare (S := S) ω (pt r.1) f)).trans_le (mean_le _ fun pk _ => ?_)
  refine (rare_value L _ ω _ pk H _ pt (hn pk)).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [mul_div_assoc]
theorem frame_ideal (hT : T.Lifts) (one : L.One) (c) (A : L.Player Y U _) {q d h n} (hq : ∀ pk, Counted Sum.isLeft onOut 1 q d h (A pk))
    (hn : Sends Sum.isLeft A n) {E₀} (hE : Tabled E₀ all) :
    tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.teller T (L.framing A)) ≤ T.lies (outerHash X V Y) E₀ (L.forger c (·.2.2) A) +
      (Core.work q d (h + n + 1) ^ 2 / Fintype.card Y + (n + 1) * (Fintype.card K + U) / Fintype.card V) := by
  refine (rep_by _ _).le (rep_wide _ _) (fun g => ?_) hE
  refine (tellIdeal_eq g L T _ hT).trans_le (le_trans ?_ (add_le_add (lies_eq L T g hT c _ A).ge le_rfl))
  refine across_le (by positivity) (fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ => lie_le_one ..) fun ω => ?_
  let pt (f : Fin U × Option X → V) (a : Fin U × X × (L.vrf Y).Claim) : (X × V) × X × V :=
    ((L.sub a.2.2).elim (a.2.1, f (a.1, some a.2.1)) fun u => (u.x, u.v), a.2.1, f (a.1, some a.2.1))
  let run (H : X × V → Y) (f : Fin U × Option X → V) := lawWith (plain L (idealP g T ω) ω f H) (A fun i => f (i, none)) ([], [], T.start, [])
  have a : mean (unif (X × V → Y)) (fun H => mean (unif (Fin U × Option X → V)) fun f => mean (run H f) fun r =>
      ind ((pt f r.1).1 ≠ (pt f r.1).2 ∧ H (pt f r.1).1 = H (pt f r.1).2)) ≤ .ofReal (Core.work q d (h + n + 1) ^ 2 / Fintype.card Y) :=
    (mean_comm ..).trans_le (mean_le _ fun f _ => outer_collision L _ ω _ f _ (pt f) (hq _) (hn _))
  have b : mean (unif (X × V → Y)) (fun H => mean (unif (Fin U × Option X → V)) fun f => mean (run H f) fun r =>
      ind (f (r.1.1, some r.1.2.1) ∈ rare (S := S) ω (r.1.1, r.1.2.1) fun e => f (e.1, some e.2))) ≤ _ :=
    mean_le _ fun H _ => rare_table L T g ω H A (fun a => (a.1, a.2.1)) hn
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add a b))
  simp only [← mean_add, run, story_abs]
  refine mean_mono _ fun H _ => mean_mono _ fun f _ => ?_
  rw [yes, Listed.framing, mean_lawWith_seq, mean_lawWith_serve]
  refine mean_mono _ fun r hr => ?_
  have served := story_served L T g ω f H _ r hr
  obtain ⟨⟨i, x, cl⟩, log, s⟩ := r
  simp only [mean_lawWith_seq, law_up, mean_map, lawWith_call]
  erw [check_law]
  simp only [plain, model, mean_pure, lawWith_pure, pt]
  rcases e : L.sub cl with _ | u
  · simp [ind]
  obtain ⟨e₁, e₂, e₃⟩ := sub_eq L e
  simp only [Option.elim, mean_map, lie, ← mean_add_const]
  refine mean_mono _ fun ok _ => le_trans (ind_mono fun ⟨a, b, _, new⟩ => ?_) ((ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..)))
  have ok' : ok = true := by by_contra n; simp [n] at a
  rw [if_pos ok'] at b
  by_cases same : (u.x, u.v) = (x, f (i, some x))
  swap; · exact .inr (.inl ⟨same, Option.some.inj b⟩)
  obtain ⟨rfl, hv⟩ := Prod.mk.inj same
  by_cases w : ∃ w, S.rel (stm ω u, (S.inst (stm ω u)).val ω) w
  · obtain ⟨w, hw⟩ := w
    exact .inr (.inr (.inl ⟨_, (S.sound ω _ w hw).2.trans hv⟩))
  by_cases m : stm ω u ∈ (s.2.2.2.map (·.2.1)).reverse
  swap; · exact .inl ⟨ok', m, w⟩
  obtain ⟨y, hy, s⟩ := List.mem_map.1 (List.mem_reverse.1 m)
  obtain ⟨l, g', h1, h2, h3, h4⟩ := served y hy
  rw [s] at h1 h3 h4
  obtain rfl := one ω _ _ _ _ e₁ h2 h3
  refine .inr (.inr (.inr ⟨y.1, fun e => new e₂ () ?_, h4.symm.trans hv⟩))
  rw [← e₂, ← e₃, ← show y.1 = i from e]; exact h1

/-! ## The claims -/
omit [Fintype X] in
theorem told_still (hT : T.Lifts) : (L.told T Y U).Still (unif Y) 1 := by
  have plain {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R β} {k : (x : Q) → Prog Q' R' (R x)} {j}
      (u : Reads all all p j) (hk : ∀ x, Reads all all (k x) 1) : Reads all all (p.via k) j := by simpa using reads_via (k := 1) u hk
  have one {Q : Type} {R : Q → Type} (x : Q) : Reads all all (call x : Prog Q R _) 1 := reads_call rfl le_rfl
  have up' {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R β} (u : Reads all all p 1) :
      Reads all all (up p : Prog _ (Two R R') β) 1 := plain u fun _ => one _
  rintro (x | x) s hx
  swap; · cases hx
  have : ∃ f, Reads all all f 1 ∧ (L.told T Y U).oracle x s.2 = (·, s.2) <$> f := by
    rcases x with (z | z) | a
    · exact ⟨_, up' (up' (up' (one z))), rfl⟩
    · refine ⟨below Y (own (T.ask (fun _ => none) s.2.1 z)), up' (up' (plain ?_ fun _ => one _)), rfl⟩
      refine (reads_via (k := 1) (hT s.2.1 z).2 ?_).mono le_rfl
      rintro (z | t)
      exacts [one z, trivial]
    · refine ⟨_, ?_, rfl⟩
      cases s.2.2.find? (·.1 = a)
      exacts [up' (one _), trivial]
  obtain ⟨f, u, e⟩ := this
  refine ⟨_, (plain u ?_).plain, by simp only [Core.Ring.Blind.game, e, via_map, Functor.map_map]; rfl⟩
  rintro (c | c) <;> exact one _
theorem qBlinds : QBlinds := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ L T E₀ _ hT => ⟨told_still L T hT, fun A q d h n hE hq hn => by
  have a := two_errors L T A hT hE
  have b := ideal_told L T hT A hq hn hE
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))⟩
theorem qForge : QForge := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ L T E₀ _ c hT hE => ⟨fun R A => by
  have a := (abs_le.1 (two_errors L T (L.forging A) hT hE)).2
  have b := forge_ideal L T hT R c A hE
  rw [forges_eq]; linarith, fun one A q d h n hq hn => by
  have a := (abs_le.1 (two_errors L T (L.framing A) hT hE)).2
  have b := frame_ideal L T hT one c A hq hn hE
  rw [frames_eq]; linarith⟩
theorem honestMarks : HonestMarks := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => played_mark, fun _ _ _ _ _ _ _ _ hE => Normal.tabled_beside hE _⟩
theorem honestBound : HonestBound := by
  rintro W K X M V _ _ _ _ _ S L T E₀ ε b nv ⟨c⟩ hT hE ver hε hb Y _ _ U q d h q' d' h' n
  have tb : Tabled (outerHash X V Y) all := Quantum.Lifting.tabled_random _ _
  have B := qBlinds W K X M V Y S L T E₀ U hT
  have G := qForge W K X M V Y S L T E₀ U c hT hE
  refine ⟨B.1, fun A u v => ?_, fun R A u => ?_, fun one A u v => ?_⟩
  · have := B.2 A q' d' h' n hE v u.2
    have := hε _ _ _ _ q d h n tb (asker_fits L u.1 (act_calls L u.2))
    unfold Listed.hides at *; linarith
  · have := G.1 R A
    have := hε _ _ _ _ q d _ n tb (forging_fits L ver u.1 u.2)
    have := hb _ _ _ _ q d h n tb (forger_fits L c id u.1 (act_calls L u.2))
    unfold Listed.hides at *; linarith
  · have := G.2 one A q' d' h' n v u.2
    have := hε _ _ _ _ q d _ n tb (framing_fits L ver u.1 u.2)
    have := hb _ _ _ _ q d h n tb (forger_fits L c (·.2.2) u.1 (act_calls L u.2))
    unfold Listed.hides at *; linarith
end Vrf.Ring.QHonest
