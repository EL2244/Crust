import Vrf.Hash.Walk.Proof.Ideal
/-! From Core's test to the real host, and the bound on secrecy. -/
noncomputable section
namespace Vrf.Hash.Walk
open Classical Common Function Vrf.Core Vrf.Tape
open scoped ENNReal
variable {X Msg : Type} {s : Shape} (e : Point s.k (Key s) Msg ↪ X)
theorem fixed_serve {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (t : σ) : fixed g (p.serve h t) = lawWith (fun x t => fixed g (h x t)) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw d k ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask x k ih => exact (fixed_bind g _ _).trans (by simp only [lawWith, ih])
theorem calls_of_le {Q α : Type} {R : Q → Type} {o o' : Q → Bool} (h : ∀ x, o x → o' x) {p : Prog Q R α} {n} (hp : Law.Calls o' p n) :
    Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (hp b hb)
  | ask x k ih =>
    have : (o x).toNat ≤ (o' x).toNat := by cases a : o x <;> simp [h x, a]
    exact ⟨this.trans hp.1, fun r => Law.calls_mono (ih r (hp.2 r)) (by omega)⟩
instance {k h κ} : Nonempty (Top k h κ) := by cases κ; exacts [⟨(0 : Node)⟩, ⟨fun _ _ => 0⟩]
@[reducible] def finiteMsg [Fintype X] : Fintype Msg :=
  .ofInjective (fun m => e (.output ⟨0, Classical.arbitrary _⟩ m 0)) fun _ _ a => by injection e.injective a
/-- Core's log and the challenged entries, from the record. -/
def log : Record e → (owner s e).Log
  | [] => []
  | ⟨.inr (.inl c), r⟩ :: l => ⟨c, r⟩ :: log l
  | _ :: l => log l
def asked : Record e → Set (owner s e).Entry
  | [] => ∅
  | ⟨.inr (.inr a), _⟩ :: l => insert a (asked l)
  | _ :: l => asked l
def verdict (u : Prop × Record e) : ℝ≥0∞ := ind (u.1 ∧ ∀ a ∈ asked e u.2, System.Fresh (log e u.2) a)
theorem mem_log {l : Record e} {c r} (h : ⟨.inr (.inl c), r⟩ ∈ l) : ⟨c, r⟩ ∈ log e l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact List.mem_cons_self
    · rcases x with ⟨_ | _ | _, _⟩
      exacts [ih h', List.mem_cons_of_mem _ (ih h'), ih h']
theorem mem_asked {l : Record e} {a r} (h : ⟨.inr (.inr a), r⟩ ∈ l) : a ∈ asked e l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · exact .inl rfl
    · rcases x with ⟨_ | _ | _, _⟩
      exacts [ih h', ih h', .inr (ih h')]

variable [Fintype Msg] (ω : World s X Msg) (b : Bool)
abbrev μ : (owner s e).Entry → PMF Node := fun _ => unif Node
theorem served (p : Prog _ (owner s e).Tests Prop) (l : Record e) (T) :
    mean (lawWith (fun x t => fixed (ω.hash e) ((owner s e).tested (μ e) b x t)) p
      ((fun _ => ω.pk e, fun _ => (ω.seed, ω.seed), log e l), asked e l, T))
      (fun r => ind (r.1 ∧ ∀ a ∈ r.2.2.1, System.Fresh r.2.1.2.2 a)) =
    mean (unif _) fun U => mean (run (real e ω (fill T U) b) p l) (verdict e) := by
  have ev (m) : fixed (ω.hash e) (eval s (oracle e) ω.seed (ω.pk e) m) = .pure (ω.O m) :=
    (sim_eval s (Sim.fixed _) (sim_oracle e _) ..).trans (congrArg _ (ω.eval_eq e m))
  have pv (m) : fixed (ω.hash e) (prove s (oracle e) ω.seed (ω.pk e) m) = .pure (ω.proof e m) :=
    (sim_prove s (Sim.fixed _) (sim_oracle e _) ..).trans (congrArg _ (ω.prove_eq e m))
  have pure' {β} (a : β) : fixed (ω.hash e) (pure a : Prog X (fun _ => Node) β) = .pure a := rfl
  have step (x l) (T : _ → Option Node) : (∃ a, x = .inr (.inr a) ∧ b = false ∧ T a = none) ∨
      ∀ U, fixed (ω.hash e) ((owner s e).tested (μ e) b x ((fun _ => ω.pk e, fun _ => (ω.seed, ω.seed), log e l), asked e l, T)) =
        let l' := ⟨x, real e ω (fill T U) b l x⟩ :: l
        .pure (real e ω (fill T U) b l x, (fun _ => ω.pk e, fun _ => (ω.seed, ω.seed), log e l'), asked e l', T) := by
    rcases x with x | (a | (⟨i, m, _⟩ | i) | p) | a
    · exact .inr fun _ => rfl
    · refine .inr fun _ => ?_
      simp only [System.tested, System.host, map_eq_bind_pure_comp, fixed_bind, ev, PMF.pure_bind, comp, pure']; rfl
    · refine .inr fun _ => ?_
      simp only [System.tested, System.host, map_eq_bind_pure_comp, fixed_bind, pv, PMF.pure_bind, comp, pure',
        update_eq_self_iff.2 rfl]; rfl
    · exact .inr fun _ => rfl
    · exact p.elim
    · simp only [System.tested, map_eq_bind_pure_comp, fixed_bind, ev, PMF.pure_bind, comp, pure']
      cases b
      · cases hT : T a with
        | none => exact .inl ⟨a, rfl, rfl, hT⟩
        | some v =>
          refine .inr fun U => ?_
          rw [if_neg (by simp)]
          simp only [Option.elim, fixed_bind, pure', PMF.pure_bind, comp, real, host, fill_some hT]
          rw [show ∀ i, @update _ _ i T a (some v) = T from fun _ => update_eq_self_iff.2 hT.symm]; rfl
      · exact .inr fun _ => by rw [if_pos (.inl rfl)]; rfl
  have fresh (a l T) (hT : T a = none) : fixed (ω.hash e) ((owner s e).tested (μ e) false (.inr (.inr a))
      ((fun _ => ω.pk e, fun _ => (ω.seed, ω.seed), log e l), asked e l, T)) = (unif Node).map fun v =>
        (some v, (fun _ => ω.pk e, fun _ => (ω.seed, ω.seed), log e l), insert a (asked e l), update T a (some v)) := by
    simp only [System.tested, map_eq_bind_pure_comp, fixed_bind, ev, PMF.pure_bind, comp, pure']
    rw [if_neg (by simp), hT]
    simp only [Option.elim, fixed_bind, sample, fixed, PMF.bind_pure, pure', PMF.map, comp_def]
    congr!
  induction p generalizing l T with
  | ret a => simp [lawWith, mean_run_ret, verdict]
  | draw d k ih => simp only [lawWith, mean_bind, ih, mean_run_draw]; exact mean_comm ..
  | ask x k ih =>
    simp only [lawWith, mean_bind, run_ask]
    rcases step x l T with ⟨a, rfl, rfl, hT⟩ | h
    · rw [fresh a l T hT, mean_map, mean_fill hT fun U => mean (run (real e ω U false) (k (real e ω U false l (.inr (.inr a))))
        (⟨_, real e ω U false l (.inr (.inr a))⟩ :: l)) (verdict e)]
      congr 1; funext v
      have (U : (owner s e).Entry → Node) : real e ω (fill (update T a (some v)) U) false l (.inr (.inr a)) = some v :=
        congrArg some (fill_some (update_self a (some v) T) U)
      simp only [this]
      exact ih (some v) (⟨.inr (.inr a), some v⟩ :: l) _
    · have same (U) : real e ω (fill T U) b l x = real e ω (fill T 0) b l x :=
        congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 (((h U).symm.trans (h 0)) ▸ (PMF.mem_support_pure_iff ..).2 rfl))
      simp only [h 0, mean_pure, same]
      exact ih _ (⟨x, _⟩ :: l) T

/-- The mean over all parts of a world. -/
def whole [Fintype X] (F : World s X Msg → ((owner s e).Entry → Node) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif _) fun seed => mean (unif _) fun salt => mean (unif _) fun g => mean (unif _) fun L => mean (unif _) fun S =>
    mean (unif _) fun I => mean (unif _) fun O => mean (unif _) fun U => F ⟨g, salt, L, seed, S, I, O⟩ U
theorem test_eq [Fintype X] (A : (owner s e).Tester) : (rom X).law (((owner s e).test (μ e) b).run A ()) True =
    whole e fun ω U => mean (run (real e ω U b) (A fun _ => ω.pk e) []) (verdict e) := by
  have one (g : X → Node) : mean (fixed g (((owner s e).test (μ e) b).run A ())) ind =
      mean (unif Node) fun seed => mean (unif Half) fun salt => let pk := keyI s (fun p => g (e p)) seed salt
        mean (lawWith (fun x t => fixed g ((owner s e).tested (μ e) b x t)) (A fun _ => pk)
          ((fun _ => pk, fun _ => (seed, seed), []), ∅, fun _ => none))
          fun r => ind (r.1 ∧ ∀ a ∈ r.2.2.1, System.Fresh r.2.1.2.2 a) := by
    have cons {β : Type} (a : β) (i : Fin 1) : (Fin.cons a Fin.elim0 : Fin 1 → β) i = a := by rw [Subsingleton.elim i 0]; rfl
    have pure' {β} (a : β) : fixed g (pure a : Prog X (fun _ => Node) β) = .pure a := rfl
    simp only [Quantum.Code.run, System.test, each, map_eq_bind_pure_comp, fixed_bind, fixed_serve, sample, fixed, PMF.bind_pure,
      show ∀ a b, fixed g _ = _ from sim_key s (Sim.fixed g) (sim_oracle e g), PMF.pure_bind, comp, pure', mean_bind, mean_pure, cons]
  rw [← mean_ind_true, rom, Env.law_random, lazy_eq_pi, ← unif_eq_pi, mean_bind, funext one, mean_comm]
  unfold whole
  refine congrArg (mean _) (funext fun seed => ?_); rw [mean_comm]; refine congrArg (mean _) (funext fun salt => ?_)
  rw [mean_world e seed salt]
  refine congrArg (mean _) (funext fun g => congrArg (mean _) (funext fun L => congrArg (mean _) (funext fun S =>
    congrArg (mean _) (funext fun I => congrArg (mean _) (funext fun O => ?_)))))
  have := World.key_eq e ⟨g, salt, L, seed, S, I, O⟩
  simp only [show keyI s _ seed salt = _ from this]
  exact served e ⟨g, salt, L, seed, S, I, O⟩ b _ [] fun _ => none

/-- A challenge at a fresh input gets a value that the ideal host reads nowhere else. -/
theorem swap_le (p : Prog _ (owner s e).Tests Prop) :
    let good (b O U) := mean (run (ideal e { ω with O } U b) p []) fun u => ind (¬ Ever (Bad e ω) 0 u.2) * verdict e u
    mean (unif _) (fun O => mean (unif _) fun U => good b O U) ≤ mean (unif _) fun O => mean (unif _) fun U => good (!b) O U := by
  intro good
  have key := views (unif ((Msg → Node) × ((owner s e).Entry → Node))) (unif ((Msg → Node) × ((owner s e).Entry → Node)))
    (fun z => ideal e { ω with O := z.1 } z.2 b) (fun z => ideal e { ω with O := z.1 } z.2 !b)
    (fun _ u => ind (¬ Ever (Bad e ω) 0 u.2) * verdict e u) (fun _ u => ind (¬ Ever (Bad e ω) 0 u.2) * verdict e u) p fun a l _ => ?_
  · simpa only [mean_unif_prod] using key
  by_cases v : a ∧ ∀ c ∈ asked e l, System.Fresh (log e l) c
  swap; · simp only [verdict, ind_neg v, mul_zero, mean_const, le_refl]
  let f (z : (Msg → Node) × ((owner s e).Entry → Node)) : (Msg → Node) × ((owner s e).Entry → Node) :=
    (fun m => if (0, m) ∈ asked e l then z.2 (0, m) else z.1 m, fun c => if c ∈ asked e l then z.1 c.2 else z.2 c)
  have zero (c : (owner s e).Entry) : c = (0, c.2) := Prod.ext (Subsingleton.elim _ _) rfl
  have hf : Involutive f := fun z => Prod.ext (funext fun m => by simp only [f]; split <;> simp [*])
    (funext fun c => by
      by_cases h : c ∈ asked e l
      · exact (if_pos h).trans ((if_pos (zero c ▸ h)).trans (congrArg z.2 (zero c).symm))
      · exact (if_neg h).trans (if_neg h))
  refine le_trans (mean_mono _ fun z _ => mul_le_mul_left (ind_mono fun fit => ?_) _) (ge_of_eq (mean_unif_equiv hf.toPerm _).symm)
  have np (m) (h : Proved (tell e) l m) : (0, m) ∉ asked e l := fun c => (v.2 _ c).1 <| by
    obtain ⟨⟨x, r⟩, hx, ht⟩ := h
    obtain ⟨l', hr⟩ := fits_mem fit hx
    rcases x with x | (_ | (⟨i, m', _⟩ | i) | p) | _ <;> cases ht
    refine ⟨_, List.suffix_refl _, .inr ⟨m, (), List.mem_filterMap.2 ⟨_, mem_log e hx, ?_⟩, .inl rfl⟩⟩
    rw [show r = _ from hr, Subsingleton.elim i 0]; rfl
  refine (fits_of fun ⟨x, r⟩ l' u => ?_).1 fit
  have hx := u.subset List.mem_cons_self
  refine host_congr (fun y _ => answer_congr rfl fun c hc => ?_) (fun _ _ => rfl) ?_ ?_
  · rcases c with (c | c) | c | m
    exacts [⟨rfl, rfl, .rfl⟩, ⟨rfl, rfl, .rfl⟩, ⟨rfl, rfl, .rfl⟩, ⟨rfl, (if_neg (np m
      (Proved.mono (hc.elim (·.2) (·.2)) ((List.suffix_cons ..).trans u)))).symm, .rfl⟩]
  · rintro c rfl; exact (if_neg fun a => (v.2 _ a).2 r (zero c ▸ mem_log e hx)).symm
  · rintro c rfl
    have := mem_asked e hx
    cases b
    · exact ((if_pos (zero c ▸ this)).trans (congrArg z.2 (zero c).symm)).symm
    · exact (if_pos this).symm

variable [Fintype X]
theorem whole_mono {F F'} (h : ∀ ω U, F ω U ≤ F' ω U) : whole e F ≤ whole e F' := by
  unfold whole; iterate 8 refine mean_mono _ fun _ _ => ?_
  exact h ..
theorem whole_add (F F') : whole e (fun ω U => F ω U + F' ω U) = whole e F + whole e F' := by simp only [whole, mean_add]
theorem mean_comm₂ {α β γ} (p : PMF α) (q : PMF β) (r : PMF γ) (F : α → β → γ → ℝ≥0∞) :
    (mean p fun a => mean q fun b => mean r (F a b)) = mean r fun c => mean p fun a => mean q fun b => F a b c := by
  simp only [mean_comm q r]; exact mean_comm ..
theorem whole_out {F F'} (h : ∀ ω : World s X Msg, (mean (unif _) fun O => mean (unif _) (F { ω with O })) ≤
    mean (unif _) fun O => mean (unif _) (F' { ω with O })) : whole e F ≤ whole e F' :=
  mean_mono _ fun seed _ => mean_mono _ fun salt _ => mean_mono _ fun g _ => mean_mono _ fun L _ => mean_mono _ fun S _ =>
    mean_mono _ fun I _ => h ⟨g, salt, L, seed, S, I, 0⟩
theorem whole_index {F c} (h : ∀ (ω : World s X Msg) U, (mean (unif _) fun I => F { ω with I } U) ≤ c) : whole e F ≤ c :=
  mean_le _ fun seed _ => mean_le _ fun salt _ => mean_le _ fun g _ => mean_le _ fun L _ => mean_le _ fun S _ =>
    (mean_comm ..).trans_le <| mean_le _ fun O _ => (mean_comm ..).trans_le <| mean_le _ fun U _ => h ⟨g, salt, L, seed, S, 0, O⟩ U
theorem whole_secret {F c} (h : ∀ (ω : World s X Msg) U, (mean (unif _) fun seed => mean (unif _) fun S => F { ω with seed, S } U) ≤ c) :
    whole e F ≤ c :=
  (mean_comm ..).trans_le <| mean_le _ fun salt _ => (mean_comm ..).trans_le <| mean_le _ fun g _ => (mean_comm ..).trans_le <|
    mean_le _ fun L _ => (mean_comm₂ ..).trans_le <| mean_le _ fun I _ => (mean_comm₂ ..).trans_le <| mean_le _ fun O _ =>
      (mean_comm₂ ..).trans_le <| mean_le _ fun U _ => h ⟨g, salt, L, 0, 0, I, O⟩ U
theorem gap (hs : s.hides) {q Q A} (h : Limits s e q Q A) : (rom X).law (((owner s e).test (μ e) b).run A ()) True ≤
    (rom X).law (((owner s e).test (μ e) !b).run A ()) True +
      (q * (2 ^ 128)⁻¹ + mean (tables (2 ^ s.h) Q s.k q) fun g => ind (1 ≤ g)) := by
  rw [test_eq, test_eq]
  have same (b ω U) := until_bad (real e ω U b) (ideal e ω U b) (Bad e ω) (fun l x _ => real_eq e ω U b l x) (A fun _ => ω.pk e)
  have bad (ω U) : mean (run (real e ω U b) (A fun _ => ω.pk e) []) (fun u => ind (Ever (Bad e ω) 0 u.2)) =
      mean (run (ideal e ω U b) (A fun _ => ω.pk e) []) fun u => ind (Ever (Bad e ω) 0 u.2) := by
    have := same b ω U fun _ => 1
    simp only [mul_one] at this
    refine (ENNReal.add_left_inj (mean_ind_ne_top (run (real e ω U b) (A fun _ => ω.pk e) []) fun u => ¬ Ever (Bad e ω) 0 u.2)).1 ?_
    rw [mean_ind_add_not, this, mean_ind_add_not]
  calc _ ≤ whole e fun ω U => mean (run (ideal e ω U b) (A fun _ => ω.pk e) []) (fun u => ind (¬ Ever (Bad e ω) 0 u.2) * verdict e u) +
        (mean (run (ideal e ω U b) (A fun _ => ω.pk e) []) (fun u => ind (Ever (Guess e ω) 0 u.2)) +
         mean (run (ideal e ω U b) (A fun _ => ω.pk e) []) fun u => ind (Ever (Through (pos s.h) (look e) (tell e) ω.I) 0 u.2)) := by
        refine whole_mono e fun ω U => ?_
        rw [← same, ← mean_add]
        refine le_trans ?_ (add_le_add_right ((bad ω U).le.trans (mean_mono _ fun u _ => (ind_mono fun E => ?_).trans (ind_or_le ..))) _)
        · rw [← mean_add]; refine mean_mono _ fun u _ => ?_
          by_cases E : Ever (Bad e ω) 0 u.2
          · rw [ind_pos E]; exact (ind_le_one _).trans le_add_self
          · simp [ind_pos E, ind_neg E]
        · obtain ⟨x, l, a, b⟩ := ever_iff.1 E
          exact (bad_cases e ω b).imp (fun b => ever_iff.2 ⟨x, l, a, b⟩) fun b => ever_iff.2 ⟨x, l, a, b⟩
    _ ≤ _ := by
        rw [whole_add, whole_add]
        refine add_le_add (le_trans ?_ (whole_mono e fun ω U => ((same (!b) ω U (verdict e)).ge.trans
          (mean_mono _ fun u _ => mul_le_of_le_one_left' (ind_le_one _))))) (add_le_add ?_ ?_)
        · refine whole_out e fun ω => ?_
          simp only [show ∀ O, Bad e { ω with O } = Bad e ω from fun _ => rfl, show ∀ O, World.pk e { ω with O } = ω.pk e from fun _ => rfl]
          exact swap_le e ω b _
        · exact whole_secret e fun ω U => guess_le U b hs ω (A fun _ => ω.pk e) (h _).1
        · refine whole_index e fun ω U => survive (pos_unif s) (local_ideal U b ω) (fun x m a => ?_) (A fun _ => ω.pk e)
            (calls_of_le ?_ (h _).1) (calls_of_le ?_ (h _).2)
          · rcases x with _ | _ <;> [rfl; cases a]
          · rintro (_ | _) a <;> [rfl; cases a]
          · rintro (_ | (_ | (_ | _) | _) | _) a <;> first | rfl | cases a

theorem secrecy : Secrecy := fun X Msg _ s e q Q A hs h => by
  have := Fintype.ofFinite X
  have := finiteMsg e
  have one (b) := toReal_le_add (PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨by finiteness, mean_ind_ne_top _ _⟩) (gap e b hs h)
  simp only [ENNReal.toReal_add (show (q : ℝ≥0∞) * (2 ^ 128)⁻¹ ≠ ⊤ by finiteness) (mean_ind_ne_top _ _)] at one
  rw [← pr_mean, show ((q : ℝ≥0∞) * (2 ^ 128)⁻¹).toReal = q / 2 ^ 128 by simp [div_eq_mul_inv]] at one
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (one true), sub_le_iff_le_add'.2 (one false)⟩
end Vrf.Hash.Walk
