import Vrf.Qrom.Proof.Normal.Outer
/-! # Part (a): values that are not open are hidden -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q J Y En α : Type} {R : Q → Type} {S : System Q R} (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
  (M : S.Sim) (η : S.Entry → PMF S.Out)

/-- The values that are not open at the start, a spare point, and the tables of H′ and outputs. -/
abbrev Later (S : System Q R) (J En Y : Type) := Two (Two (fun _ : S.Entry => S.Out) fun _ : Unit => Unit) (Tables (J × S.Out) En Y)
def laterLaw : (c : _) → PMF (Later S J En Y c) | .inl (.inl c) => η c | .inl (.inr _) => .pure () | .inr _ => μ
def split : (c : _) → Prog _ (Two (Two R (Two M.V fun _ : S.Entry => S.Out)) (Later S J En Y)) (Wide (J := J) (En := En) (Y := Y) M c)
  | .inl (.inl x) => call (Sum.inl (Sum.inl x))
  | .inl (.inr (.inl z)) => call (Sum.inl (Sum.inr (Sum.inl z)))
  | .inl (.inr (.inr c)) => if System.Opened [] c then call (Sum.inl (Sum.inr (Sum.inr c))) else call (Sum.inr (Sum.inl (Sum.inl c)))
  | .inr w => call (Sum.inr (Sum.inr w))
def seat : (M.Z ⊕ S.Entry) ⊕ (J × S.Out) ⊕ En → (M.Z ⊕ S.Entry) ⊕ (S.Entry ⊕ Unit) ⊕ (J × S.Out) ⊕ En
  | .inl (.inl z) => .inl (.inl z)
  | .inl (.inr c) => if System.Opened [] c then .inl (.inr c) else .inr (.inl (.inl c))
  | .inr w => .inr (.inr w)
def pick (d : S.Out) : (w : _) → Two (Two M.V fun _ : S.Entry => S.Out) (Later S J En Y) w → S.Out
  | .inl (.inr _), v => v | .inr (.inl (.inl _)), v => v | _, _ => d
variable (A : (hashed S Y cell name).Player Prop)
theorem met_split {E : Env Q R} (hE : Tabled E all) (b) : met cell name μ M η A E b = (beside E (.random (M.game η).ν)).Pr
    (M.under [] M.start >>= fun y => aside (laterLaw μ η) (((A y.1).serve (meet cell name M η y.1 b) (y.2, []) >>= fun r =>
      pure r.1).via (split M))) := by
  rw [met, beside_pr]
  refine congrArg (fun q : PMF Prop => (q True).toReal) (mix_eq hE fun g => ?_)
  have st : (left (M.under [] M.start)).via (split (J := J) (En := En) (Y := Y) M) = left (M.under [] M.start) := by
    refine (via_via ..).trans ((via_via ..).trans (.trans (congrArg (Prog.via · M.start) (funext ?_)) (via_via ..).symm))
    rintro ((x | z) | c)
    · rfl
    · rfl
    · by_cases u : System.Opened [] c <;> simp only [u, if_true, if_false, via_map, via_call, via_pure, split]
  refine (congrArg (fun p => fixed g (aside _ p)) (bind_aside ..)).trans (.trans ?_ (congrArg (fun p => fixed g (aside _ p))
    ((bind_aside ..).trans (congrArg _ ((congrArg (· >>= _) st.symm).trans (via_bind ..).symm))).symm))
  refine nested_tables (Z := M.Z ⊕ S.Entry) (V := Two M.V fun _ => S.Out) (V₁ := Tables (J × S.Out) En Y) (Z' := M.Z ⊕ S.Entry)
    (V' := Two M.V fun _ => S.Out) (V₁' := Later S J En Y) (e := seat M)
    (fun | .inl (.inl _) => id | .inl (.inr c) => pick M (η c).support_nonempty.some _ | .inr _ => id) ?_ ?_ fun t => ?_
  · rintro ((a | a) | a) ((b | b) | b) e <;> simp only [seat] at e <;> (try split_ifs at e) <;> simp_all
  · rintro ((a | c) | a)
    · exact PMF.map_id _
    · change (Quantum.both _ _ (seat M (.inl (.inr c)))).map (pick M _ (seat M (.inl (.inr c)))) = η c
      rw [seat]; by_cases u : System.Opened [] c
      · rw [if_pos u]; exact PMF.map_id _
      · rw [if_neg u]; exact PMF.map_id _
    · exact PMF.map_id _
  refine (fixed_via _ _ _ ?_ _).symm
  rintro ((x | z | c) | w)
  · rfl
  · rfl
  · change fixed _ (ite ..) = .pure (pick M _ (seat M (.inl (.inr c))) (t _))
    rw [seat]; by_cases u : System.Opened [] c
    · rw [if_pos u, if_pos u]; rfl
    · rw [if_neg u, if_neg u]; rfl
  · rfl
theorem opened_more {l : List (S.Act × Bool)} {c} (a) (h : System.Opened l c) : System.Opened (a :: l) c :=
  let ⟨l', u, w⟩ := h; ⟨l', u.trans (List.suffix_cons ..), w⟩
theorem met_near {E : Env Q R} (hE : Tabled E all) {k ε j q d h} (still : M.Still η k) (hε : 0 ≤ ε) (spread : ∀ c, Spread (η c) ε)
    (a : _ → Bool) (ha : ∀ c, ¬ a (.inr (.act c))) (hH : ∀ z, a (.inl (.inr z)))
    (hd : ∀ e, a (.inr (.output e)) → ∀ t, NoDraw (M.defined (cell e) t)) (c : ∀ i, Counted a onHash j q d h (A i)) :
    |met cell name μ M η A E true - met cell name μ M η A E false| ≤ √(work (j * q) d h * ε) := by
  rw [met_split _ _ _ _ _ _ hE, met_split _ _ _ _ _ _ hE]
  refine pr_near (tabled_beside hE _) (Real.sqrt_nonneg _) fun g => ?_
  erw [fixed_seq, fixed_seq]
  refine near_bind (Real.sqrt_nonneg _) fun y => ?_
  let ρ (c) : Prog _ (Later S J En Y) (Wide (J := J) (En := En) (Y := Y) M c) := (split M c).via (Math.fill g)
  let hit (s : Own M) : (Q ⊕ J × S.Out) ⊕ (hashed S Y cell name).Ask → Prog _ (Later S J En Y) Prop
    | .inl (.inr z) => (owner name y.1 z.1).elim (pure False) fun e => if System.Opened s.2 (cell e) then pure False else
      (fun v : S.Out => v = z.2) <$> call (Sum.inl (Sum.inl (cell e)))
    | _ => pure False
  let G : Games (Above cell name (Y := Y)) (Later S J En Y) :=
    ⟨Own M, pure (y.2, []), fun b x s => (meet cell name M η y.1 b x s).via ρ, hit⟩
  let shown (l : List (S.Act × Bool)) (z : (S.Entry ⊕ Unit) ⊕ (J × S.Out) ⊕ En) := ∀ c, z = .inl (.inl c) → System.Opened l c
  let spot : (Q ⊕ J × S.Out) ⊕ (hashed S Y cell name).Ask → (S.Entry ⊕ Unit) ⊕ (J × S.Out) ⊕ En
    | .inl (.inr z) => (owner name y.1 z.1).elim (.inl (.inr ())) fun e => .inl (.inl (cell e))
    | _ => .inl (.inr ())
  have nd (c) : NoDraw (ρ c) := Hop.noDraw_via (by
    rcases c with (x | z | c) | w <;> simp only [split] <;> (try split_ifs) <;> exact Hop.noDraw_call _)
    fun | .inl _ => trivial | .inr _ => fun _ => trivial
  have fixedBy (c s) (m : S.mark c) : ∃ f, NoDraw f ∧ (left (step M η c s)).via ρ = (·, s) <$> f := by
    obtain ⟨f, u, e⟩ := still c s m
    exact ⟨(left f).via ρ, Hop.noDraw_via (Hop.noDraw_via (Reads.of_plain (m := all) u fun _ u => u).noDraw fun _ _ => trivial) nd,
      (congrArg (fun p => (left p).via ρ) e).trans ((congrArg _ (via_map ..)).trans (via_map ..))⟩
  have ok : G.Ok a onHash := ⟨fun b x s hx => ?_, fun s x => ?_, fun g' x s hx => ?_⟩
  have hid : G.Hidden (.random (laterLaw μ η)) a onHash ε := cells _ _ _ _ _ G spot (fun s => shown s.2) _ _ ε hε ok.2.1
    (fun _ u => nomatch u) (fun x s => ?_) (fun g' s x _ _ u => ?_) fun g' s x _ _ => ?_
  have key := (hide _ _ _ _ _ G _ (A y.1) (fun r _ => pure r) _ _ j q d h ε hε (Quantum.Lifting.tabled_random ..) ok hid (c _)).2
  · rw [event_none G _ _ (by rintro s ((x | z) | k) e; exacts [rfl, (e (hH z)).elim, rfl]), add_zero] at key
    have run (b) : G.chance (.random (laterLaw μ η)) b (A y.1) (fun r _ => pure r) = (fixed g (aside (laterLaw μ η)
        (((A y.1).serve (meet cell name M η y.1 b) (y.2, []) >>= fun r => pure r.1).via (split M))) True).toReal := by
      erw [fixed_aside, via_via, via_bind, via_serve]; rfl
    rwa [run, run] at key
  · have under {β} (l) (p : S.Reads M.V β) : Only (shown l) ((left (M.under l p)).via ρ) := by
      rw [left, System.Sim.under, via_via, via_via]
      refine Only.via ?_ p
      rintro ((x | z) | c)
      · trivial
      · trivial
      · by_cases u : System.Opened l c
        · simp only [u, if_true, via_map, via_call, ρ, split]
          refine .map _ ?_
          split_ifs
          exacts [trivial, ⟨fun _ e => by cases e; exact u, fun _ => trivial⟩]
        · simp only [u, if_false]; trivial
    have still' {β} {f : β → Above cell name x × Own M} {p : Prog _ (Later S J En Y) β} (eq : G.host false x s = f <$> p) (hp : Only (shown s.2) p) (e : ∀ b, (f b).2.2 = s.2) :
        Leaves (fun r => ∀ x, spot x ∈ r.2 ∨ shown s.2 (spot x) → shown r.1.2.2 (spot x)) (logged (G.host false x s)) :=
      eq ▸ Hop.leaves_imp ((hp.map f).logged (Hop.leaves_map (P := fun r => r.2.2 = s.2) _ e)) fun r u x w => u.1 ▸ w.elim (u.2 _) id
    have own (w : (J × S.Out) ⊕ En) : Only (shown s.2) ((call (R := Wide (J := J) (En := En) (Y := Y) M) (Sum.inr w)).via ρ) :=
      ⟨nofun, fun _ => trivial⟩
    rcases x with (x | z) | e | c | p
    · exact still' ((congrArg _ (via_map ..)).trans (via_map ..)) (under ..) fun _ => rfl
    · refine still' (via_map ..) ?_ fun _ => rfl
      cases owner name y.1 z.1 with
      | none => exact own _
      | some e =>
        simp only [Option.elim_some, via_ite, via_bind, Bool.false_eq_true, false_or]
        split_ifs with u
        · refine .bind ?_ fun _ => by split_ifs <;> exact own _
          simp only [via_call, ρ, split]; split_ifs
          exacts [trivial, ⟨fun _ e => by cases e; exact u, fun _ => trivial⟩]
        · exact own _
    · refine still' (via_map ..) ?_ fun _ => rfl
      rw [via_bind]
      refine (under ..).bind fun b => ?_
      cases b
      exacts [trivial, ⟨nofun, fun _ => trivial⟩]
    · have e : G.host false (.inr (.act c)) s = ((left (M.under s.2 (M.agrees c s.1))).via ρ).bind fun b =>
          (fun r => (r.1, r.2, (c, b.1) :: s.2)) <$> (left (M.under ((c, b.1) :: s.2) (M.act c b.1 b.2))).via ρ :=
        (congrArg _ (via_bind ..)).trans ((via_bind ..).trans (congrArg _ (funext fun b => (congrArg _ (via_map ..)).trans (via_map ..))))
      rw [e, logged_bind]
      refine Hop.leaves_bind ((under ..).logged (Hop.leaves_true _)) fun r u => Hop.leaves_bind (((under ..).map _).logged
        (Hop.leaves_map (P := fun r' => r'.2.2 = (c, r.1.1) :: s.2) _ fun _ => rfl)) fun r' u' x w => ?_
      change shown r'.1.2.2 _
      rw [u'.1]
      rcases w with w | w
      · exact (List.mem_append.1 w).elim (fun m c e => opened_more _ (u.2 _ m c e)) (u'.2 _)
      · exact fun c e => opened_more _ (w c e)
    · exact still' ((congrArg _ (via_map ..)).trans (via_map ..)) (under ..) fun _ => rfl
  · rcases x with (x | z) | x
    · rfl
    · simp only [G, hit, spot] at u ⊢
      cases o : owner name y.1 z.1 with
      | none => rfl
      | some e => rw [o] at u; rw [Option.elim_some, if_pos (u _ rfl)]; rfl
    · rfl
  · have zero : mean (laterLaw μ η (spot x)) (fun v => fixed (update g' (spot x) v) (pure False) True) ≤ .ofReal ε := by simp
    rcases x with (x | z) | x
    · exact zero
    · simp only [G, hit, spot] at zero ⊢
      generalize owner name y.1 z.1 = o at zero ⊢
      rcases o with _ | e
      · exact zero
      simp only [Option.elim_some] at zero ⊢
      split_ifs
      · exact zero
      simp only [fixed_map, fixed_call, update_self, PMF.pure_map, ← mean_ind_true, mean_pure]
      exact (mean_ind_eq ..).trans_le ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hε).2 (spread ..))
    · exact zero
  · rcases x with (x | z) | e | c | p
    · exact fixedBy (.inl x) s rfl
    · refine ⟨_, Hop.noDraw_via ?_ nd, via_map ..⟩
      cases owner name y.1 z.1
      · exact Hop.noDraw_call _
      · simp only [Option.elim_some]; split_ifs
        exacts [fun _ => by dsimp only [Prog.bind]; split_ifs <;> exact Hop.noDraw_call _, Hop.noDraw_call _]
    · refine ⟨_, Hop.noDraw_via (Hop.noDraw_bind (Hop.noDraw_via (Hop.noDraw_via (hd e hx _) ?_) fun _ => Hop.noDraw_call _) fun b => ?_) nd, via_map ..⟩
      · rintro ((x | z) | c)
        exacts [fun _ => trivial, fun _ => trivial, by dsimp only; split_ifs; exacts [fun _ => trivial, trivial]]
      · cases b; exacts [trivial, fun _ => trivial]
    · exact (ha c hx).elim
    · exact fixedBy (.inr (.peek p)) s rfl
  · rcases x with (x | z) | x
    · trivial
    · simp only [G, hit]; cases owner name y.1 z.1
      · trivial
      · simp only [Option.elim_some]; split_ifs; exacts [trivial, fun _ => trivial]
    · trivial
  · rcases x with (x | z) | e | c | p
    any_goals rfl
    have tab (p : Prog _ (Wide (J := J) (En := En) (Y := Y) M) (Y × Own M)) : fixed g' (p.via ρ) = fixed (fun c => Hop.eval g' (ρ c)) p :=
      fixed_via _ _ _ (fun c => Hop.fixed_eval _ (nd c)) p
    refine (tab _).trans ((fixed_meet ..).trans (.trans ?_ ((tab _).trans (fixed_meet ..)).symm))
    replace hx := hx.resolve_left fun u => u.2 rfl
    simp only [G, hit] at hx
    cases o : owner name y.1 z.1 with
    | none => rfl
    | some e =>
      rw [o, Option.elim_some] at hx
      simp only [Option.elim_some, true_or, Bool.false_eq_true, false_or, true_and]
      by_cases u : System.Opened s.2 (cell e)
      · simp only [u, true_and]
      · rw [if_neg u] at hx
        have : ¬ System.Opened [] (cell e) := fun ⟨l, w, w'⟩ => u ⟨l, w.trans List.nil_suffix, w'⟩
        rw [if_neg fun w => (pure_inj hx).mp (by simp only [ρ, split, if_neg this] at w; exact w),
          if_neg fun w => u w.1]
end Vrf.Qrom.Normal
