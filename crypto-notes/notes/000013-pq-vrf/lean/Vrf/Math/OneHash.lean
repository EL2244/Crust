import Vrf.Math.Fresh
import Vrf.Qrom.Hide
import Vrf.Qrom.Plant
import Common.Hops.Proof.Logged
/-! # Unbiasability where one random oracle serves the values and the outputs

The points at which outputs are read name the key and the input. -/
noncomputable section
namespace Vrf.Math.OneHash
open Classical Quantum Vrf.Core Function
open Common hiding beside
open Vrf.Qrom (Counted Games)
variable {Z Y N α : Type} {m : ℕ} {S : Verifier Z fun _ => Y} {ν : PMF Y} {μ : PMF S.Out} {T : S.Truth}

/-- The true output of (k, x) is read at an own point, and has the law μ there, or is none for each key that is not ok. -/
structure Named (ν : PMF Y) (μ : PMF S.Out) (T : S.Truth) where
  (cell : S.PK × S.In → Z → Prop) (ok : S.PK → Prop)
  apart : ∀ y y' z, cell y z → cell y' z → y = y'
  avoids : ∀ k x y, (k, x) ≠ y → Avoids (cell y) (T.at' k x)
  fresh : ∀ k x, FreshOn (fun _ => ν) (cell (k, x)) (T.at' k x) (μ.map fun y => if ok k then some y else none)
  plain : ∀ k x p, NoDraw (S.verify k x p)
theorem Named.each (H : Named ν μ T) {y : Fin m → S.PK × S.In} (hy : Injective y) :
    FreshOn (fun _ => ν) (fun z => ∃ i, H.cell (y i) z) (each m fun i => T.at' (y i).1 (y i).2)
      ((each m fun _ => μ).map fun o i => if H.ok (y i).1 then some (o i) else none) := by
  rw [← Ladder.each_map m (fun _ => μ) fun i o => if H.ok (y i).1 then some o else none]
  exact FreshOn.each (fun i => H.fresh _ _) fun i j l => H.avoids _ _ _ (hy.ne l)

/-! ## The late game, cut at the message -/
variable (χ : PMF (Fin m → S.In)) (A : S.Owner m N)
abbrev Keys (S : Verifier Z fun _ => Y) (m : ℕ) (N : Type) := (Fin m → S.PK) × N
def notes (x₀ : Fin m → S.In) : (x : Z ⊕ Keys S m N) → Option (Keys S m N) → Prog Z (fun _ => Y) (S.Fixes m N x × Option (Keys S m N))
  | .inl x, s => (·, s) <$> call x
  | .inr k, s => pure (x₀, some (s.getD k))
/-- Runs the owner, answers its messages by x₀, and returns the first message. -/
def early (x₀ : Fin m → S.In) : Code Unit (S.Fixes m N) (Fin m → Option S.Proof) Unit (fun _ : Z => Y) (Option (Keys S m N)) :=
  ⟨Option (Keys S m N), fun _ => pure ((), none), notes x₀, fun _ s => pure s⟩
def host : (x : Z ⊕ Keys S m N) → Option (S.Fixed m N) → Prog Z (fun _ => Y) (S.Fixes m N x × Option (S.Fixed m N)) :=
  (S.late χ fun _ _ => pure False).host
def listed (p : Fin m → Option S.Proof) (s : Option (S.Fixed m N)) : List S.Claim :=
  s.elim [] fun f => (List.finRange m).filterMap fun i => (p i).map (f.1.1 i, f.2 i, ·)
/-- **The reduction to uniqueness** draws the inputs and lists the owner's claims. -/
def claims : Code Unit (S.Fixes m N) (Fin m → Option S.Proof) Unit (fun _ : Z => Y) (List S.Claim) :=
  ⟨_, fun _ => pure ((), none), host χ, fun p s => pure (listed p s)⟩
theorem late_run (last) : (S.late χ last).run A () = (A ()).serve (host χ) none >>= fun r => r.2.elim (pure False) fun f =>
    if Injective fun i => (f.1.1 i, f.2 i) then last f r.1 else pure False := rfl
theorem claims_run : (claims χ).run A () = (A ()).serve (host χ) none >>= fun r => pure (listed r.1 r.2) := rfl
theorem early_run (x₀) : (early x₀).run A () = (A ()).serve (notes x₀) none >>= fun r => pure r.2 := rfl
/-- The last step on the first message and the inputs. -/
def ends (last : S.Fixed m N → Prog Z (fun _ => Y) Prop) (k : Option (Keys S m N)) (xs : Fin m → S.In) : Prog Z (fun _ => Y) Prop :=
  k.elim (pure False) fun k => if Injective fun i => (k.1 i, xs i) then last (k, xs) else pure False
theorem fixed_stays {Q σ β : Type} {R : Q → Type} (g : Z → Y) {h : (x : Q) → σ → Prog Z (fun _ => Y) (R x × σ)} {s : σ}
    (st : ∀ x, Leaves (·.2 = s) (h x s)) (p : Prog Q R α) (F : σ → Prog Z (fun _ => Y) β) :
    fixed g (p.serve h s >>= fun r => F r.2) = fixed g (F s) := by
  rw [fixed_seq, ← PMF.bind_const (fixed g (p.serve h s)) (fixed g (F s))]
  refine bind_congr_support _ fun r hr => ?_
  rw [fixed_leaves g (Hop.leaves_serve _ (Inv := (· = s)) (fun x t e => e ▸ st x) p s rfl) r hr]
theorem late_eq (x₀) (last : S.Fixed m N → Prog Z (fun _ => Y) Prop) (g : Z → Y) :
    fixed g ((S.late χ fun f _ => last f).run A ()) =
      fixed g (sample χ >>= fun xs => (early x₀).run A () >>= fun k => ends last k xs) := by
  simp only [late_run, early_run, LawfulMonad.bind_assoc, pure_bind]
  generalize A () = p
  induction p with
  | ret a => exact (PMF.bind_const χ _).symm
  | draw d k ih =>
    simp only [fixed_seq, fixed_sample] at ih ⊢
    simp only [Prog.serve, fixed, PMF.bind_bind, ih]
    exact PMF.bind_comm ..
  | ask x k ih =>
    rcases x with x | x
    · exact ih (g x)
    · refine congrArg χ.bind (funext fun xs => ?_)
      refine (fixed_stays g (s := some (x, xs)) ?_ (k xs) fun s => s.elim (pure False) fun f => ends last (some f.1) f.2).trans
        (fixed_stays g (s := some x) ?_ (k x₀) fun s => ends last s xs).symm
      all_goals exact fun | .inl _ => fun _ => rfl | .inr _ => rfl

theorem own_zero {Q σ : Type} {R : Q → Type} {o : Q → Bool} {h : (x : Q) → σ → Prog Z (fun _ => Y) (R x × σ)}
    (e : ∀ x s, ¬ o x → Law.Calls Qrom.all (h x s) 0) (p : Prog Q R α) (s : σ) : Law.Own o Qrom.all h p s 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b _ => ih b s
  | ask x k ih =>
    unfold Law.Own; split_ifs with c
    · exact fun r => ih r s
    · have := e x s c
      generalize h x s = u at this
      induction u with
      | ret r => exact ih ..
      | draw d k ih => exact fun b hb => ih b (this b hb)
      | ask => exact absurd this.1 (by simp)
variable {q d h : ℕ} {B : Attacker Unit _ (S.Fixes m N) (Fin m → Option S.Proof)}
theorem counted_early (c : B.Caps Sum.isLeft 1 q d h) (x₀) : Counted Qrom.all Qrom.all 1 q d h ((early x₀).run B.shadow ()) := by
  simpa using (Qrom.counting.1 _ _ _ _ B _ 1 q d h c).2 _ _ _ _ (early x₀) Qrom.all Qrom.all 1 0 0 0 ()
    (fun | .inl x, s, _ => ⟨call x, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩ | .inr _, _, e => by simp at e)
    (own_zero (fun | .inl x, s, e => by simp at e | .inr _, _, _ => trivial) _ _) fun _ _ => trivial
theorem counted_claims (c : B.Caps Sum.isLeft 1 q d h) : Counted Qrom.all Qrom.all 1 q d h ((claims χ).run B.shadow ()) := by
  simpa using (Qrom.counting.1 _ _ _ _ B _ 1 q d h c).2 _ _ _ _ (claims χ) Qrom.all Qrom.all 1 0 0 0 ()
    (fun | .inl x, s, _ => ⟨call x, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩ | .inr _, _, e => by simp at e)
    (own_zero (fun | .inl x, s, e => by simp at e | .inr _, none, _ => fun _ _ => trivial | .inr _, some _, _ => trivial) _ _)
    fun _ _ => trivial
theorem short_claims : Short m fun _ => (claims χ).run A () := by
  refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun r _ => ?_
  rcases r with ⟨p, _ | f⟩
  · exact Nat.zero_le _
  · exact (List.length_filterMap_le ..).trans (by simp)

/-! ## Accepted outputs are true ones -/
variable (want : S.Fixed m N → (Fin m → Option S.Out) → Prop)
/-- Some part of the list is wanted. -/
def part (f : S.Fixed m N) (o : Fin m → Option S.Out) : Prop := ∃ s : Set (Fin m), want f fun i => if i ∈ s then o i else none
variable (T) in
def truly (f : S.Fixed m N) : Prog Z (fun _ => Y) Prop := part want f <$> each m fun i => T.at' (f.1.1 i) (f.2 i)
theorem steers_le [Countable Y] (H : Named ν μ T) : let E : Env Z fun _ => Y := .random fun _ => ν
    S.steers E χ want A ≤ E.Pr ((S.late χ fun f _ => truly T want f).run A ()) + S.wrong E T fun _ => (claims χ).run A () := by
  intro E
  refine ((steady_random _).pr_le_add le_rfl fun g => ?_).trans_eq (add_zero _)
  rw [ENNReal.ofReal_zero, add_zero]
  simp only [late_run, claims_run, LawfulMonad.bind_assoc, pure_bind, ← mean_ind_true]
  rw [fixed_seq, fixed_seq, fixed_seq]
  simp only [Common.mean_bind]
  rw [← Common.mean_add]
  refine Common.mean_mono _ fun r _ => ?_
  rcases r with ⟨p, _ | f⟩
  · exact le_self_add
  by_cases inj : Injective fun i => (f.1.1 i, f.2 i)
  swap
  · simp [inj]
  let v (c : S.Claim) := val g _ (H.plain c.1 c.2.1 c.2.2)
  let t (k x) := val g _ (T.plain k x)
  have hv (k x p) : fixed g (S.verify k x p) = .pure (v (k, x, p)) := fixed_val ..
  have ht (k x) : fixed g (T.at' k x) = .pure (t k x) := fixed_val ..
  simp only [inj, listed, Option.elim_some, if_true, truly, fixed_map]
  rw [fixed_each_pure g _ (fun i => (p i).bind fun a => v (f.1.1 i, f.2 i, a)) fun i => by cases p i <;> simp [hv],
    fixed_each_pure g _ _ fun i => ht _ _, fixed_anyOf g _ (fun c => v c ≠ none ∧ v c ≠ t c.1 c.2.1) _ fun c _ => by simp [hv, ht]]
  simp only [PMF.pure_map, Common.mean_pure]
  refine (ind_mono fun w => ?_).trans (ind_or_le ..)
  refine or_iff_not_imp_right.2 fun no => ⟨{i | ((p i).bind fun a => v (f.1.1 i, f.2 i, a)) ≠ none}, ?_⟩
  convert w using 2 with i
  split_ifs with c
  · cases e : p i with
    | none => simp [e] at c
    | some a =>
      by_contra ne
      exact no ⟨(f.1.1 i, f.2 i, a), List.mem_filterMap.2 ⟨i, List.mem_finRange i, by simp [e]⟩, by simpa [e] using c, Ne.symm ne⟩
  · exact (not_not.1 c).symm

/-! ## Hiding the points of the late inputs -/
variable (H : Named ν μ T)
def Late (xs : Fin m → S.In) (z : Z) : Prop := ∃ k i, H.cell (k, xs i) z
/-- The points of the inputs xs are read from a second table. -/
def route (xs : Fin m → S.In) (z : Z) : Z ⊕ Z := if Late H xs z then .inr z else .inl z
theorem route_inj (xs : Fin m → S.In) : Injective (route H xs) := fun z z' e => by
  unfold route at e; split_ifs at e <;> simp_all
abbrev routed (e : Z → Z ⊕ Z) (p : Prog Z (fun _ => Y) α) : Prog (Z ⊕ Z) (fun _ => Y) α := p.via fun z => call (R := fun _ => Y) (e z)
@[reducible] def games : Games (fun _ : Z => Y) fun _ : Z ⊕ Z => Y :=
  ⟨(Fin m → S.In) × Unit, do pure (← sample χ, ← pure ()), fun b x u =>
    if b then (·, u) <$> call (R := fun _ => Y) (route H u.1 x)
    else (fun r => (r.1, u.1, r.2)) <$> (·, u.2) <$> call (R := fun _ => Y) (.inl x), fun u x => pure (Late H u.1 x)⟩
theorem chance_eq (b : Bool) (p : Prog Z (fun _ => Y) α) (out : α → (Fin m → S.In) → Prog (Z ⊕ Z) (fun _ => Y) Prop) :
    (games χ H).chance (.random fun _ => ν) b p (fun a u => out a u.1) = ((χ.bind fun xs => lazy (fun _ => ν)
      (routed (if b then route H xs else .inl) p >>= (out · xs)) fun _ => none) True).toReal := by
  rw [Games.chance, Env.Pr, Env.law_random]
  refine congrArg (fun u : PMF Prop => (u True).toReal) (congrArg χ.bind (funext fun xs => ?_))
  change lazy _ (p.serve _ (xs, ()) >>= _) _ = _
  rw [serve_stays (g := fun z => call (R := fun _ => Y) ((if b then route H xs else .inl) z)) (by cases b <;> exact fun _ => rfl),
    bind_map_left]
theorem pr_zero {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (l : Leaves (¬ ·) p) : E.Pr p = 0 := by
  rw [Env.Pr, (PMF.apply_eq_zero_iff ..).2 fun t => ?_, ENNReal.toReal_zero]
  obtain ⟨s, -, t⟩ := (PMF.mem_support_bind_iff ..).1 t
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 t
  exact lawWith_leaves l s r hr (e ▸ trivial)
theorem hides {ε : ℝ} (h0 : 0 ≤ ε) (hχ : ∀ x, Core.mass χ {y | ∃ i, y i = x} ≤ ε) {p : Prog Z (fun _ => Y) α}
    (c : Counted Qrom.all Qrom.all 1 q d h p) (out) : let E : Env (Z ⊕ Z) fun _ => Y := .random fun _ => ν
    |(games χ H).chance E true p out - (games χ H).chance E false p out| ≤ √(work q d h * ε) := by
  intro E
  have tab : Tabled E Qrom.all := Lifting.tabled_random _ _
  have := (Qrom.hides.1 _ _ _ _ _ (games χ H) E p out Qrom.all Qrom.all 1 q d h ε h0 tab ?_ ?_ c).2
  · have ev : (games χ H).event E Qrom.all p = 0 := by
      refine pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun s _ => Hop.leaves_bind (P := fun r : α × _ × Prop => ¬ r.2.2)
        (Hop.leaves_serve _ (Inv := fun u : _ × Prop => ¬ u.2) (fun x u n => ?_) p (s, False) id) fun _ n => n)
      exact fun _ => by simpa [Leaves] using n
    simpa [ev] using this
  · refine ⟨fun b x s _ => ?_, fun _ _ => trivial, fun g x s e => ?_⟩
    · cases b
      · exact ⟨call (.inl x), fun _ => trivial, rfl⟩
      · exact ⟨call (route H s.1 x), fun _ => trivial, rfl⟩
    · have : ¬ Late H s.1 x := fun l => by
        have := e.resolve_left (by simp)
        simp only [fixed_pure, l] at this
        simpa using congrArg (· True) this
      simp [route, this, PMF.pure_map]
  · refine Qrom.hidden.1 _ _ _ Unit _ _ E χ (pure ()) (fun x s => (·, s) <$> call (R := fun _ => Y) (.inl x))
      (fun x u => (·, u) <$> call (R := fun _ => Y) (route H u.1 x)) (fun u x => pure (Late H u.1 x)) _ _ ε h0 tab fun g s z _ _ => ?_
    simp only [fixed_pure, ← mean_ind_true, Common.mean_pure]
    by_cases e : ∃ y, H.cell y z
    · obtain ⟨y, e⟩ := e
      refine (mean_ind_mono χ (E' := fun xs => ∃ i, xs i = y.2) fun xs _ ⟨k, i, c⟩ => ⟨i, by rw [← H.apart _ _ _ c e]⟩).trans ?_
      rw [mean_ind, ← ENNReal.ofReal_toReal (a := χ.toOuterMeasure _) (mean_ind χ _ ▸ mean_ind_ne_top χ _)]
      exact ENNReal.ofReal_le_ofReal (hχ y.2)
    · exact (mean_le χ fun xs _ => (ind_neg fun ⟨k, i, c⟩ => e ⟨_, c⟩).le).trans zero_le
/-- **Late inputs.** The error of uniqueness, at the reduction that lists the claims, and the price of hiding. -/
theorem late [Countable Y] (H : Named ν μ T) {ε : ℝ} (h0 : 0 ≤ ε) (hχ : ∀ x, Core.mass χ {y | ∃ i, y i = x} ≤ ε)
    (c : B.Caps Sum.isLeft 1 q d h) : let E : Env Z fun _ => Y := .random fun _ => ν
    S.steers E χ want B.shadow - S.allowed E χ want B.shadow μ ≤
      S.wrong E T (fun _ => (claims χ).run B.shadow ()) + √(work q d h * ε) := by
  intro E
  let x₀ := χ.support_nonempty.some
  let p := (early x₀).run B.shadow ()
  have st : Steady E := steady_random _
  have one := steers_le χ B.shadow want H
  have two := hides χ H h0 hχ (p := p) (counted_early c x₀) fun k u => routed (route H u.1) (ends (truly T want) k u.1)
  let drawn (f : S.Fixed m N) : Prog Z (fun _ => Y) Prop :=
    part want f <$> sample ((each m fun _ => μ).map fun o i => if H.ok (f.1.1 i) then some (o i) else none)
  have real (xs) : lazy (fun _ => ν) (routed (route H xs) p >>= fun k => routed (route H xs) (ends (truly T want) k xs))
      (fun _ => none) = lazy (fun _ => ν) (p >>= (ends (truly T want) · xs)) fun _ => none := by
    rw [← via_bind]; exact lazy_rename (route_inj H xs) _ _
  have ideal (xs) : lazy (fun _ => ν) (routed .inl p >>= fun k => routed (route H xs) (ends (truly T want) k xs))
      (fun _ => none) = lazy (fun _ => ν) (p >>= (ends drawn · xs)) fun _ => none := by
    let F k := lazy (fun _ => ν) (ends drawn k xs) fun _ => none
    have hF (k U) : lazy (fun _ => ν) (ends drawn k xs) U = F k := by
      rcases k with _ | k
      · rfl
      · simp only [F, ends, Option.elim_some]; split_ifs <;> rfl
    rw [lazy_after (C := (·.isRight)) (Avoids.via fun _ => .call (by simp)) (F := F), lazy_rename Sum.inl_injective,
      lazy_seq, lazy_eq_lawWith, PMF.bind_map]
    · exact congrArg _ (funext fun r => (hF ..).symm)
    intro k U e
    rw [lazy_rename (route_inj H xs)]
    rcases k with _ | k
    · rfl
    simp only [F, ends, Option.elim_some]; split_ifs with inj
    swap; · rfl
    simp only [truly, drawn, Qrom.lazy_map]
    rw [H.each inj _ fun z ⟨i, c⟩ => by rw [route, if_pos ⟨_, i, c⟩]; exact e _ rfl]
    exact congrArg _ (PMF.bind_pure _).symm
  have pr (last) : E.Pr ((S.late χ fun f _ => last f).run B.shadow ()) =
      ((χ.bind fun xs => lazy (fun _ => ν) (p >>= (ends last · xs)) fun _ => none) True).toReal := by
    rw [st.eq (late_eq χ _ x₀ last), Env.Pr, Env.law_random]; rfl
  simp only [chance_eq χ H _ p fun k xs => routed (route H xs) (ends (truly T want) k xs), if_true, Bool.false_eq_true,
    if_false, real, ideal, ← pr] at two
  have three : E.Pr ((S.late χ fun f _ => drawn f).run B.shadow ()) ≤ S.allowed E χ want B.shadow μ := by
    refine st.pr_le fun g => ?_
    simp only [late_run, ← mean_ind_true]
    rw [fixed_seq, fixed_seq, Common.mean_bind, Common.mean_bind]
    refine Common.mean_mono _ fun r _ => ?_
    rcases r with ⟨p, _ | f⟩
    · rfl
    simp only [Option.elim_some]; split_ifs
    swap; · rfl
    simp only [drawn, fixed_map, fixed_sample, Common.mean_map]
    refine Common.mean_mono _ fun o _ => ind_mono fun ⟨s, w⟩ => ⟨{i | i ∈ s ∧ H.ok (f.1.1 i)}, ?_⟩
    convert w using 2 with i
    by_cases i ∈ s <;> by_cases H.ok (f.1.1 i) <;> simp [*]
  linarith [(abs_le.1 two).2]

/-! ## Keys and inputs of the owner's choice -/
/-- On the table g, a true result comes with a call of a point in L. -/
def Meets (g : Z → Y) (L : Z → Prop) (p : Prog Z (fun _ => Y) Prop) : Prop :=
  ∀ r ∈ (fixed g (Qrom.logged p)).support, r.1 → ∃ z ∈ r.2, L z
theorem Meets.no {g : Z → Y} {L} {a : Prop} (n : ¬ a) : Meets g L (pure a) := fun r hr t => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact (n t).elim
theorem Meets.bind {g : Z → Y} {L} (p : Prog Z (fun _ => Y) α) {f : α → Prog Z (fun _ => Y) Prop} (h : ∀ a, Meets g L (f a)) :
    Meets g L (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b r hb
  | ask z k ih =>
    intro r hr t
    change r ∈ (fixed g (_ <$> Qrom.logged (k (g z) >>= f))).support at hr
    rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    obtain ⟨y, hy, l⟩ := ih _ u hu t
    exact ⟨y, List.mem_cons_of_mem _ hy, l⟩
theorem Meets.call {g : Z → Y} {L : Z → Prop} {z : Z} {φ : Y → Prop} (h : φ (g z) → L z) :
    Meets g L (.ask z fun v => .ret (φ v)) := fun r hr t => by
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨z, List.mem_singleton_self z, h t⟩
end Vrf.Math.OneHash
