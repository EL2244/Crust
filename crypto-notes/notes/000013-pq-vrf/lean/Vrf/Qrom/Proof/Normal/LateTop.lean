import Vrf.Qrom.Proof.Normal.Late
/-! # Part (f): the pinned values, and the hop to a table that is not yet read -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
variable {Q Y N : Type} {R : Q → Type} {m : ℕ} {S : Verifier Q R} (μ : PMF Y) (T : S.Truth)
  (want : (S.hashed Y).Fixed m N → (Fin m → Option Y) → Prop)

def part (f : (S.hashed Y).Fixed m N) (y : Fin m → Y) : Prop := ∃ s : Set (Fin m), want f fun i => if i ∈ s then some (y i) else none
/-- Some part of the hashes of the pinned values is wanted. -/
def pinned (f : (S.hashed Y).Fixed m N) : Prog _ (Hash R (Point S) Y) Prop := part want f <$> each m fun i =>
  left (T.at' (f.1.1 i) (f.2 i)) >>= fun t => t.elim (sample μ) fun v => right (call (R := fun _ => Y) ((f.1.1 i, f.2 i), v))
theorem steers_le {E : Env Q R} (hE : Tabled E all) (χ : PMF (Fin m → S.In)) (A : (S.hashed Y).Owner m N) :
    (S.hashed Y).steers (world E _ μ) χ want A ≤ (world E _ μ).Pr (((S.hashed Y).late χ fun f _ => pinned μ T want f).run A ()) +
      S.wrong E T ((toClaims μ χ).run A) := by
  have e : (toClaims μ χ).run A () = aside (fun _ => μ) ((fun r => r.2.elim [] fun f => (List.finRange m).filterMap fun i =>
      (r.1 i).map (f.1.1 i, f.2 i, ·)) <$> (A ()).serve (drawing (S := S.hashed Y) χ) none) :=
    congrArg (fun h => aside (fun _ => μ) ((fun r => r.2.elim [] fun f : (S.hashed Y).Fixed m N => (List.finRange m).filterMap fun i =>
      (r.1 i).map (f.1.1 i, f.2 i, ·)) <$> (A ()).serve h none))
      (show ((S.hashed Y).late (N := N) χ fun _ _ => pure False).host = drawing (S := S.hashed Y) χ from funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [Verifier.steers, Verifier.wrong, e, aside_bind, ← beside_pr, late_run, late_run, bind_map_left]
  refine pr_le_of (tabled_beside hE _) fun g => ?_
  simp only [fixed_seq, ← mean_ind_true, mean_bind, ← mean_add]
  refine mean_mono _ fun ⟨p, s⟩ _ => ?_
  rcases s with _ | f
  · simp
  simp only [Option.elim_some]
  split_ifs
  swap
  · simp
  let g₀ (x : Q) := g (.inl x)
  let t i := Hop.eval g₀ (T.at' (f.1.1 i) (f.2 i))
  let H i (v : S.Out) : Y := g (.inr ((f.1.1 i, f.2 i), v))
  let L i : PMF (Option S.Out) := (p i).elim (.pure none) fun c => fixed g₀ (S.verify (f.1.1 i) (f.2 i) c)
  have a := mean_anyOf g₀ (fun i => (p i).map (f.1.1 i, f.2 i, ·)) (fun c : S.Claim => do
    let v ← S.verify c.1 c.2.1 c.2.2; let t ← T.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)) False
  have a' (i) : (((p i).map (f.1.1 i, f.2 i, ·)).elim (PMF.pure False) fun c : S.Claim => fixed g₀ do
      let v ← S.verify c.1 c.2.1 c.2.2; let t ← T.at' c.1 c.2.1; pure (v ≠ none ∧ v ≠ t)) = (L i).map fun v => v ≠ none ∧ v ≠ t i := by
    simp only [L]; cases p i
    · simp [PMF.pure_map]
    · simp only [Option.map_some, Option.elim_some, fixed_seq, Hop.fixed_eval _ (T.plain _ _), PMF.pure_bind, fixed_pure]; rfl
  have b (i) : fixed g ((p i).elim (pure none) ((S.hashed Y).verify (f.1.1 i) (f.2 i))) = (L i).map (Option.map (H i)) := by
    simp only [L]; cases p i
    exacts [(PMF.pure_map (Option.map (H i)) none).symm, fixed_outer ..]
  have c (i) : fixed g (left (T.at' (f.1.1 i) (f.2 i)) >>= fun t => t.elim (sample μ) fun v =>
      right (call (R := fun _ => Y) ((f.1.1 i, f.2 i), v))) = μ.map fun y => (t i).elim y (H i) := by
    rw [fixed_seq, fixed_left, Hop.fixed_eval _ (T.plain _ _), PMF.pure_bind]
    change fixed g ((t i).elim _ _) = _
    cases t i
    exacts [(fixed_sample ..).trans (PMF.map_id _).symm, (PMF.map_const ..).symm]
  simp only [false_or, a', each_map_law, mean_map] at a
  simp only [pinned, fixed_map, fixed_each, fixed_left, mean_map]
  erw [a]
  simp only [b, c, each_map_law, mean_map]
  rw [add_comm, ← mean_add_const]
  refine mean_mono _ fun v _ => ?_
  by_cases bad : ∃ i, v i ≠ none ∧ v i ≠ t i
  · exact (ind_le_one _).trans ((ind_pos bad).ge.trans le_self_add)
  refine le_add_left (le_mean _ fun y _ => ind_mono fun w => ⟨{i | v i ≠ none}, ?_⟩)
  convert w using 2 with i
  by_cases e : v i = none
  · simp [e]
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 e
    simp [← not_not.1 fun e' => bad ⟨i, e, e'⟩, hu]

variable (g : (x : Q) → R x) (x₀ : Fin m → S.In)
abbrev Twice (P Y : Type) : P ⊕ P → Type := Two (fun _ => Y) fun _ => Y
/-- H′ is the second table at the inputs xs. -/
def place (xs : Fin m → S.In) (z : Point S) : Point S ⊕ Point S := if ∃ i, xs i = z.1.2 then .inr z else .inl z
def value {P : Type} : (c : P ⊕ P) → Twice P Y c → Y | .inl _, y => y | .inr _, y => y
def reader (e : Point S → Point S ⊕ Point S) (x : Q ⊕ Point S) : Prog _ (Twice (Point S) Y) (Hash R (Point S) Y x) :=
  (Math.fill g x).via fun z => value (e z) <$> call (e z)
theorem noting_via {G G' : Type} {RG : G → Type} {RG' : G' → Type} {α} (f : (x : Q) → Prog G RG (R x)) (k : (y : G) → Prog G' RG' (RG y))
    (p : Prog _ (S.Fixes m N) α) (s) : (p.serve (noting f x₀) s).via k = p.serve (noting (fun x => (f x).via k) x₀) s := by
  rw [via_serve]; congr 1; funext c s; cases c
  exacts [via_map .., rfl]
theorem late : Late := fun Q Y N R S E μ T m χ want A ε j q d h hE hε share c => by
  refine (steers_le μ T want hE χ A).trans ?_
  have hW : Tabled (world E (Point S) μ) all := tabled_beside hE _
  let x₀ := χ.support_nonempty.some
  suffices |(world E _ μ).Pr (((S.hashed Y).late χ fun f _ => pinned μ T want f).run A ()) -
    (S.hashed Y).allowed (world E _ μ) χ want A μ| ≤ √(work (j * q) d h * ε) by linarith [(abs_le.1 this).2]
  rw [Verifier.allowed, late_pr (S := S.hashed Y) hW χ x₀, late_pr (S := S.hashed Y) hW χ x₀, world, beside_pr, beside_pr]
  refine pr_near hE (Real.sqrt_nonneg _) fun g => ?_
  let ν : (c : Point S ⊕ Point S) → PMF (Twice _ Y c) := fun | .inl _ => μ | .inr _ => μ
  let t (k : S.PK) (x : S.In) := Hop.eval g (T.at' k x)
  let last (f : (S.hashed Y).Fixed m N) : Prog _ (fun _ : Point S => Y) Prop := part want f <$> each m fun i =>
    ((t (f.1.1 i) (f.2 i)).map ((f.1.1 i, f.2 i), ·)).elim (sample μ) call
  let hit (u : (Fin m → S.In) × Option ((Fin m → S.PK) × N)) (c : (Q ⊕ Point S) ⊕ (Fin m → S.PK) × N) : Prog _ (Twice (Point S) Y) Prop :=
    pure (∃ z, c = .inl (.inr z) ∧ ∃ i, u.1 i = z.1.2)
  let G : Games ((S.hashed Y).Fixes m N) (Twice (Point S) Y) := ⟨_, do pure (← sample χ, ← pure none), fun b x u =>
    if b then (fun r => (r.1, u.1, r.2)) <$> noting (S := S.hashed Y) (reader g (place u.1)) x₀ x u.2
    else (fun r => (r.1, u.1, r.2)) <$> noting (S := S.hashed Y) (reader g .inl) x₀ x u.2, hit⟩
  have ok : G.Ok Sum.isLeft onHash := ⟨fun b x s hx => ?_, fun _ _ => trivial, fun g' x s hx => ?_⟩
  have hid : G.Hidden (.random ν) Sum.isLeft onHash ε := unread _ _ _ _ _ _ _ χ (pure none) _ _ hit _ _ ε hε
    (Quantum.Lifting.tabled_random ..) fun g' s x _ hx => ?_
  have key := (hide _ _ _ _ _ G (.random ν) (A ()) (fun _ u => ending (S := S.hashed Y) (fun f => right (last f)) u.2 u.1) _ _ j q d h ε hε
    (Quantum.Lifting.tabled_random ..) ok hid c).2
  · rw [event_none G _ _ (by rintro s (x | k) e; exacts [(e rfl).elim, congrArg pure (by simp)]), add_zero] at key
    have tab (e : Point S → Point S ⊕ Point S) (he : Injective e) (p : Prog _ (fun _ : Point S => Y) Prop) :
        (Env.random ν).law (p.via fun z => value (e z) <$> call (e z)) = (Env.random fun _ => μ).law p :=
      random_rename _ _ he (fun z => by cases e z <;> exact PMF.map_id _) p
    have run (b : Bool) : G.chance (.random ν) b (A ()) (fun _ u => ending (S := S.hashed Y) (fun f => right (last f)) u.2 u.1) =
        (χ.bind (fun xs => (Env.random ν).law (((A ()).serve (noting (S := S.hashed Y) (Math.fill g) x₀) none).via (fun z =>
          value ((if b then place xs else .inl) z) <$> call ((if b then place xs else .inl) z)) >>= fun r =>
          ending (S := S.hashed Y) (fun f => right (last f)) r.2 xs)) True).toReal := by
      rw [← Env.law_sample_seq]
      refine congrArg (Env.random ν).Pr ((LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun xs => ?_)))
      rw [noting_via]
      cases b
      · exact (congrArg (· >>= _) (serve_abs (xs, ·) (fun _ _ => rfl) (A ()) none).symm).trans (bind_map_left ..)
      · exact (congrArg (· >>= _) (serve_abs (xs, ·) (fun _ _ => rfl) (A ()) none).symm).trans (bind_map_left ..)
    have pre : ((A ()).serve (noting (S := S.hashed Y) call x₀) none).via (Math.fill g) =
        (A ()).serve (noting (S := S.hashed Y) (Math.fill g) x₀) none := by rw [noting_via]; simp only [via_call]
    rw [run, run] at key
    simp only [fixed_aside, via_bind, via_sample, pre, Env.law_sample_seq]
    convert key using 5 <;> refine congrArg χ.bind (funext fun xs => ?_)
    · rw [← tab (place xs) fun z z' e => by unfold place at e; split_ifs at e <;> injection e, via_bind]
      congr 2; funext ⟨_, k⟩
      rcases k with _ | k
      · rfl
      simp only [ending, Option.elim_some, via_ite, via_pure, pinned, last, via_map, via_each, via_bind, left_fill,
        via_noDraw g (T.plain ..), pure_bind, right]
      congr 3; funext i
      change Prog.via _ (Prog.via _ ((t (k.1 i) (xs i)).elim _ _)) = _
      cases t (k.1 i) (xs i) with
      | none => rfl
      | some v =>
        simp only [Option.elim_some, Option.map_some, via_call, Math.fill]
        rw [show place xs ((k.1 i, xs i), v) = .inr _ from if_pos ⟨i, rfl⟩]; rfl
    · refine .trans ?_ (random_aside (fun _ => μ) (fun _ => μ) ν (fun _ => rfl) (fun _ => rfl) _)
      change _ = (Env.random _).law (aside _ (left _ >>= _))
      rw [← bind_aside]
      refine Prog.Same.env_law (Prog.Same.right _ fun ⟨_, k⟩ => ?_) _
      rcases k with _ | k
      · exact .refl _
      simp only [ending, Option.elim_some]
      split_ifs with inj
      swap
      · exact .refl _
      refine .trans ?_ (aside_right _ _).symm
      rw [Env.law_random, lazy_map, lazy_each μ _ (fun i i' z a b => inj ?_) _ fun _ _ _ => rfl, via_map, via_sample]
      · exact (Prog.Same.sample_map _ _ pure).symm
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 b
        exact (congrArg Prod.fst e).symm
  · obtain ⟨z, rfl⟩ : ∃ z, x = .inl (.inr z) := by rcases x with (x | z) | x <;> first | exact ⟨_, rfl⟩ | cases hx
    refine le_trans (mean_mono _ fun w _ => ?_) ((mean_ind χ fun xs => ∃ i, xs i = z.1.2).trans_le
      ((ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) hε).2 (share _)))
    rw [← mean_ind_true]; exact (mean_pure ..).trans_le (ind_mono fun ⟨_, e, u⟩ => by cases e; exact u)
  · rcases x with x | x
    · have nd (e) : NoDraw (reader (Y := Y) (S := S) g e x) := by cases x; exacts [trivial, fun _ => trivial]
      cases b <;> exact ⟨_, nd _, Functor.map_map ..⟩
    · cases hx
  · rcases x with (x | z) | x
    · rfl
    · have : place s.1 z = .inl z := if_neg fun u => hx.elim (fun a => a.2 rfl) fun a => (pure_inj a).mp ⟨z, rfl, u⟩
      simp only [G, noting, reader, Math.fill, via_call, if_true, Bool.false_eq_true, if_false]
      rw [this]
    · rfl
end Vrf.Qrom.Normal
