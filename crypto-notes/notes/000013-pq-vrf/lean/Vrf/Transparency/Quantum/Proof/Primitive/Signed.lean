import Vrf.Transparency.Quantum.Proof.Primitive.Teller
import Vrf.Transparency.Quantum.Proof.Bound
/-! # Theorem 2 with signs, and its mean over the primitive -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Fintype Labelling
variable {Ω C Q G X U Y Key Pub Z P K S α β : Type} {CA : C → Type} {A : Q → Type} {R : G → Type} {V : Z → Type} {N : ℕ}
section
variable (L : Labelling R U Y Key Pub) {rel : S → Key × Key → Prop} {pubs : S → List Pub} {sup : X → U → Prop}
  (Γ : System rel V P K) (T : Tester S (Key × Key) P V)
theorem chain_eq {F : Front R X U Y Key Pub V P S N Prop} {Po} (hF : Orderly L rel pubs sup Po F) (W : Env _ (Hashes R X U V)) :
    W.Pr (Prod.fst <$> play L rel false 0 False (tested T) (T.start, []) F) - W.Pr (late L T F) =
      ∑ t : Fin N, fresh L W t (teller L T false t F) := by
  let H (t : ℕ) := W.Pr (Prod.fst <$> play L rel false t False (tested T) (T.start, []) F)
  simp only [fresh_play L T _ _ hF, twin_pr (late_twin L T hF), play, asking_succ]
  rw [Fin.sum_univ_eq_sum_range fun t => H t - H (t + 1), Finset.sum_range_sub']
theorem first_signed (E : Env G R) (νX : X → PMF U) (E₀ : Env Z V) (hs : ∀ x, ∀ u ∈ (νX x).support, sup x u) (pins : Pins L rel pubs)
    {F : Front R X U Y Key Pub V P S N Prop} {Po} (hF : Orderly L rel pubs sup Po F) (keep : Bool) : let W := world E νX E₀
    |W.Pr (L.real Γ (stored keep F)) - W.Pr (late L T (stored keep F)) - ∑ t : Fin N, fresh L W t (teller L T false t (stored keep F))| ≤
      max (gap Γ T W (only rel) (kept keep (asker L pubs F))) (gap Γ T W (only rel) (kept keep (asker L pubs (Not <$> F)))) +
      doubles L.opens W (namer L Γ pubs keep F) := by
  intro W
  have a := simulate_all L Γ T E νX E₀ hs pins hF keep
  have b := simulate_all L Γ T E νX E₀ hs pins (F := Not <$> F) (Po := fun _ _ => True) (.map (hF.mono fun _ _ _ => trivial)) keep
  have c := chain_eq L T (orderly_stored L rel hF keep) W
  have n : namer L Γ pubs keep (Not <$> F) = namer L Γ pubs keep F := by
    simp only [namer, noting, serve_map, stored_map, real_map, Functor.map_map]
  rw [n, stored_map, real_map, play, game_map, Functor.map_map, Env.pr_not,
    show (fun r => ¬ r.1) <$> L.game _ _ _ _ (stored keep F) = Not <$> Prod.fst <$> _ from (Functor.map_map ..).symm, Env.pr_not] at b
  have l := le_max_left (gap Γ T W (only rel) (kept keep (asker L pubs F))) (gap Γ T W (only rel) (kept keep (asker L pubs (Not <$> F))))
  have r := le_max_right (gap Γ T W (only rel) (kept keep (asker L pubs F))) (gap Γ T W (only rel) (kept keep (asker L pubs (Not <$> F))))
  rw [abs_le]; constructor <;> linarith
theorem only_valid (s : S) : ∀ w ∈ only rel s, rel s w := fun w e => by
  rw [only] at e; split at e
  · cases e; exact (Exists.choose_spec ‹∃! _, _›).1
  · cases e
end
theorem privacy_signed [∀ g, Nonempty (R g)] [Nonempty U] [Countable U] [∀ z, Nonempty (V z)] [Nonempty Y] [Nonempty Pub] [NeZero N]
    (L : Labelling R U Y Key Pub) (Γ : System L.rel V P K) (T : Tester _ (Key × Key) P V) (keep : Bool) (cut) {E : Env G R} (νX : X → PMF U)
    {E₀ : Env Z V} {ε q d h n} (A : Attacker R X U Y Key Pub V P N) (hcut : ∀ l, ∀ s ∈ cut l, s ⊆ l) (hid : Hides Γ T E₀ keep ε)
    (hE : Whole E) (h₀ : Whole E₀) (hA : Queries Sum.isRight q d h A) (hn : ∀ b, Law.Calls onProve (run cut b A) n) :
    let W := world E νX E₀
    let f b (two : Bool) (t : Fin N) := fresh L W t (teller L T two t ((fun r => r.1 ∧ (two → r.2 = some t)) <$> stored keep (run cut b A)))
    |advantage L Γ W keep cut A - ∑ two, ∑ t, (f false two t - f true two t)| ≤ 2 * ε q d h n + 2 * ∑ j : Fin N, lonely L W j := by
  intro W f
  let F b := stored keep (run cut b A)
  have hW : Math.Steady W := Math.steady_of_whole (Core.Proof.whole_beside (Core.Proof.whole_beside hE (Core.Proof.whole_random _)) h₀)
  have ord b := run_orderly L cut hcut b A
  have one b := first_signed L Γ T E νX E₀ (fun _ _ _ => trivial) (says_pins L) (F := Prod.fst <$> run cut b A)
    (Po := fun _ _ => True) (Order.Keeps.map ((ord b).mono fun _ _ _ => trivial)) keep
  have nm b : namer L Γ Says.pubs keep (Prod.fst <$> run cut b A) = namer L Γ Says.pubs keep (run cut b A) := by
    simp only [namer, noting, serve_map, stored_map, real_map, Functor.map_map]
  have small b : max (gap Γ T W (only L.rel) (kept keep (asker L Says.pubs (Prod.fst <$> run cut b A))))
      (gap Γ T W (only L.rel) (kept keep (asker L Says.pubs (Not <$> Prod.fst <$> run cut b A)))) +
      doubles L.opens W (namer L Γ Says.pubs keep (run cut b A)) ≤ ε q d h n + ∑ j : Fin N, lonely L W j := by
    have c := run_counted cut b hA (i := 0) (l := 0) (D := 0) (fun _ => le_rfl) nofun
    have g (f : Prop × Option (Fin N) → Prop) := hid _ _ _ (only L.rel) (asker L Says.pubs (f <$> run cut b A)) q d h n
      ((Math.steady_of_whole hE).beside νX) only_valid (asker_lifts L _ (Counted.map (by simpa using c) f) (Law.calls_map.2 (hn b)))
    rw [Functor.map_map]
    exact add_le_add (max_le (g _) (g _)) (doubles_namer L Γ keep (run_named cut b A) hW)
  have ordt b (o : Option (Fin N)) : Orderly L L.rel Says.pubs (fun _ _ => True) (fun a m => ∀ t ∈ o, t ∈ m.stolen → ¬ a)
      (stored keep ((fun r => r.1 ∧ r.2 = o) <$> run cut b A)) :=
    orderly_stored L _ (Order.Keeps.map ((ord b).mono fun _ _ h t e m a => h t m (a.2.trans e))) keep
  have split b : W.Pr (late L T (Prod.fst <$> F b)) = W.Pr (late L T ((fun r => r.1 ∧ r.2 = none) <$> F b)) +
      ∑ t, W.Pr (late L T ((fun r => r.1 ∧ r.2 = some t) <$> F b)) := by
    simp only [late_map]; rw [pr_split W _ Prod.fst Prod.snd, Fintype.sum_option]
  have none : W.Pr (late L T ((fun r => r.1 ∧ r.2 = none) <$> F false)) = W.Pr (late L T ((fun r => r.1 ∧ r.2 = none) <$> F true)) := by
    simp only [F, ← stored_map, fun b => twin_pr (late_twin L T (ordt b Option.none)) W]
    exact bits_stored L _ _ _ _ (by simp) cut keep _ _ A W
  have two (t : Fin N) : W.Pr (late L T ((fun r => r.1 ∧ r.2 = some t) <$> F false)) - W.Pr (late L T ((fun r => r.1 ∧ r.2 = some t) <$> F true)) =
      f false true t - f true true t := by
    have o b := (ordt b (some t)).mono fun a m h => h t rfl
    have e := bits_stored L true t True (some t) (by simp [asking, plan, source]) cut keep (tested T) (T.start, []) A W
    simp only [f, F, forall_const, ← stored_map, fun b => twin_pr (late_twin L T (o b)) W, fun b => fresh_play L T true t (o b)]
    rw [switch L t (o false), switch L t (o true), e]; ring
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl fun t _ => two t
  have a := (one false).trans (nm _ ▸ small false)
  have b := (one true).trans (nm _ ▸ small true)
  simp only [stored_map] at a b
  have a' := split false
  have b' := split true
  simp only [advantage, f, Finset.sum_sub_distrib, Fintype.sum_bool, Bool.false_eq_true, false_imp_iff, and_true, forall_const] at sum ⊢
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ## Means -/
section
variable [Fintype Ω]
def avg (f : Ω → ℝ) : ℝ := ∑ ω, f ω / card Ω
theorem avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g :=
  Finset.sum_le_sum fun ω _ => div_le_div_of_nonneg_right (h ω) (Nat.cast_nonneg _)
theorem avg_add (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by simp [avg, add_div, Finset.sum_add_distrib]
theorem avg_sub (f g : Ω → ℝ) : avg (fun ω => f ω - g ω) = avg f - avg g := by simp [avg, sub_div]
theorem avg_mul (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by simp [avg, Finset.mul_sum, mul_div_assoc]
theorem avg_sum {ι : Type} [Fintype ι] (f : ι → Ω → ℝ) : avg (fun ω => ∑ i, f i ω) = ∑ i, avg (f i) := by
  simp only [avg, Finset.sum_div]; exact Finset.sum_comm
theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
theorem avg_near {f g e : Ω → ℝ} (h : ∀ ω, |f ω - g ω| ≤ e ω) : |avg f| ≤ avg e + |avg g| := by
  have a := avg_mono fun ω => (abs_le.1 (h ω)).2
  have b := avg_mono (f := fun ω => g ω - f ω) (g := e) fun ω => by linarith [(abs_le.1 (h ω)).1]
  rw [avg_sub] at a b
  rw [abs_le]; constructor <;> linarith [le_abs_self (avg g), neg_abs_le (avg g)]
theorem abs_diff_le {ι : Type} [Fintype ι] {a b : ι → ℝ} {μ : ℝ} (ha : ∀ i, |a i| ≤ μ) (hb : ∀ i, |b i| ≤ μ) :
    |∑ i, (a i - b i)| ≤ 2 * card ι * μ := (Finset.abs_sum_le_sum_abs _ _).trans <| by
  simpa [mul_assoc, mul_left_comm] using Finset.sum_le_card_nsmul Finset.univ (fun i => |a i - b i|) (2 * μ)
    fun i _ => (abs_sub _ _).trans (by linarith [ha i, hb i])
end

/-! ## Fixing the primitive -/
theorem via_loop {Q' : Type} {A' : Q' → Type} (f : α → Prog Q A β) (h : (x : Q) → Prog Q' A' (A x)) (l : List α) :
    (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, ih]; rfl
section
variable (g : (c : C) → CA c)
theorem fixFront_map (f : α → β) (F : Front R X U Y Key Pub (Two CA V) P S N α) : fixFront g (f <$> F) = f <$> fixFront g F := via_map ..
theorem fixFront_stored (keep) (F : Front R X U Y Key Pub (Two CA V) P S N α) : fixFront g (stored keep F) = stored keep (fixFront g F) := by
  cases keep; rfl
  rw [stored_true, stored_true, fixFront_map, fixFront, via_serve, fixFront, serve_via]
  congr 2; funext c l
  rcases c with ((x | x | z) | _ | _ | _ | ⟨σ, j, j', _⟩) <;> simp only [store, via_map, via_call, serve_call]
  · rfl
  · cases l.find? (·.1 = σ) <;> simp; rfl
theorem fixFront_run [NeZero N] (cut b) (A : Attacker R X U Y Key Pub (Two CA V) P N) :
    fixFront g (run cut b A) = run cut b (fixAttacker g A) := by
  simp only [run, fixFront, fixAttacker, via_bind, via_call, via_map, via_serve, serve_via]
  congr 1; funext p; congr 2; funext c t
  rcases c with ((x | x | z) | _ | _ | _ | _ | _) <;> simp only [front, serve_call, via_map, via_call]
  · rfl
  all_goals split <;> simp only [via_map, via_call, via_bind, via_loop, via_pure]
variable [∀ c, Nonempty (CA c)] [∀ g, Nonempty (R g)] [Nonempty U] [∀ z, Nonempty (V z)]
theorem Counted.fewer {a o o' : Q → Bool} [∀ x, Nonempty (A x)] {p : Prog Q A α} {q d h} (c : Counted a o 1 q d h p) (e : ∀ x, o' x → o x)
    (e' : ∀ x, o' x → a x) : Counted a o' 1 q d h p := by
  have := counted_serve (n := 0) c (a' := a) (o' := o') (host := fun x (u : Unit) => (·, u) <$> call x)
    (fun x _ hx => ⟨_, reads_call hx (e x), rfl⟩) () (own_zero fun x _ hx => Law.calls_map.2 (z_call (by simpa using mt (e' x) hx)))
  rw [serve_still, via_self] at this
  simpa using this.map Prod.fst
theorem counted_via {Q' : Type} {A' : Q' → Type} {a o : Q → Bool} {a' o' : Q' → Bool} [∀ x, Nonempty (A x)] {p : Prog Q A α} {q d h}
    (c : Counted a o 1 q d h p) {f : (x : Q) → Prog Q' A' (A x)} (h₁ : ∀ x, a x → Reads a' o' (f x) (if o x then 1 else 0))
    (h₂ : ∀ x, ¬ a x → Law.Calls o' (f x) 0) : Counted a' o' 1 q d h (p.via f) := by
  have := counted_serve (n := 0) c (a' := a') (o' := o') (host := fun x (u : Unit) => (·, u) <$> f x)
    (fun x _ hx => ⟨_, h₁ x hx, rfl⟩) () (own_zero fun x _ hx => Law.calls_map.2 (h₂ x hx))
  rw [serve_still] at this
  simpa using this.map Prod.fst
theorem Queries.fix {q d h} {A : Attacker R X U Y Key Pub (Two CA V) P N} (c : Queries all q d h A) :
    Queries Sum.isRight q d h (fixAttacker g A) := by
  refine counted_via c (fun x hx => ?_) fun x hx => ?_ <;> rcases x with ((x | x | z) | _ | _ | _ | _ | _)
  all_goals first | exact reads_call rfl (fun _ => rfl) | exact z_call rfl | trivial | cases hx | exact (hx rfl).elim
theorem calls_fixFront {F : Front R X U Y Key Pub (Two CA V) P S N α} {n} (h : Law.Calls onProve F n) : Law.Calls onProve (fixFront g F) n :=
  calls_via_one (fun c => by rcases c with ((x | x | z) | _ | _ | _ | _) <;> first | trivial | exact Hop.calls_call _ le_rfl) h
end
end Vrf.Transparency.Post
