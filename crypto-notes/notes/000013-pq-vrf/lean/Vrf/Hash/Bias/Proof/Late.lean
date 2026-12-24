import Vrf.Hash.Bias.Proof.Worlds
import Vrf.Hash.Bias.Proof.Fresh
import Common.OracleGames.Proof.NestLaw
import Common.OracleGames.Proof.Chains
import Quantum.Textbook.Proof.Basic
/-! The bound on late inputs. The check of an opening may depend on the registration. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Database
open scoped ENNReal
variable {X Y Key In Lab Show K B : Type} [Fintype Y] [Nonempty Y] [Fintype Lab] (S : Paths X Y Key In)
  [Fintype S.Dg] [Fintype S.Sec] (β : K → PMF B) (place : K × B → Lab → Option (Key × In)) (W : K × B → List (Lab × Y) → Prop)
abbrev Name (Lab : Type) := Lab × (S.Dg ⊕ S.Sec)
/-- Another check and other links on the same points. -/
abbrev Rule := (Key × In → S.Sec → S.Pf → Program X Y Bool) × (X → Y → X ⊕ Key → Prop)
@[reducible] def Paths.under (r : Rule S) : Paths X Y Key In := { S with opens := r.1, feeds := r.2 }
variable (r : K → Rule S)
def lateGame : Game X Y K (B × (Name S Lab → Y)) (Kept K B (Name S Lab) Y) Empty where
  start := .pure none
  draw _ k := fresh β k
  next s k r := s.or (some ((k, r.1), r.2))
  wins s D := S.Clash (fun x y => (x, y) ∈ D) ∨ ∃ f ∈ s, (S.under (r f.1.1)).Shown (fun x y => (x, y) ∈ D) (place f.1) f.2 (W f.1)
  load _ i := i.elim
  top := 1
def price (s : Option (K × B)) : ℝ≥0∞ := s.elim 0 fun f => mean (unif (Lab → Y)) fun g => ind (Meets (W f) g)
variable {S β place W r} {γ μ : ℝ} {a n N : ℕ}
theorem lateGame_ok (ok₀ : S.Ok γ) (ok : ∀ k, (S.under (r k)).Ok γ)
    (keys : ∀ k, ∃ keys : Finset Key, keys.card ≤ a ∧ ∀ b l, ∀ u ∈ place (k, b) l, u.1 ∈ keys) :
    (lateGame S β place W r).Priced N ((N + a) * (1 / Fintype.card Y + γ)) 0 fun s => price W (s.map (·.1)) := by
  have hy : (0 : ℝ) ≤ 1 / Fintype.card Y := by positivity
  have hγ := ok₀.rare.1
  refine ⟨⟨fun s hs => ⟨?_, fun i => i.elim⟩, fun s D D' _ h => ⟨?_, fun i => i.elim⟩, fun s D x f n _ => ?_,
    fun _ _ _ i => i.elim, fun _ _ k _ _ => ⟨fun _ i => i.elim, fun _ => pr_one ..⟩⟩, fun s hs => ?_, fun s k => ?_,
    fun s D k t _ n => ?_⟩
  · cases (PMF.mem_support_pure_iff ..).1 hs; simp [lateGame, Paths.Clash]
  · exact Or.imp (·.mono fun _ _ _ e => h e) fun ⟨f, a, b⟩ => ⟨f, a, b.mono fun _ _ _ e => h e⟩
  · obtain ⟨n, n'⟩ := not_or.1 n
    obtain ⟨ρ, ok, ks, hk, sub⟩ : ∃ ρ, (S.under ρ).Ok γ ∧ ∃ ks : Finset Key, ks.card ≤ a ∧
        ∀ f ∈ s, r f.1.1 = ρ ∧ ∀ l, ∀ u ∈ place f.1 l, u.1 ∈ ks := by
      rcases s with _ | f
      · exact ⟨(S.opens, S.feeds), ok₀, ∅, by simp, by simp⟩
      · obtain ⟨ks, u, v⟩ := keys f.1.1; exact ⟨_, ok f.1.1, ks, u, by rintro _ ⟨⟩; exact ⟨rfl, v _⟩⟩
    have m y u v (_ : S.Plain u) (h : (u, v) ∈ insert (x, y) D) : (u, v) ∈ D ∨ (u = x ∧ v = y) := by simpa [or_comm] using h
    refine le_trans (pr_mono _ (E' := fun y => (ρ.2 x y (.inl x) ∨ ∃ d ∈ D, y = d.2 ∨ ρ.2 x y (.inl d.1)) ∨
      ∃ pk ∈ ks, ρ.2 x y (.inr pk)) ?_) ((pr_or ..).trans ?_)
    · rintro y (w | ⟨f, hf, w⟩)
      · obtain ⟨x', -, e⟩ := (w.mono (m y)).new n
        exact .inl (.inr ⟨_, e, .inl rfl⟩)
      · obtain ⟨e, sub'⟩ := sub f hf
        rw [e] at w
        rcases ok.feeds (w.mono (m y)) fun k => n' ⟨f, hf, e ▸ k⟩ with ⟨_, rfl | ⟨-, _, e⟩, k⟩ | ⟨l, u, hu, k⟩
        · exact .inl (.inl k)
        · exact .inl (.inr ⟨_, e, .inr k⟩)
        · exact .inr ⟨_, sub' l u hu, k⟩
    · have h1 := ok.meets D (·.2) (fun d => .inl d.1) x
      have h2 := pr_exists ks (unif Y) (fun pk y => ρ.2 x y (.inr pk)) fun _ _ => ok.rare.2 ..
      have h3 : (D.card + 1 : ℝ) ≤ N := by exact_mod_cast f.2.1
      have h4 : (ks.card : ℝ) ≤ a := by exact_mod_cast hk
      have h5 : (0 : ℝ) ≤ a := a.cast_nonneg
      nlinarith
  · cases (PMF.mem_support_pure_iff ..).1 hs; rfl
  · rcases s with _ | f
    · exact zero_le
    · exact (Common.mean_const (fresh β k) _).ge
  · rcases s with _ | f
    · rw [ofReal_pr]
      refine (add_zero _).trans_le ?_
      show Common.mean (fresh β k) _ ≤ Common.mean (fresh β k) _
      simp only [fresh, Common.mean_bind, Common.mean_map]
      refine mean_mono _ fun b _ => le_trans (mean_ind_mono _ fun ω _ h => ?_)
        (((ok k).fresh (place := place (k, b)) (fun x y y' u v => ?_) (not_or.1 n).1 (W (k, b))).trans (Common.mean_const _ _).ge)
      · rcases h with h | ⟨_, ⟨⟩, h⟩
        · exact absurd h (not_or.1 n).1
        · exact h
      · cases t _ u _ v rfl; rfl
    · rw [pr_false (E := fun b => (lateGame S β place W r).wins ((lateGame S β place W r).next (some f) k b) D) _ fun _ => n, ENNReal.ofReal_zero, zero_add]; exact (Common.mean_const (fresh β k) _).ge
/-- The host that draws through a step of the database game. -/
def steps (spot : K × B → X → Option (Name S Lab)) : (c : X ⊕ K) → Kept K B (Name S Lab) Y →
    Prog (Call X K) (Call.Reply Y (B × (Name S Lab → Y))) (Two (fun _ => Y) (fun _ => B) c × Kept K B (Name S Lab) Y)
  | .inl x, s => (·, s) <$> (reading spot s).asks _ K x
  | .inr k, s => s.elim ((fun r => (r.1, some ((k, r.1), r.2))) <$> call (R := Call.Reply Y _) (.step k)) fun f => pure (f.1.2, s)
theorem allowed_eq (A : Owner X Y K B Show) :
    mean (random (A.serve (register β) none)) (fun r => price W r.2) = .ofReal (allowed β W A) := by
  rw [allowed, late, ofReal_pr]
  refine le_antisymm (random_le fun g => le_of_eq ?_) (random_le fun g => le_of_eq (Eq.symm ?_)) <;>
  · rw [fixed_seq, Common.mean_bind]
    refine mean_congr _ fun r _ => ?_
    rcases r.2 with _ | f
    · simp [price, fixed, Prog.pure_eq]
    · simp [price, fixed_map, sample, fixed]
theorem steers_le {V : K × B → Show → Program X Y (List (Lab × Y))} (ok₀ : S.Ok γ)
    (ok : ∀ k, (S.under (r k)).Ok γ) (hV : ∀ f σ, (S.under (r f.1)).Checks n (place f) (V f σ))
    (inj : ∀ f l l' u, u ∈ place f l → u ∈ place f l' → l = l')
    (keys : ∀ k, ∃ keys : Finset Key, keys.card ≤ a ∧ ∀ b l, ∀ u ∈ place (k, b) l, u.1 ∈ keys)
    (hid : ∀ k u, pr (β k) (fun b => ∃ l, u ∈ place (k, b) l) ≤ μ) (hμ : 0 ≤ μ) {A : Owner X Y K B Show} {e x e'}
    (sf : Safe Sum.isLeft A n N e)
    (rp : ReprogramMany.Resists (Frame.mark Sum.isLeft) (framed fun _ : Unit => A) 1 n 1 μ x e') :
    ∃ P, 0 ≤ P ∧ Near (steers β V W A) P x e' ∧ P ≤ e ((N + a) * (1 / Fintype.card Y + γ)) (allowed β W A) := by
  choose V' same plain backs using hV
  let spot f := S.spot (place f)
  let pts f : List X := (Finset.univ : Finset (Name S Lab)).toList.filterMap fun u => (place f u.1).map fun a => S.keyed (a, u.2)
  have hp f x : x ∈ pts f ↔ (spot f x).isSome := by
    simp only [pts, spot, Paths.spot, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and, Option.map_eq_some_iff,
      Option.isSome_dite, Option.mem_def, eq_comm (a := x)]
  have hs f : Names (spot f) := fun x x' i h h' => by
    obtain ⟨a, u, rfl⟩ := Paths.spot_some h
    obtain ⟨a', u', rfl⟩ := Paths.spot_some h'
    cases u.symm.trans u'; rfl
  let fin (σ : Show) (s : Option (K × B)) : Program X Y Bool := s.elim (pure false) fun f => (decide <| Holds (W f) ·) <$> V' f σ
  have pl σ s : Law.Plain (fun _ => true) (fin σ s) n := by
    rcases s with _ | f
    · trivial
    · exact (plain f σ).bind (b := 0) (f := fun L => .ret (decide <| Holds (W f) L)) fun _ => trivial
  let H := around (resets β pts) none fun σ s => (fin σ s).via (askit B)
  have fit : H.Fits _ (· matches .ask _) (· matches .ask _) (framed fun _ => A) 1 n := around_fits (o := Sum.isLeft) _ _ _
    (fun | .inl x, s, _ => ⟨askit B x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩)
    (fun | .inl x, _, h => absurd rfl h
         | .inr k, none, _ => ⟨le_rfl, fun _ => trivial⟩
         | .inr k, some _, _ => trivial)
    (fun σ s => calls_askit (pl σ s) _) A
  have near := (rp X B Y H fit (by
    rw [around_run]
    refine sets_once β A fin fun k z => ?_
    by_cases h : ∃ u, z = S.keyed u
    · obtain ⟨u, rfl⟩ := h
      refine le_trans (mean_ind_mono _ fun b _ h => ?_) ((pr_le_iff hμ).1 (hid k u.1))
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hp ..).1 h)
      obtain ⟨a, ha, e⟩ := Paths.spot_some hw
      cases S.keyed.injective e; exact ⟨_, ha⟩
    · refine (mean_le _ fun b _ => (ind_neg fun c => ?_).le).trans zero_le
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hp ..).1 c)
      obtain ⟨a, -, e⟩ := Paths.spot_some hw
      exact h ⟨_, e⟩)).1
  rw [around_run, ReprogramMany.chance, ReprogramMany.chance, world_false, world_true β A fin hs hp, ← pr_true, ← pr_true] at near
  refine ⟨_, pr_pos .., Eq.mpr (congrArg (Near · _ x e') ?_) near, le_of_eq_of_le ?_ (bridge (Γ := lateGame S β place W r) (h := steps spot)
    (h' := ideal β spot) sf (mul_nonneg (by positivity) (add_nonneg (by positivity) ok₀.rare.1)) (pr_pos ..)
    (lateGame_ok ok₀ ok keys) rfl rfl (fun | .inl x, s, _ => ⟨_, plain_asks x, rfl⟩)
    (fun | .inl x, _, h => absurd rfl h
         | .inr k, none, _ => ⟨le_rfl, fun _ => trivial⟩
         | .inr k, some _, _ => trivial)
    (fun | .inl x, t, D => by simp [steps, ideal, serve_asks]
         | .inr k, none, _ => rfl
         | .inr k, some _, _ => rfl)
    (reading spot) (fun σ t => fin σ (t.map (·.1))) (fun _ _ => pl ..) (fun b _ => b = true) ?_
    ((state_same β A (price W) _).trans (allowed_eq A)).le)⟩
  · refine le_antisymm (pr_le_of (random_le fun g => le_of_eq ?_)) (pr_le_of (random_le fun g => le_of_eq (Eq.symm ?_))) <;>
    · simp only [fixed_seq, Common.mean_bind]
      refine mean_congr _ fun r _ => ?_
      rcases r.2 with _ | f
      · simp [fin, fixed, Prog.pure_eq]
      · simp [fin, fixed_map, same]
  · rw [← _root_.map_bind, random, lazy_map, pr_map]; rfl
  · rintro g σ (_ | f) r D hr hD e
    · cases hr; cases e
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 ((run_map ..).symm.trans hr)
    refine .inr ⟨f, rfl, Paths.shown_of (backs _ _ _ _ _ hw) (fun x hx p => ?_) (fun l a ha t => ?_) (of_decide_eq_true e)⟩
    · have : reading spot (some f) x = .inr (x, id) := by simp [reading, stored, spot, Paths.spot_plain (S := S) p]
      simpa [Reading.hash, this] using hD x hx _ this
    · simp [Reading.hash, reading, stored, spot, Paths.spot_keyed (inj f.1) ha]
theorem lateBound (claim : PricedClaim) : Late := by
  intro X Y Key In Lab Show K B _ _ _ S β place V W n a γ μ ok hV inj keys hid hμ c
  have := ok.finite.1; have := ok.finite.2.1
  let := Fintype.ofFinite S.Dg; let := Fintype.ofFinite S.Sec
  have hc : 0 ≤ c := add_nonneg (by positivity) ok.rare.1
  refine ⟨fun A q h => ?_, fun A q d k h => ?_⟩
  · obtain ⟨P, p0, near, le⟩ := steers_le (W := W) (r := fun _ => (S.opens, S.feeds)) ok (fun _ => ok) hV inj keys hid hμ ((safe claim _ n).1 A q h) ((redrawn _ n hμ).1 A q h)
    have := chains.2.2.2 _ _ _ _ (pr_pos ..) near
    rw [add_zero, Real.sq_sqrt (by positivity)] at this
    simp only [Within, Bool.false_eq_true, if_false]
    push_cast at le
    have : (q + n : ℝ) * ((q + n + a) * c) ≤ (q + n + a) ^ 2 * c := by
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [a.cast_nonneg (α := ℝ)]) (by positivity)
    have : (q + n : ℝ) * μ ≤ (q + n + a) * μ := mul_le_mul_of_nonneg_right (by linarith [a.cast_nonneg (α := ℝ)]) hμ
    simp only [steers, late, c] at *
    linarith
  · obtain ⟨P, p0, near, le⟩ := steers_le (W := W) (r := fun _ => (S.opens, S.feeds)) ok (fun _ => ok) hV inj keys hid hμ ((safe claim _ n).2 A q d k h) ((redrawn _ n hμ).2 A q d k h)
    simp only [Within, if_true]
    generalize q + k = q at *
    have h1 : √(P + (q + n) * μ) ≤ √P + √((q + n) * μ) := Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [add_sq, Real.sq_sqrt p0, Real.sq_sqrt (by positivity)]; nlinarith [Real.sqrt_nonneg P, Real.sqrt_nonneg ((q + n) * μ)]⟩
    have h2 : √((q + n) * μ) ≤ √((q + n + a) * μ) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith [a.cast_nonneg (α := ℝ)]) hμ)
    have h3 := Real.sqrt_le_iff.2 ⟨by positivity, le⟩
    have h4 : (q + n : ℝ) * √(10 * ((((q + n : ℕ) : ℝ) + a) * c)) ≤ √(10 * (q + n + a) ^ 3 * c) := by
      rw [show 10 * (q + n + a : ℝ) ^ 3 * c = (q + n + a) ^ 2 * (10 * ((q + n + a) * c)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [a.cast_nonneg (α := ℝ)]) (Real.sqrt_nonneg _)
    unfold Near at near
    linarith
end Vrf.Hash.Bias
