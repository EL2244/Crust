import Vrf.Symmetric.ManyQuantum.Proof.Back
/-! # From δ to the game of prediction -/
noncomputable section
namespace Vrf.Symmetric.Told.Named
open Classical Function Vrf.Math
open Vrf.Core hiding Played
open Vole (Bits Probe Wits Proof proving Plays notedAfter)
open Qrom (Counted Reads Table)
open Common hiding right
open Quantum (Code Tabled Attacker)
open Nizk (World own Asker Ask rom)
open scoped ENNReal
variable {G Z Y α : Type} {RG : G → Type} {V : Z → Type} {D : Told RG V} {m : ℕ} (N : D.Named) (salted : Z → Option D.R.St)
  [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (X : D.Mimic) [Fintype Y] [Nonempty Y] [Fintype (D.Point ⊕ D.Entry m)]

theorem prop {a b : PMF Prop} (h : mean a ind = mean b ind) : a = b := ext_mean fun φ => by
  have e (p : PMF Prop) : mean p φ = mean p ind * φ True + (1 - mean p ind) * φ False := by
    have s : mean p (fun y => ind (¬ y)) = 1 - mean p ind := ENNReal.eq_sub_of_add_eq (mean_ne_top p ind_le_one) (by
      rw [← mean_add, ← mean_const p 1]; exact mean_congr _ fun y _ => by by_cases y <;> simp [ind, *])
    rw [← s, ← mean_mul_const, ← mean_mul_const, ← mean_add]
    exact mean_congr _ fun y _ => by by_cases u : y; exacts [by simp [ind, eq_true u], by simp [ind, eq_false u]]
  rw [e, e, h]
/-- A bound through a root holds for the means. -/
theorem mean_root {β : Type} (p : PMF β) {f f' F : β → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (h₁ : ∀ b, f b ≤ 1) (h₂ : ∀ b, f' b ≤ 1) (h₃ : ∀ b, F b ≤ 1)
    (H : ∀ b, (f b).toReal - (f' b).toReal ≤ √(c * (F b).toReal)) : (mean p f).toReal - (mean p f').toReal ≤ √(c * (mean p F).toReal) := by
  have top {a : ℝ≥0∞} (h : a ≤ 1) : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have := Vole.le_root (y := (mean p f).toReal - (mean p f').toReal) (u := c * (mean p F).toReal) (k := 0) zero_le_one (by positivity) fun τ hτ => by
    have a : mean p f ≤ mean p f' + .ofReal (τ / 2) + .ofReal (c / (2 * τ)) * mean p F := AsconVrf.mean_lin p fun b => by
      have := (H b).trans (Vole.root_le (by positivity) hτ)
      rw [← ENNReal.ofReal_toReal (top (h₁ b)), ← ENNReal.ofReal_toReal (top (h₂ b)), ← ENNReal.ofReal_toReal (top (h₃ b)),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_div_right_comm] at this; linarith)
    rw [← ENNReal.ofReal_toReal (top (Common.mean_le_one p h₂)), ← ENNReal.ofReal_toReal (top (Common.mean_le_one p h₃)), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at a
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) a
    rw [mul_div_right_comm]; linarith
  simpa using this
def plain (A : N.Foe Y m) (pk : Fin m → D.F.PK) : Prog _ (Two (Two RG V) (D.F.keyed.probedAny m).Reply) (List (D.Guess m)) := do
  let d ← left (reads pk); let t ← sample (unif _)
  Prod.fst <$> (N.spied salted pk t A).serve (N.back pk X d) X.start
def searching (g₀ : Table (Two RG V)) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key) (n : ℕ) (A : N.Foe Y m) : D.Asking Prop := sample (unif _) >>= fun t => N.finder salted g₀ pk k t n A
variable {X} {ν : (z : Z) → PMF (V z)} {c q d h n : ℕ} {x e : ℝ} {A : N.Foe Y m} (γ : Table RG) (t₀ : Table V) (pk : Fin m → D.F.PK) (k : Fin m → D.F.Key)
def gameOn (κ : Option (Fin m) → D.C) (A : N.Foe Y m) (w : Prop) : World RG V Prop :=
  sample (unif _) >>= fun t => N.around (Math.join γ t₀) pk k t call (N.proved pk k fun i => κ (some i)) w (A.shadow pk)
variable (X) in
def predOn (n : ℕ) (A : N.Foe Y m) : World RG V Prop := (N.plain salted X A pk).serve (D.F.keyed.probedAny m).host (pk, (k, ()), []) >>=
  fun r => (D.F.keyed.probedAny m).predicts n r.1 r.2
theorem good_le (ok : D.Ok) (u : N.Ok ν c) (hx : X.Ok) (sa : N.Salts salted) (hA : A.Caps Sum.isLeft 1 q d h) (sound : ∀ t, Sound (Math.join γ t) pk k)
    (κ : Option (Fin m) → D.C) (W : Late X ν salted γ (truths γ t₀ pk k) (fun y => D.prover (κ (whose pk y.1)) y) q d h n x e)
    (T : X.Tidy fun s => ∃ e, stOf (Math.join γ t₀) pk k e = s) (hp : Plays 1 q d h n (N.searching salted (Math.join γ t₀) pk k (q + 1) A)) (w w') :
    let pr (p : World RG V Prop) := (fixed γ (aside ν p) True).toReal
    pr (N.gameOn γ t₀ pk k κ A w) - pr (N.gameOn γ t₀ pk k κ A w') ≤ √(4 * d + 1) * (√(pr (N.predOn salted X pk k (q + 1) A) + e) + x) := by
  intro pr
  have one (a p) : wonOn (D := D) a p ≤ 1 := mean_ind_le_one ..
  have game (w) : fixed γ (aside ν (N.gameOn γ t₀ pk k κ A w)) True = mean (unif _) fun t => mean W.ω fun o => wonOn (W.ans True o)
      (N.around (Math.join γ t₀) pk k t (N.swapped _ pk) (N.asked _ pk k) w (A.shadow pk)) :=
    (aside_sample ..).trans (congrArg _ (funext fun t => by rw [N.game_asks t ok u sound, W.real]))
  have find : (mean W.ω fun o => wonOn (W.ans False o) (N.searching salted (Math.join γ t₀) pk k (q + 1) A)) =
      mean (unif _) fun t => mean W.ω fun o => wonOn (W.ans False o) (N.finder salted (Math.join γ t₀) pk k t (q + 1) A) := by
    rw [mean_comm]; exact congrArg _ (funext fun o => by rw [wonOn, searching, lawWith_sample_seq, mean_bind]; rfl)
  have sim : fixed γ (aside ν ((X.run (N.searching salted (Math.join γ t₀) pk k (q + 1) A)).via (truths γ t₀ pk k).answer)) =
      fixed γ (aside ν (N.predOn salted X pk k (q + 1) A)) := aside_eq γ ν fun t₁ => by
    have l : (left (reads pk)).serve (D.F.keyed.probedAny m).host (pk, (k, ()), []) = (·, pk, (k, ()), []) <$> reads pk := by
      rw [left, serve_via]; exact (serve_at (fun _ => serve_call ..) _).trans (by rw [via_self])
    simp only [predOn, plain, searching, Mimic.run, serve_seq, l, serve_sample, _root_.map_bind, via_bind, via_sample, bind_map_left,
      LawfulMonad.bind_assoc, fixed_seq _ (reads pk), fixed_reads, PMF.pure_bind, fixed_seq _ (sample _), fixed_sample, datas_apart ok γ t₁ t₀]
    exact congrArg _ (funext fun t => prop (N.back_eq hx ok t₀ t₁ (sound t₁) T _ _))
  have r := W.root _ hp
  rw [find, sim] at r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg _))
  rw [← Real.sqrt_mul (by positivity)]
  simp only [pr, game]
  exact mean_root _ (by positivity) (fun _ => Common.mean_le_one _ fun _ => one ..) (fun _ => Common.mean_le_one _ fun _ => one ..) (fun _ => Common.mean_le_one _ fun _ => one ..)
    fun t => mean_root _ (by positivity) (fun _ => one ..) (fun _ => one ..) (fun _ => one ..) fun o =>
      N.pure_le salted k t u (sound t₀).apart W ok sa hA o w w'
theorem steady_root {E : Env G RG} (hE : Tabled E Qrom.all) {a b p₃ p₄ : Prog G RG Prop} {c : ℝ} (c0 : 0 ≤ c) (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (H : ∀ γ (τ : ℝ), 0 < τ → fixed γ a True ≤ fixed γ b True + .ofReal (c * (e / (2 * τ) + τ / 2 + x)) +
      .ofReal (c / (2 * τ)) * fixed γ p₃ True + fixed γ p₄ True) : E.Pr a - E.Pr b ≤ c * (√(E.Pr p₃ + e) + x) + E.Pr p₄ := by
  have := Vole.le_root (y := E.Pr a - E.Pr b) (k := c * x + E.Pr p₄) c0 (add_nonneg (E.pr_nonneg p₃) e0) fun τ hτ => by
    have := steady_of_tabled hE (Fin 4) ![a, b, p₃, p₄] ![1, -1, -(c / (2 * τ)), -1] (c * (e / (2 * τ) + τ / 2 + x)) fun γ => by
      have t (p : Prog G RG Prop) : fixed γ p True ≠ ⊤ := PMF.apply_ne_top _ _
      have t₁ := t b; have t₂ := t p₃; have t₃ := t p₄
      have := ENNReal.toReal_mono (by finiteness) (H γ τ hτ)
      rw [ENNReal.toReal_add (by finiteness) t₃, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add t₁ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at this
      simp only [Fin.sum_univ_four, Matrix.cons_val, fixed_pr]
      linarith
    simp only [Fin.sum_univ_four, Matrix.cons_val] at this
    rw [add_div]
    ring_nf at this ⊢; linarith
  linarith
set_option maxHeartbeats 600000 in
theorem tables_le [∀ z, Nonempty (V z)] (ok : D.Ok) (u : N.Ok ν c) (hx : X.Ok) (sa : N.Salts salted)
    (hA : A.Caps Sum.isLeft 1 q d h) (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (W : ∀ γ (wit : Wits D.R RG) (κ : D.R.St → D.C), wit.Valid → Late X ν salted γ wit (fun y => D.prover (κ y.1) y) q d h n x e)
    (T : ∀ P, X.Tidy P) (hp : ∀ g₀ pk k, Plays 1 q d h n (N.searching salted g₀ pk k (q + 1) A)) (γ : Table RG) (τ : ℝ) (hτ : 0 < τ) :
    let S := D.F.keyed.probedAny m
    let p₁ := aside ν (aside (fun _ => unif Y) ((Qrom.Normal.hashed (N.crowd m) Y id Qrom.Normal.named).bare.run A.shadow ()))
    let p₂ := aside ν (aside (fun _ => unif Y) (((Qrom.Normal.honest N.valued Y id Qrom.Normal.named).game fun _ => unif Y).run A.shadow ()))
    let p₃ := aside ν ((S.game (S.predicts (q + 1))).run (N.plain salted X A) ())
    let p₄ := aside ν ((fun y => (∃ i, ¬ D.good (y.2 i)) ∨ ¬ Injective y.1) <$> (D.F.keyed.crowd m).keygen)
    let C := ENNReal.ofReal (√(4 * d + 1) * (e / (2 * τ) + τ / 2 + x)); let C' := ENNReal.ofReal (√(4 * d + 1) / (2 * τ))
    fixed γ p₁ True ≤ fixed γ p₂ True + C + C' * fixed γ p₃ True + fixed γ p₄ True ∧
    fixed γ p₂ True ≤ fixed γ p₁ True + C + C' * fixed γ p₃ True + fixed γ p₄ True := by
  intro S p₁ p₂ p₃ p₄
  let t₀ : Table V := fun _ => Classical.arbitrary _
  let bad (y : (Fin m → D.F.PK) × (Fin m → D.F.Key)) := (∃ i, ¬ D.good (y.2 i)) ∨ ¬ Injective y.1
  have c0 := Real.sqrt_nonneg (4 * d + 1)
  intro C C'
  let κ := fixed (Math.join γ t₀) (D.F.keyed.crowd m).keygen
  have hκ (t) : fixed (Math.join γ t) (D.F.keyed.crowd m).keygen = κ := fixed_apart γ (crowd_apart ok) ..
  let ω := κ.bind fun y => (unif (Option (Fin m) → D.C)).map (y, ·)
  let at' (y : ((Fin m → D.F.PK) × (Fin m → D.F.Key)) × (Option (Fin m) → D.C)) : (N.crowd m).Pub × (N.crowd m).σ := (y.1.1, joined y.1.2 y.2)
  have st (t) : fixed (Math.join γ t) (N.crowd m).start = ω.map at' := by
    refine (fixed_map ..).trans ?_
    simp only [fixed_gens ok, hκ, ω, PMF.map_bind, PMF.map_comp]; rfl
  have drawn (t w y) : Qrom.Normal.drawn (unif Y) (Prod.fst <$> Qrom.Normal.play N.valued id Qrom.Normal.named (Math.join γ t) w A.shadow (at' y)) =
      fixed (Math.join γ t) (N.gameOn γ t₀ y.1.1 y.1.2 y.2 A w) := by
    rw [Qrom.Normal.drawn, Qrom.law_random_pi, AsconVrf.pi_same, gameOn, fixed_seq, fixed_sample]
    exact congrArg₂ PMF.bind (by congr) (funext fun s => N.play_eq _ _ s _ ok (value_apart γ t t₀ ..) w _)
  let real (y : ((Fin m → D.F.PK) × (Fin m → D.F.Key)) × (Option (Fin m) → D.C)) : World RG V Prop := aside (fun _ => unif Y)
    ((A.shadow y.1.1).serve (Qrom.Normal.hashed (N.crowd m) Y id Qrom.Normal.named).bare.host (at' y) >>= fun r => pure r.1)
  have split {p : World RG V Prop} (f : _ → World RG V Prop) (h : ∀ t, fixed (Math.join γ t) p = ω.bind fun y => fixed (Math.join γ t) (f y)) :
      fixed γ (aside ν p) True = mean ω fun y => fixed γ (aside ν (f y)) True :=
    .trans (congrArg (· True) (aside_eq γ ν fun t => (h t).trans (by rw [fixed_seq, fixed_sample]))) (aside_sample ..)
  have e₁ := split real fun t => by rw [Qrom.Normal.real_start, st, PMF.bind_map]; rfl
  have e₂ := split (fun y => N.gameOn γ t₀ y.1.1 y.1.2 y.2 A False) fun t => by
    rw [Qrom.Normal.ideal_eq N.valued, st, PMF.bind_map]; exact congrArg _ (funext fun y => drawn t False y)
  have e₃ := split (p := (S.game (S.predicts (q + 1))).run (N.plain salted X A) ()) (fun y => N.predOn salted X y.1.1 y.1.2 (q + 1) A) fun t => by
    simp only [Code.run, System.game, fixed_seq _ (_ <$> _), fixed_map, fixed_seq _ (D.F.keyed.crowd m).keygen, hκ, ω, PMF.bind_bind, PMF.bind_map,
      comp_def, PMF.bind_const]
    erw [fixed_seq, hκ, PMF.bind_bind]
    refine congrArg _ (funext fun y => ?_)
    erw [fixed_seq, fixed_sample, PMF.bind_bind]
    exact (congrArg _ (funext fun _ => PMF.pure_bind ..)).trans (PMF.bind_const _ (fixed _ (N.predOn salted X y.1 y.2 (q + 1) A)))
  have e₄ := split (p := bad <$> (D.F.keyed.crowd m).keygen) (fun y => pure (bad y.1)) fun t => by
    simp only [fixed_map, hκ, ω, PMF.bind_bind, PMF.bind_map, comp_def, fixed_pure, PMF.bind_const]; rfl
  rw [show fixed γ p₁ True = _ from e₁, show fixed γ p₂ True = _ from e₂, show fixed γ p₃ True = _ from e₃, show fixed γ p₄ True = _ from e₄]
  have sum {f g y b : _ → ℝ≥0∞} (H : ∀ x ∈ ω.support, f x ≤ g x + C + C' * y x + b x) : mean ω f ≤ mean ω g + C + C' * mean ω y + mean ω b :=
    (mean_mono _ H).trans_eq (by rw [mean_add, mean_add, mean_add, mean_const, mean_mul])
  have one (y) (hy : y ∈ ω.support) : let a := fixed γ (aside ν (real y)) True; let b := fixed γ (aside ν (N.gameOn γ t₀ y.1.1 y.1.2 y.2 A False)) True
      let s := C' * fixed γ (aside ν (N.predOn salted X y.1.1 y.1.2 (q + 1) A)) True; let z := fixed γ (aside ν (pure (bad y.1))) True
      a ≤ b + C + s + z ∧ b ≤ a + C + s + z := by
    intro a b s z
    have ez : z = ind (bad y.1) := (mean_ind_true (.pure (bad y.1))).symm.trans (mean_pure ..)
    by_cases hk : bad y.1
    · constructor <;> exact (PMF.coe_le_one ..).trans (le_add_left (ez.trans (ind_pos hk)).ge)
    obtain ⟨y₀, h₀, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨κ', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have sd (t) := sound_of (Math.join γ t) (hκ t ▸ h₀) hk
    have ea : a = fixed γ (aside ν (N.gameOn γ t₀ y₀.1 y₀.2 κ' A True)) True := congrArg (· True) (aside_eq γ ν fun t =>
      (Qrom.Normal.real_eq N.valued _ _ _ _ _ (at' (y₀, κ')) fun _ _ e => Prod.ext ((sd t).apart (congrArg (·.1) e)) (congrArg (·.2) e)).trans
        (drawn t True _))
    have g := N.good_le salted γ t₀ y₀.1 y₀.2 ok u hx sa hA sd κ' (W γ _ (fun s => κ' (whose y₀.1 s)) truths_valid) (T _) (hp ..)
    have lin {a b s : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hs : s ≠ ⊤) (h : a.toReal - b.toReal ≤ √(4 * d + 1) * (√(s.toReal + e) + x)) :
        a ≤ b + C + C' * s := by
      have := mul_le_mul_of_nonneg_left (Vole.root_le (u := s.toReal + e) (by positivity) hτ) c0
      rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_toReal hs, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_div] at this
      ring_nf at this h ⊢; linarith
    rw [ea]
    exact ⟨le_add_right (lin (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (g True False)),
      le_add_right (lin (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) (g False True))⟩
  exact ⟨sum fun y hy => (one y hy).1, sum fun y hy => (one y hy).2⟩
theorem derived_le [∀ z, Nonempty (V z)] {E : Env G RG} (hE : Tabled E Qrom.all) (ok : D.Ok) (u : N.Ok ν c) (hx : X.Ok) (sa : N.Salts salted)
    (hA : A.Caps Sum.isLeft 1 q d h) (x0 : 0 ≤ x) (e0 : 0 ≤ e)
    (W : ∀ γ (wit : Wits D.R RG) (κ : D.R.St → D.C), wit.Valid → Late X ν salted γ wit (fun y => D.prover (κ y.1) y) q d h n x e)
    (T : ∀ P, X.Tidy P) (hp : ∀ g₀ pk k, Plays 1 q d h n (N.searching salted g₀ pk k (q + 1) A)) : let S := D.F.keyed.probedAny m
    (N.honestly Y m).delta (Qrom.Normal.world (rom E ν) _ (unif Y)) (fun _ => unif Y) A.shadow ≤
      √(4 * d + 1) * (√(S.chance (rom E ν) (S.predicts (q + 1)) (N.plain salted X A) + e) + x) + D.F.keyed.flawed m D.good (rom E ν) := by
  intro S
  refine (((Qrom.Normal.cases _ _ _).1 _ _ _ _).1 (Qrom.Normal.honest N.valued Y id Qrom.Normal.named) A.shadow).trans_le ?_
  unfold System.Sim.delta System.real System.chance Keyed.flawed
  rw [Qrom.Normal.world_pr, Qrom.Normal.world_pr, Nizk.rom_pr, Nizk.rom_pr, Nizk.rom_pr, Nizk.rom_pr]
  have k := N.tables_le salted ok u hx sa hA x0 e0 W T hp
  have a := steady_root hE (Real.sqrt_nonneg _) x0 e0 fun γ τ hτ => (k γ τ hτ).1
  have b := steady_root hE (Real.sqrt_nonneg _) x0 e0 fun γ τ hτ => (k γ τ hτ).2
  exact abs_sub_le_iff.2 ⟨a, b⟩
end Vrf.Symmetric.Told.Named
