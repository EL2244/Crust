import Vrf.Qrom.Proof.Rerand.Runs
import Vrf.Qrom.Proof.Rerand.Hash
/-! # The laws of cells, the games as runs on pairs, and the chance of a fragile request -/
noncomputable section
namespace Vrf.Qrom.Rerand
open Classical Common Quantum Function Reset
open Puncture (tab)
open scoped ENNReal
variable {Q Ω : Type} {R : Q → Type} (E : Env Q R)

theorem pr_draw (ω : PMF Ω) (f : Ω → Prog Q R Prop) : E.Pr (sample ω >>= f) = (Common.mean ω fun s => E.law (f s) True).toReal := by
  refine congrArg ENNReal.toReal ?_
  simp only [← mean_ind_true, Env.law, sample, bind_eq, Prog.bind, lawWith, Common.mean_bind, Common.mean_map]
  exact Common.mean_comm ..
theorem law_tab {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) (k : V z → Prog (Q ⊕ Z) (Two R V) α) (e) :
    lawWith (tab E g) (.ask (.inr z) k) e = lawWith (tab E g) (k (g z)) e := by rw [lawWith, tab, PMF.pure_bind]
theorem upd_self {Z : Type} {_ : DecidableEq Z} {W : Z → Type} (a : Z) (v : W a) (f : (z : Z) → W z) : update f a v a = v :=
  update_self a v f
theorem mass_le {p : PMF Ω} {T : Ω → Prop} {ε : ℝ} (h : Core.mass p {s | T s} ≤ ε) : Common.mean p (fun s => ind (T s)) ≤ .ofReal ε := by
  rw [mean_ind, ← ENNReal.ofReal_toReal (event_ne_top p _)]; exact ENNReal.ofReal_le_ofReal h
/-- Bounds at each draw pass to the mean, since `loss` is concave. -/
theorem mean_loss (ω : PMF Ω) {F G δ : Ω → ℝ≥0∞} (hF : ∀ s, F s ≤ 1) (hG : ∀ s, G s ≤ 1) (hδ : ∀ s, δ s ≠ ⊤) {bad : Ω → Prop}
    {ε β e : ℝ} {j q d c : ℕ} (h0 : 0 ≤ ε) (hβ : 0 ≤ β) (he : 0 ≤ e) (mδ : Common.mean ω δ ≤ .ofReal ε)
    (mb : Common.mean ω (fun s => ind (bad s)) ≤ .ofReal β)
    (h : ∀ s, ¬ bad s → (F s).toReal ≤ (G s).toReal + e + loss j q d c (δ s).toReal) :
    (Common.mean ω F).toReal ≤ (Common.mean ω G).toReal + β + e + loss j q d c ε := by
  set A : ℝ := j * q * d
  have hA : 0 ≤ A := by positivity
  have := le_of_all_t (a := (Common.mean ω F).toReal - ((Common.mean ω G).toReal + β + e + 2 * c * ε)) (u := 2) (v := 2 * (A * ε))
    two_pos.le (by positivity) fun t ht => by
      have all := mean_le_add_bad ω (g' := fun s => G s + .ofReal (e + 2 * t) + .ofReal (2 * c + 2 * A / t) * δ s) (B := bad) hF
        fun s _ hs => by
          have x0 := ENNReal.toReal_nonneg (a := δ s); have g0 := ENNReal.toReal_nonneg (a := G s)
          rw [← ENNReal.ofReal_toReal (hδ s), ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hG s)),
            ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hF s))]
          simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
          refine ENNReal.ofReal_le_ofReal ((h s hs).trans ?_)
          have s2 := Real.sq_sqrt (mul_nonneg hA x0)
          have : 0 ≤ (√(A * (δ s).toReal) - t) ^ 2 / t := by positivity
          have e2 : (√(A * (δ s).toReal) - t) ^ 2 / t = A / t * (δ s).toReal + t - 2 * √(A * (δ s).toReal) := by
            rw [sub_sq, s2]; field_simp; ring
          have e3 : 2 * A / t = 2 * (A / t) := by ring
          rw [loss, e3]; linarith
      simp only [Common.mean_add, Common.mean_const, Common.mean_mul] at all
      replace all := all.trans (add_le_add (add_le_add_right (mul_le_mul_right mδ _) _) mb)
      have g0 := ENNReal.toReal_nonneg (a := Common.mean ω G)
      rw [← ENNReal.ofReal_toReal (mean_ne_top ω hF), ← ENNReal.ofReal_toReal (mean_ne_top ω hG)] at all
      simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all
      have e : (2 * c + 2 * A / t) * ε = 2 * c * ε + 2 * (A * ε) / t := by ring
      linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 all]
  rw [show 2 * (2 * (A * ε)) = 2 ^ 2 * (A * ε) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq two_pos.le] at this
  rw [loss]; linarith

namespace Setting
variable (S : Setting)
/-! ## Cells -/
def cell (t : S.Samples) : PMF (S.Y × S.W) := (unif S.Cell).map (S.pair t)
theorem cell_eq (t : S.Samples) : S.cell t =
    ((unif _).map (subsum t)).bind fun p => (unif S.C).map fun c => (S.hash c p.1, S.guess c p) :=
  ext_mean fun φ => by simp only [cell, Common.mean_map, Common.mean_bind, mean_unif_prod]; rfl
variable {S} {all : Bool} {τ : ℝ}
theorem Sound.pairs (h : S.Sound all τ) :
    unif (S.Y × S.W) = (unif (S.B × S.V)).bind fun p => (unif S.C).map fun c => (S.hash c p.1, S.guess c p) :=
  h.exact.symm.trans (ext_mean fun φ => by
    simp only [Common.mean_map, Common.mean_bind]; rw [mean_unif_prod, Common.mean_comm])
theorem Sound.uniform (h : S.Sound all τ) (t : S.Samples) :
    excess (S.cell t) (unif _) ≤ excess ((unif _).map (subsum t)) (unif _) := by
  rw [cell_eq, h.pairs]; exact excess_bind_left ..
/-- The distance of a cell on real samples from one whose hash value is uniform and whose guess is near. -/
def off (S : Setting) (k : S.K) (b : Fin S.m → S.B) (e : Fin S.m → S.V) : ℝ≥0∞ :=
  excess ((unif _).map (subsum b)) (unif _) + Common.mean (S.cell (S.noisy k b e)) fun z => ind (¬ S.near (S.value k z.1) z.2)
theorem Sound.real (h : S.Sound all τ) (k b e) : ∃ P : PMF (S.Y × S.W), P.map Prod.fst = unif S.Y ∧
    (∀ z ∈ P.support, S.near (S.value k z.1) z.2 ∨ z.2 = S.value k z.1) ∧ excess (S.cell (S.noisy k b e)) P ≤ S.off k b e := by
  let fix (z : S.Y × S.W) := if S.near (S.value k z.1) z.2 then z else (z.1, S.value k z.1)
  obtain ⟨P, h₁, h₂, h₃⟩ := with_first ((S.cell (S.noisy k b e)).map fix) (unif S.Y) (S.value k)
  refine ⟨P, h₁, fun z hz => (h₂ z hz).elim (fun a => ?_) .inr, (excess_triangle _ _ _).trans ((add_le_add ?_ (h₃.trans ?_)).trans_eq (add_comm ..))⟩
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 a
    by_cases n : S.near (S.value k y.1) y.2 <;> simp [fix, n]
  · have := excess_map_map (S.cell (S.noisy k b e)) id fix
    rw [PMF.map_id, ← mean_ind] at this
    exact this.trans (mean_ind_mono _ fun z _ hz n => hz (by simp [fix, n]))
  · have e1 : ((S.cell (S.noisy k b e)).map fix).map Prod.fst =
        ((unif _).map (subsum b)).bind fun p => (unif S.C).map (S.hash · p) := ext_mean fun φ => by
      have a (z) : (fix z).1 = z.1 := by unfold fix; split_ifs <;> rfl
      have f (s) : (subsum (S.noisy k b e) s).1 = subsum b s := by
        simp only [subsum, Prod.fst_sum, apply_ite Prod.fst]; rfl
      simp only [cell_eq, Common.mean_map, Common.mean_bind, a, f]
    have e2 : unif S.Y = (unif S.B).bind fun p => (unif S.C).map (S.hash · p) := ext_mean fun φ => by
      have := congrArg (Common.mean · fun z => φ z.1) h.pairs
      simpa only [Common.mean_map, Common.mean_bind, mean_unif_prod, Common.mean_const] using this
    rw [e1, e2]; exact excess_bind_left ..
theorem leftover_nonneg : 0 ≤ S.leftover := by unfold leftover; positivity
/-- The draw of key, shown value, noise and first parts. -/
def draws (S : Setting) : PMF ((S.K × S.I × (Fin S.m → S.V)) × (Fin S.m → S.B)) := S.χ.bind fun s => (unif _).map (s, ·)
theorem Sound.nonneg (h : S.Sound all τ) : 0 ≤ τ := ENNReal.toReal_nonneg.trans h.tail
theorem Sound.mean_off (h : S.Sound all τ) : Common.mean S.draws (fun s => S.off s.1.1 s.2 s.1.2.2) ≤ .ofReal (S.leftover + τ) := by
  rw [ENNReal.ofReal_add leftover_nonneg h.nonneg]
  simp only [off, Common.mean_add]
  refine add_le_add ?_ (le_trans (le_of_eq ?_) (mass_le h.tail))
  · simp only [draws, Common.mean_bind, Common.mean_map, Common.mean_const]
    refine leftover_hash.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold leftover; gcongr
    exact Fintype.card_le_of_surjective _ Prod.fst_surjective
  · simp only [draws, cell, Common.mean_bind, Common.mean_map, mean_bind', mean_pure']

/-! ## Runs on pairs -/
variable (S)
def rd : (c : Ask S.X) → S.Y × S.W → S.Reply c | .hash _, p => p.1 | .request x, p => S.g x p.1 p.2
def up (stop : Option Prop) : Ask S.X → S.Y × S.W → Prop → Prop
  | .hash _, _, s => s
  | .request x, p, s => stop.elim s fun _ => s ∨ S.fragile x p.1 p.2
def fin (stop : Option Prop) (a s : Prop) : Prop := if s then stop.getD a else a
/-- The run on cells of the law `ν`. -/
abbrev play (stop : Option Prop) (f : Prop → Prop → Prop) (ν : PMF (S.Y × S.W)) (p : Asks R S.Reply Prop) : Prog Q R Prop :=
  aside (fun _ : S.X => ν) (run S.rd (S.up stop) f p False)
theorem pr_reduction (stop) (D : S.Player R) (i t) :
    E.Pr ((S.reduction R stop).run D (i, t)) = E.Pr (S.play stop (fin stop) (S.cell t) (D i)) := by
  refine .trans (congrArg (fun p => E.Pr (aside _ p)) ?_) (pr_mapped S.rd (S.up stop) (fin stop) E _ (fun _ => S.pair t) (D i) False)
  suffices ∀ (p : Asks R S.Reply Prop) s, (p.serve (S.reduction R stop).host (t, s)).bind
    (fun r => (S.reduction R stop).last r.1 r.2) = run _ _ (fin stop) p s from this _ _
  intro p s
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask c k ih => rcases c with y | x | x <;> cases stop <;> exact congrArg (Prog.ask _) (funext fun r => ih _ _)
def truth (k : S.K) : PMF (S.Y × S.W) := (unif S.Y).map fun y => (y, S.value k y)
theorem real_eq (D : S.Player R) :
    S.real E D = (Common.mean S.draws fun s => E.law (S.play none (fun a _ => a) (S.truth s.1.1) (D s.1.2.1)) True).toReal := by
  rw [real, pr_draw]
  simp only [draws, Common.mean_bind, Common.mean_map, Common.mean_const]
  refine congrArg _ (congrArg _ (funext fun s => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_))
  refine .trans (congrArg (fun p => E.Pr (aside _ p)) ?_)
    (pr_mapped S.rd (S.up none) (fun a _ => a) E _ (fun _ y => (y, S.value s.1 y)) (D s.2.1) False)
  exact run_via _ _ _ (fun _ => rfl) (fun | .hash _ => rfl | .request _ => rfl) _ _

/-! ## Two oracles -/
def host₂ (stop : Option Prop) : (c : Q ⊕ Ask S.X) → Prop → OnTwo R S.X S.Y S.W (Two R S.Reply c × Prop)
  | .inl y, s => .ask (.inl y) fun r => .ret (r, s)
  | .inr (.hash x), s => .ask (.inr (.inl x)) fun y => .ret (y, s)
  | .inr (.request x), s => .ask (.inr (.inl x)) fun y => .ask (.inr (.inr x)) fun w => .ret (S.g x y w, S.up stop (.request x) (y, w) s)
def run₂ (stop : Option Prop) (f : Prop → Prop → Prop) (p : Asks R S.Reply Prop) (s : Prop) : OnTwo R S.X S.Y S.W Prop :=
  (p.serve (S.host₂ stop) s).bind fun r => .ret (f r.1 r.2)
theorem run₂_hash (stop f x) (k : _ → Asks R S.Reply Prop) (s) : S.run₂ stop f (.ask (.inr (.hash x)) k) s =
    .ask (.inr (.inl x)) fun y => S.run₂ stop f (k y) s := rfl
theorem run₂_request (stop f x) (k : _ → Asks R S.Reply Prop) (s) : S.run₂ stop f (.ask (.inr (.request x)) k) s =
    .ask (.inr (.inl x)) fun y => .ask (.inr (.inr x)) fun w => S.run₂ stop f (k (S.g x y w)) (S.up stop (.request x) (y, w) s) := rfl
abbrev apart : (z : S.X ⊕ S.X) → PMF (Cells S.X S.Y S.W z) := laws (fun _ => unif S.Y) fun _ => unif S.W
theorem pr_run₂ (stop f) (p : Asks R S.Reply Prop) :
    E.Pr (aside S.apart (S.run₂ stop f p False)) = E.Pr (S.play stop f (unif _) p) := by
  rw [play, unif_prod, ← pr_same E (same_both (fun _ => unif S.Y) (fun _ => unif S.W) (fun _ => Prod.mk) _)]
  have key (g e) (s) : lawWith (tab E g) (S.run₂ stop f p s) e =
      lawWith (tab E g) ((run S.rd (S.up stop) f p s).via (both fun _ => Prod.mk)) e := by
    induction p generalizing s e with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext fun b => ih b e s)
    | ask c k ih =>
      rcases c with y | x | x
      · exact congrArg (E.answer y e).bind (funext fun r => ih _ _ _)
      · rw [run₂_hash, law_tab, ih]
        exact ((law_tab E g _ _ e).trans (law_tab E g _ _ e)).symm
      · rw [run₂_request, law_tab, law_tab, ih]
        exact ((law_tab E g _ _ e).trans (law_tab E g _ _ e)).symm
  exact le_antisymm (by_tables E _ _ _ fun g _ e => by simp only [Quantum.mean, key, le_refl])
    (by_tables E _ _ _ fun g _ e => by simp only [Quantum.mean, key, le_refl])
theorem ideal_eq (D : S.Player R) :
    S.ideal E D = (Common.mean S.μ fun i => E.law (S.play none (fun a _ => a) (unif _) (D i)) True).toReal := by
  rw [ideal, pr_draw]
  refine congrArg _ (congrArg _ (funext fun i => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_))
  refine .trans (congrArg E.Pr (congrArg₂ aside ?_ ?_)) (S.pr_run₂ E none _ (D i))
  · funext z; rcases z with x | x <;> rfl
  · generalize D i = p
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask c k ih =>
      rcases c with y | x | x
      · exact congrArg (Prog.ask _) (funext ih)
      · exact congrArg (Prog.ask _) (funext ih)
      · exact congrArg (Prog.ask _) (funext fun y => congrArg (Prog.ask _) (funext fun w => ih _))
variable {S}
/-- On uniform pairs, `n` requests meet a fragile value with a chance at most `n η`. -/
theorem fragile_le {η : ℝ} (hη : S.Rare η) (v : Prop) {p : Asks R S.Reply Prop} {n : ℕ}
    (hn : Law.Calls isRequest p n) : E.Pr (S.play (some v) (fun _ s => s) (unif _) p) ≤ n * η := by
  have key (T : Side (Cells S.X S.Y S.W)) (s : Prop)
      (hT : ∀ x w, T (.inr x) = some w → ∃ y, T (.inl x) = some y ∧ (S.fragile x y w → s)) (e) :
      Quantum.mean E.answer (low S.apart (S.run₂ (some v) (fun _ s => s) p s) T) e (fun r => ind r.1) ≤ ind s + n * .ofReal η := by
    induction p generalizing T s e n with
    | ret a => exact (Quantum.mean_ret ..).trans_le le_self_add
    | draw q k ih => exact (Quantum.mean_draw ..).trans_le ((wsum_le fun b hb => ih b (hn b hb) T s hT e).trans (psum_const q _).le)
    | ask c k ih =>
      have first {x} (T' : S.Y → OnTwo R S.X S.Y S.W Prop) {B} (h : ∀ (T : Side (Cells S.X S.Y S.W)) y, T (.inl x) = some y →
          (∀ x w, T (.inr x) = some w → ∃ y, T (.inl x) = some y ∧ (S.fragile x y w → s)) →
          Quantum.mean E.answer (low S.apart (T' y) T) e (fun r => ind r.1) ≤ B) :
          Quantum.mean E.answer (low S.apart (.ask (.inr (.inl x)) T') T) e (fun r => ind r.1) ≤ B := by
        cases a : T (.inl x) with
        | some y => rw [low_some _ _ a]; exact h T y a hT
        | none =>
          rw [low_none _ _ a, Quantum.mean_draw]
          refine (wsum_le (B := fun _ => B) fun y _ => ?_).trans (psum_const _ _).le
          refine h _ y (by rw [upd_self]) fun z w hz => ?_
          rw [upd_ne (by simp)] at hz
          obtain ⟨y', b, c⟩ := hT z w hz
          exact ⟨y', by rw [upd_ne (fun n => by cases n; rw [a] at b; cases b), b], c⟩
      rcases c with y | x | x
      · exact (Quantum.mean_ask ..).trans_le ((wsum_le fun r _ => ih r.1 (hn.2 _) T s hT r.2).trans (psum_const _ _).le)
      · rw [run₂_hash]; exact first _ fun T y _ hT => ih y (hn.2 y) T s hT e
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from hn.1)
      have hk (r) : Law.Calls isRequest (k r) n := hn.2 r
      rw [run₂_request]
      refine first _ fun T y a hT => ?_
      cases b : T (.inr x) with
      | some w =>
        rw [low_some _ _ b]
        refine (ih _ (hk _) T _ (fun z w hz =>
          (hT z w hz).imp fun _ h => ⟨h.1, fun f => .inl (h.2 f)⟩) e).trans (add_le_add (ind_mono ?_) (by gcongr; simp))
        obtain ⟨y', c, d⟩ := hT x w b
        obtain rfl : y = y' := Option.some.inj (a.symm.trans c)
        exact fun h => h.elim id d
      | none =>
        rw [low_none _ _ b, Quantum.mean_draw]
        refine (wsum_le (B := fun w => ind s + n * .ofReal η + ind (S.fragile x y w)) fun w _ => ?_).trans ?_
        · refine (ih _ (hk _) _ _ (fun z w' hz => ?_) e).trans ((add_le_add_left (ind_or_le _ _) _).trans_eq (add_right_comm ..))
          by_cases c : z = x
          · subst c
            rw [upd_self] at hz; cases hz
            exact ⟨y, by rw [upd_ne (by simp), a], .inr⟩
          · rw [upd_ne (by simpa using c)] at hz
            exact (hT z w' hz).imp fun _ h => ⟨by rw [upd_ne (by simp), h.1], fun f => .inl (h.2 f)⟩
        · rw [wsum_add, psum_const, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
          exact add_le_add_right (mass_le (hη.2 x y)) _
  rw [← pr_run₂, Env.Pr, ← mean_ind_true]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg n.cast_nonneg hη.1) ?_
  simp only [Env.law, Common.mean_bind, Common.mean_map, aside_eq_low]
  refine Common.mean_le _ fun e _ => (key _ False (fun _ _ h => by cases h) e).trans_eq ?_
  rw [ind_false, zero_add, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]
end Setting
end Vrf.Qrom.Rerand
