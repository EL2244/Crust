import Vrf.Ring.Quantum.Proof.IdealBad
import Vrf.Select.Main
import Vrf.Qrom.Proof.Played.Reprogram
import Quantum.Proof.UnrollSkel
/-! # The bound on ε_tell -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Ring.QIdeal
open Common Classical Function Vrf.Qrom Fintype Vrf.Core Equiv
open Quantum (Tabled)
open Symmetric.Ideal (mean_fixed mean_fixed_map mean_fixed_sample Has counted_serve join)
open scoped ENNReal
section
variable {Q α : Type} {R : Q → Type} {a c : Q → Bool}
theorem caps_or {S : Quantum.Regs} {t : Quantum.Tree S Q R α} {ok q d h n} (u : t.Caps a ok q d h) (v : t.Caps c ok q d n) :
    t.Caps (fun x => a x || c x) ok q d (h + n) := by
  induction t generalizing q d h n with
  | ret b => trivial
  | draw p k ih => exact fun b hb => ih b (u b hb) (v b hb)
  | ask x k ih =>
    have := u.1; have := v.1
    have e : (a x || c x).toNat ≤ (a x).toNat + (c x).toNat := by cases a x <;> cases c x <;> simp
    exact ⟨by dsimp only; omega, fun r => (ih r (u.2 r) (v.2 r)).mono (fun _ u => u) le_rfl le_rfl (by dsimp only; omega)⟩
  | act m op k ih => exact ⟨u.1, fun i => ih i (u.2 i) (v.2 i)⟩
  | layer l f k ih => exact ⟨u.1, u.2.1, u.2.2.1, ih u.2.2.2 v.2.2.2⟩
theorem reads_or {f : Prog Q R α} {j} (u : Reads a a f j) : Reads a (fun x => a x || c x) f j := by
  induction f generalizing j with
  | ret b => trivial
  | draw p k ih => exact u
  | ask x k ih => exact ⟨u.1, by simpa [u.1] using u.2.1, fun r => by simpa [u.1] using ih r (u.2.2 r)⟩
theorem counted_or [Nonempty α] (e : ∀ x, R x) {p : Prog Q R α} {j q d h n} (u : Counted a a j q d h p) (v : Law.Calls c p n) :
    Counted a (fun x => a x || c x) j q d (h + n) p :=
  let ⟨_, m, w, s⟩ := u.withCalls e v
  counted_tree m.1 ((caps_or (m.2 ()) (Quantum.caps_of_skel (m.2 ()) w)).mono (fun _ => reads_or) le_rfl le_rfl le_rfl) s
end
variable {A B K α β : Type} {U : ℕ} [Fintype A] [Fintype B] [AddCommGroup B] [Fintype K] [AddCommGroup K] (i o : K →+ B) (a₀ : A)
def some' : (x : Ask U A B K) → Ans U A B K x | .inl _ => (0 : B) | .inr (.inl _) => (0 : B) | .inr (.inr _) => false
theorem relay_calls (c : Keyed.Call (One B) (Fin U → K) (Fin U × K) A → Bool) (hc : ∀ x, c (.side x) = false) (m : Ask U A B K → Bool)
    (h₁ : ∀ x u v, (c (.fwd u v)).toNat ≤ (m (.inl (.inr x))).toNat ∧ (c (.inv u v)).toNat ≤ (m (.inl (.inr x))).toNat)
    (h₂ : ∀ e n r, e.2 ≠ a₀ → (c (.keyed n r)).toNat ≤ (m (.inr (.inl e))).toNat) (h₃ : ∀ x, (c (.test x)).toNat ≤ (m (.inr (.inr x))).toNat)
    (y x s) : Law.Calls c (relay i o a₀ y x s) (m x).toNat := by
  rcases x with (z | x | x) | e | x
  · exact ⟨by simp [hc], fun _ => trivial⟩
  · exact ⟨(h₁ ..).1, fun _ => trivial⟩
  · exact ⟨(h₁ ..).2, fun _ => trivial⟩
  · simp only [relay, owner]
    split
    · trivial
    cases s.find? (·.1 = e)
    · exact ⟨by simp [hc], fun _ => ⟨by simpa [hc] using h₂ e _ _ ‹_›, fun _ => trivial⟩⟩
    · trivial
  · exact ⟨h₃ _, fun _ => trivial⟩
variable {p : Prog (Ask U A B K) (Ans U A B K) Prop} {q d h n : ℕ}
theorem player_counted (c : Counted Tell.oracle Tell.oracle 1 q d h p) :
    Counted (Keyed.Call.oracle all) Keyed.Call.counted 1 q d h (player i o a₀ p) := by
  have := counted_serve (host := fun y : B × (Fin U → B) => relay i o a₀ y.2) c (a' := Keyed.Call.oracle all) (o' := Keyed.Call.counted) (fun _ x s hx => ?_)
    (fun _ => relay_calls i o a₀ _ (fun _ => rfl) _ (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ => le_rfl) (fun _ => le_rfl) _)
    (pre := head i o a₀) (n := 0) ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ fun _ => []
  · rwa [Nat.zero_add] at this
  rcases x with (z | x | x) | e | x
  · exact ⟨.ask (.side z) .ret, ⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.fwd () x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · exact ⟨.ask (.inv () x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
  · cases hx
  · exact ⟨.ask (.test x) .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
theorem player_batches (c : Law.Calls (Tell.off a₀) p n) : Law.Calls Keyed.Call.batch (player i o a₀ p) (n + 1) :=
  ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left _ _, fun _ => Law.calls_map.2 (Modes.calls_serve
    (relay_calls i o a₀ _ (fun _ => rfl) _ (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (fun e _ _ off => by simp [Tell.off, off, Bool.toNat_le])
      (fun _ => le_rfl) _) c _)⟩⟩
variable (p) in
/-- The game with no keys, which gives its requests. -/
def idle : Prog A (fun _ => B) (List (Entry U A B)) := (fun r => base a₀ r.2.1 r.2.2.2 ++ r.1.2) <$> ((do
    let h ← call a₀; let P ← sample (unif (Perm B)); let y ← sample (unif (Fin U → B)); pure (h, P, y) : Prog A (fun _ => B) _) >>= fun y =>
  (·, y) <$> p.serve (below i o a₀ y.2.1 none y.2.2) [])
theorem mean_idle (H φ) : mean (fixed H (idle i o a₀ p)) φ = mean (unif (Perm B)) fun P => mean (unif _) fun y =>
    mean (fixed H (p.serve (below i o a₀ P none y) [])) fun r => φ (base a₀ (H a₀) y ++ r.2) := by
  rw [idle, mean_fixed_map]
  exact (mean_bind _ _ _).trans (congrArg _ (funext fun P => (mean_bind _ _ _).trans (congrArg _ (funext fun y => mean_fixed_map ..))))
theorem idle_counted (c : Counted Tell.oracle Tell.oracle 1 q d h p) (hn : Law.Calls (Tell.off a₀) p n) :
    Counted all all 1 q d (1 + (h + n)) (idle i o a₀ p) := by
  refine (counted_serve (host := fun y : B × Perm B × (Fin U → B) => below i o a₀ y.2.1 none y.2.2) (counted_or some' c hn)
    (fun y x s hx => ?_) (fun y x s => ?_) ?_ fun _ => []).map _
  · rcases x with (z | x) | e | x
    · exact ⟨.ask z .ret, ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
    · exact ⟨pure _, trivial, rfl⟩
    · cases hx
    · exact ⟨pure _, trivial, rfl⟩
  · rcases x with (z | x) | e | x
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
    · simp only [below, owner]
      split
      · trivial
      cases s.find? (·.1 = e)
      · exact ⟨by simp [Tell.off, *], fun _ _ _ => trivial⟩
      · trivial
    · trivial
  · exact ⟨le_rfl, fun _ _ _ _ _ => trivial⟩
theorem has_le (c : Counted Tell.oracle Tell.oracle 1 q d h p) (hn : Law.Calls (Tell.off a₀) p n) {t} (S : Set (Fin t → B)) {ε : ℝ}
    (hS : mass (unif _) S ≤ ε) : mean (unif (A → B)) (fun H => mean (fixed H (idle i o a₀ p)) fun e => ind (Has S (points e))) ≤
      .ofReal (work q d (h + n + 2) ^ t * ε) := by
  have := Select.tuples Unit A Empty B _ (fun _ => B) (fun _ => Unit) (fun _ => unif B) (.pure ()) (fun _ => .fixed fun _ => ()) all all t
    ⟨fun _ _ => True, fun _ _ => id, fun _ => unif B⟩ (fun _ => S) (fun _ => left (idle i o a₀ p)) (fun _ e => Has S (points e))
    (fun e => if h : Has S (points e) then fun n => (h.choose n).1 else fun _ => a₀) q d (1 * (1 + (h + n))) ε
    (fun _ z _ => ⟨rfl, fun y => by rw [PMF.map_id]⟩) (fun _ => ⟨Proof.whole_tabled (Proof.whole_fixed _) _,
      (idle_counted i o a₀ c hn).via (k := 1) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩, fun g _ e he hw => ?_⟩) ?_
  · rw [mean_pure, Select.passes, Env.law_map, Proof.law_left, ← mean_ind_true, mean_map, law_random] at this
    exact this.trans (le_of_eq (by congr 4; push_cast; ring))
  · rw [Env.law_fixed, fixed_given, left, fixed_through g _ _ fun _ => rfl] at he
    have rd : ∀ x ∈ e, x.2.1 = g x.1.2 := by
      by_contra no
      have := (mean_ind_eq_zero (fixed g (idle i o a₀ p)) fun e => ¬ ∀ x ∈ e, x.2.1 = g x.1.2).1 ?_ e he no
      · exact this
      rw [mean_idle]
      refine le_antisymm (mean_le _ fun P _ => mean_le _ fun y _ => mean_le _ fun r hr => (ind_neg fun w => w fun x hx => ?_).le) zero_le
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 hx; rfl
      · exact reads i o a₀ g P y p [] nofun r hr x hx
    obtain ⟨a, b, c⟩ := hw.choose_spec
    rw [dif_pos hw]
    generalize hw.choose = u at a b c
    refine ⟨b, fun _ => trivial, (funext fun n => ?_ : (fun n => (u n).2) = fun n => g (u n).1) ▸ c⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (a n)
    rw [← e]; exact rd x hx
  · rw [mean_pure]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hS)
    rw [mass, show (unif _).toOuterMeasure S = _ from (mean_ind _ (· ∈ S)).symm, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
    refine tsum_congr fun y => congrArg (· * _) ?_
    simp [ENNReal.inv_pow]
variable {i} {μ : ℕ} {ε : ℝ}
theorem bad_le (hi : Injective i) (h₁ : μ * U / card K ≤ ε) (h₂ : 1 / Nat.card o.range ≤ ε) (c : Counted Tell.oracle Tell.oracle 1 q d h p)
    (hn : Law.Calls (Tell.off a₀) p n) : Keyed.chance (unif (Fin U → K)) see (.random fun _ : A => unif B) false (player i o a₀ p)
      (fun r => Keyed.Bad (unif _) (n + U) ε r.2.1 r.2.2) ≤
    (n + U) * ε + rareCost (card B) (card K) (Nat.card o.range) μ (n + U) (work q d (h + n + 2)) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) h₂
  have W0 : 0 ≤ work q d (h + n + 2) := sq_nonneg _
  have B0 : (0 : ℝ) < card B := by exact_mod_cast card_pos
  rw [chance_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by unfold rareCost; positivity) ?_
  simp only [first, Bool.false_eq_true, if_false]
  refine le_trans (mean_mono _ (g' := fun H => mean (fixed H (idle i o a₀ p)) fun e => ind (Odd o (n + U) e) +
    ind (Has (Crowd i (μ + 1)) (points e)) + ind (Has (Equal B) (points e)) + (n + U : ℕ) * .ofReal ε) fun H _ => ?_) ?_
  · rw [mean_idle, mean_comm]
    refine mean_mono _ fun P _ => ?_
    rw [mean_comm]
    refine mean_mono _ fun y _ => ?_
    rw [mean_comm]
    exact mean_mono _ fun r _ => bad_keys o hi h₁ h₂ _
  simp only [mean_add, mean_const]
  have a0 : mean (unif (A → B)) (fun H => mean (fixed H (idle i o a₀ p)) fun e => ind (Odd o (n + U) e)) ≤
      .ofReal ((n + U : ℕ) ^ 2 / 2 * (Nat.card o.range / card B)) := mean_le _ fun H _ => by
    rw [mean_idle]
    refine mean_le _ fun P _ => (odd_le i o a₀ H P _ hn).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos B0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast ((n + U).choose 2)]
    gcongr
    simpa using Nat.choose_le_pow_div (α := ℝ) 2 (n + U)
  refine (add_le_add (add_le_add (add_le_add a0 (has_le i o a₀ c hn _ (crowd_mass i μ))) (has_le i o a₀ c hn _ equal_mass)) le_rfl).trans
    (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast (n + U), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), rareCost]
  congr 1; push_cast; ring
theorem gap (hi : Injective i) (h₁ : μ * U / card K ≤ ε) (h₂ : 1 / Nat.card o.range ≤ ε) (c : Counted Tell.oracle Tell.oracle 1 q d h p)
    (hn : Law.Calls (Tell.off a₀) p n) : |(real i o p).toReal - (blank p).toReal| ≤ min (splitCost q d h n ε) (roundsCost q d h n ε) +
      3 * (n + U) * ε + rareCost (card B) (card K) (Nat.card o.range) μ (n + U) (work q d (h + n + 2)) := by
  have ε0 : 0 ≤ ε := le_trans (by positivity) h₂
  have t (x) : mass (unif (Fin U → K)) {s | see (some s) x ≠ see none x} ≤ ε := by
    rw [mass, ← mean_ind, Modes.unif_update x.1]
    simp only [see, Option.elim, update_self, ne_eq, decide_eq_false_iff_not, not_not, mean_ind_eq, mean_const, unif_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    refine le_trans ?_ h₂
    have : (1 : ℝ) ≤ Nat.card o.ker := by exact_mod_cast Nat.card_pos
    have : (0 : ℝ) < Nat.card o.range := by exact_mod_cast Nat.card_pos
    rw [sizes o, one_div]; gcongr; nlinarith
  have k {bound} (H : Keyed.Played bound) := H Unit _ _ A _ (One B) _ _ (unif _) see (.random fun _ => unif B) all (player i o a₀ p)
    q d h (n + 1) (n + U) ε ε (·.1.1.1) (Proof.whole_tabled (Proof.whole_random _) _) ε0 t (player_counted i o a₀ c) (player_batches i o a₀ hn)
  have k₁ := k Keyed.inGames.1
  have k₂ := k Keyed.inGames.2
  have b := bad_le o a₀ hi h₁ h₂ c hn
  rw [real_eq, blank_eq] at k₁ k₂
  have m : max (2 * ε) ε = 2 * ε := max_eq_left (by linarith)
  have s : √(work q (max d (n + 1)) h * (ε - 2 * ε)) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
  simp only [m, Nat.cast_add, Nat.cast_one, s] at k₁ k₂
  rw [add_assoc, ← min_add_add_right, splitCost, roundsCost]
  exact le_min (by linarith) (by linarith)
/-- Codes of the answers. -/
def code : (x : Ask U A B K) → Ans U A B K x → B × ZMod 2
  | .inl _, b => (b, 0) | .inr (.inl _), b => (b, 0) | .inr (.inr _), b => (0, if (b : Bool) then 1 else 0)
theorem unrolled {j} (c : Counted Tell.oracle Tell.oracle j q d h p) (hn : Law.Calls (Tell.off a₀) p n) :
    ∃ p' : Prog (Ask U A B K) (Ans U A B K) Prop, Counted Tell.oracle Tell.oracle 1 (2 * j * q) (2 * j * d) h p' ∧
      Law.Calls (Tell.off a₀) p' n ∧ ∀ g, fixed g p = fixed g p' := by
  obtain ⟨X, m, w, e⟩ := c.withCalls some' hn
  obtain ⟨m', e'⟩ := Quantum.Lifting.unrolls _ _ _ _ _ X Tell.oracle Tell.oracle code j q d h (fun x _ => by
    rcases x with _ | _ | _
    iterate 2 exact fun _ _ e => congrArg Prod.fst e
    intro (a : Bool) (b : Bool) e; cases a <;> cases b <;> simp_all [code])
    ⟨m.1, fun u => (m.2 u).mono (fun _ => Reads.plain) le_rfl le_rfl le_rfl⟩
  refine ⟨_, counted_tree m'.1 ((m'.2 ()).mono (fun _ u => .of_plain u.plain fun _ => id) le_rfl le_rfl le_rfl) (.refl _),
    Quantum.calls_shadow_skel (m'.2 ()) (fun f ⟨x, hx, ef⟩ => ?_) (((Quantum.Unrolled.skel_unroll _ _ _).calls_iff n).2 w) _, fun g => ?_⟩
  · subst ef
    rcases x with _ | _ | _
    exacts [⟨le_rfl, fun _ => trivial⟩, (nomatch hx), ⟨le_rfl, fun _ => trivial⟩]
  · have := (e Unit (fun x s => .pure (g x, s)) ()).trans (e' () Unit (fun x s => .pure (g x, s)) () fun _ _ _ => ⟨_, rfl⟩)
    rw [Proof.lawWith_fixedAt (g := g) fun _ => rfl, Proof.lawWith_fixedAt (g := g) fun _ => rfl] at this
    have := congrArg (PMF.map Prod.fst) this
    rw [PMF.map_comp, PMF.map_comp] at this
    exact (PMF.map_id _).symm.trans (this.trans (PMF.map_id _))

variable {W₀ : Ideal.World} {G : Type} {RG : G → Type}
/-- The further oracles and the side world, read from fixed tables. -/
def strip (w : W₀.Ω) (s : Table RG) : (c : ((ideal W₀ A B).Z ⊕ G) ⊕ (Fin U × A ⊕ Fin U × K)) →
    Prog (Ask U A B K) (Ans U A B K) (Two (Two (ideal W₀ A B).R RG) (Tell U K A B) c)
  | .inl (.inl (.inl (.inl a))) => .ask (.inl (.inl a)) .ret
  | .inl (.inl (.inl (.inr x))) => .ask (.inl (.inr x)) .ret
  | .inl (.inl (.inr z)) => .ret (W₀.g w z)
  | .inl (.inr z) => .ret (s z)
  | .inr c => .ask (.inr c) .ret
theorem fixed_telling (H P w s f t) (D : Teller (ideal W₀ A B) RG U K A B α) :
    fixed (join ((ideal W₀ A B).g ((H, P), w)) s) (telling f t D) = fixed (answers H P f t) (D.via (strip w s)) := by
  induction D with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih => rcases x with (((_ | _) | _) | _) | _ | _ <;> exact ih _
theorem mean_gap {Ω : Type} (τ : PMF Ω) {f g : Ω → ℝ≥0∞} (hf : ∀ w, f w ≤ 1) (hg : ∀ w, g w ≤ 1) {c : ℝ}
    (h : ∀ w, (f w).toReal - (g w).toReal ≤ c) : (mean τ f).toReal - (mean τ g).toReal ≤ c := by
  have fin {f : Ω → ℝ≥0∞} (hf : ∀ w, f w ≤ 1) (w) : f w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf w)
  rcases le_total 0 c with c0 | c0
  · refine sub_le_iff_le_add'.2 (toReal_le_add_ofReal (mean_ne_top _ hg) c0 ?_)
    rw [← mean_add_const]
    refine mean_mono _ fun w _ => ?_
    rw [← ENNReal.ofReal_toReal (fin hf w), ← ENNReal.ofReal_toReal (fin hg w), ← ENNReal.ofReal_add ENNReal.toReal_nonneg c0]
    exact ENNReal.ofReal_le_ofReal (by linarith [h w])
  · have : mean τ f + .ofReal (-c) ≤ mean τ g := by
      rw [← mean_add_const]
      refine mean_mono _ fun w _ => ?_
      rw [← ENNReal.ofReal_toReal (fin hf w), ← ENNReal.ofReal_toReal (fin hg w), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith [h w])
    have := ENNReal.toReal_mono (mean_ne_top _ hg) this
    rw [ENNReal.toReal_add (mean_ne_top _ hf) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at this
    linarith
theorem mean_world (φ : (ideal W₀ A B).Ω → ℝ≥0∞) : mean (ideal W₀ A B).μ φ =
    mean W₀.μ fun w => mean (unif (A → B)) fun H => mean (unif (Perm B)) fun P => φ ((H, P), w) := by
  simp only [mean_bind', mean_pure']
  exact ((mean_comm _ _ _).trans (congrArg _ (funext fun _ => mean_comm _ _ _))).symm
theorem real_table (i : K →+ B) (s : Table RG) (D : Teller (ideal W₀ A B) RG U K A B Prop) : onTable _ s (fun ω => sample (unif (Fin U → K)) >>= fun k =>
    telling (fun p => (mode i o (k p.1) p.2).val ω) (fun p => decide (k p.1 = p.2)) D) = mean W₀.μ fun w => real i o (D.via (strip w s)) := by
  rw [onTable, mean_world]
  refine congrArg _ (funext fun w => congrArg _ (funext fun H => congrArg _ (funext fun P => ?_)))
  rw [mean_fixed_sample]
  exact congrArg _ (funext fun k => by rw [fixed_telling]; rfl)
theorem blank_table (s : Table RG) (D : Teller (ideal W₀ A B) RG U K A B Prop) : onTable _ s (fun _ => sample (unif (Fin U × A → B)) >>= fun f =>
    telling f (fun _ => false) D) = mean W₀.μ fun w => blank (D.via (strip w s)) := by
  rw [onTable, mean_world]
  refine congrArg _ (funext fun w => congrArg _ (funext fun H => congrArg _ (funext fun P => ?_)))
  rw [mean_fixed_sample]
  exact congrArg _ (funext fun k => by rw [fixed_telling]; rfl)
theorem tell_le : IdealTell := by
  intro W₀ A B K G _ _ _ _ _ RG i o E hi t U μ ε a₀ D j q d h v n h₁ h₂ ⟨c, _⟩ hn bound
  have key (b : ℝ) (hb : ∀ p : Prog (Ask U A B K) (Ans U A B K) Prop, Counted Tell.oracle Tell.oracle j q d h p →
      Law.Calls (Tell.off a₀) p n → |(real i o p).toReal - (blank p).toReal| ≤ b) : tell (mode i o) E D ≤ b := by
    refine chance_abs t fun s => ?_
    have one (w : W₀.Ω) := abs_sub_le_iff.1 (hb (D.via (strip w s)) (counted_pass c
      (fun x hx => by rcases x with (((_ | _) | _) | _) | _ | _ <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩)
      fun x => by rcases x with (((_ | _) | _) | _) | _ | _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩)
      (calls_pass (fun x => by rcases x with (((_ | _) | _) | _) | _ | _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩) hn))
    have r (p : Prog (Ask U A B K) (Ans U A B K) Prop) : real i o p ≤ 1 ∧ blank p ≤ 1 := by
      constructor <;> exact mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ ind_le_one
    rw [real_table, blank_table]
    exact abs_sub_le_iff.2 ⟨mean_gap _ (fun _ => (r _).1) (fun _ => (r _).2) fun w => (one w).1,
      mean_gap _ (fun _ => (r _).2) (fun _ => (r _).1) fun w => (one w).2⟩
  refine ⟨fun e => key _ fun p c hn => gap o a₀ hi h₁ h₂ (e ▸ c) hn, key _ fun p c hn => ?_⟩
  obtain ⟨p', c', hn', e⟩ := unrolled a₀ c hn
  simpa only [real, blank, e] using gap o a₀ hi h₁ h₂ c' hn'
end Vrf.Ring.QIdeal
