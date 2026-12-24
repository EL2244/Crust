import Vrf.Transparency.Proof.Cascade.Origins
import Vrf.Core.Proof.Lone
/-! # Privacy of the cascade -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Vrf.Core Vrf.Math Function Vrf.Core.System Vrf.Core.Proof
open Common hiding right
open scoped ENNReal
variable {Q J α β σ : Type} {R : Q → Type} {S : Scheme Q R} {N : ℕ} {asked : Bool}
  (tag : Fin N → S.PK → J) (μ : PMF S.In) (g : (x : Q) → R x) (k : Fin N → S.PK) (plain : ∀ pk k x, NoDraw (S.eval pk k x))

/-! ## With random labels the bit is not seen -/
theorem fixed_serve {Q' : Type} {R' : Q' → Type} (h : (x : Q') → σ → Prog Q R (R' x × σ)) (p : Prog Q' R' α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_seq g _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem via_left (hide) (p : Prog _ (Below S N asked J) α) : (left p).via (back asked tag μ k hide) = p := by
  rw [Core.left, via_via]; exact via_self p
include plain in
theorem silent (G : Cell S J → S.In) (x n s) :
    ∃ l, fixed G ((chain asked tag k none x n).serve (flat g (Keys S N asked).bare.host) s) = .pure (l, s) := by
  induction n with
  | zero => exact ⟨_, rfl⟩
  | succ n ih =>
    obtain ⟨l, e⟩ := ih
    simp only [chain, serve_seq, fixed_seq, e, PMF.pure_bind]
    split_ifs
    · have o (e) : fixed g ((Keys S N asked).bare.host (.inr (.output e)) s) = .pure (value g s.1 (fun j => (s.2 j).1) e, s) :=
        (fixed_map ..).trans ((congrArg _ (fixed_output g plain ⟨rfl, fun _ => rfl⟩ e)).trans (PMF.pure_map ..))
      simp only [step, ask, Core.left, Core.right, via_call, serve_map, serve_seq, serve_call, flat, o, fixed_map, fixed_seq,
        fixed_sample, PMF.pure_map, PMF.pure_bind, fixed_call, Option.elim, serve_pure, fixed_pure]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
def clear (t : Books S.In (Cell S J) N) : Books S.In (Cell S J) N := { t with hidden := [] }
theorem front_clear (b c t) : (fun r => (r.1, clear r.2)) <$> front asked tag k b c t =
    (fun r => (r.1, clear r.2)) <$> front asked tag k b c (clear t) := by
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [front, clear] <;>
    (try (split <;> rename_i h <;> first | erw [if_pos h] | erw [if_neg h] | erw [dif_pos h] | erw [dif_neg h])) <;>
    simp only [Functor.map_map, map_pure, _root_.map_bind]
variable [NeZero N] (A : Attacker S N J)
include plain in
theorem blind (b b' s) : mean (lawWith (world tag μ g k (Keys S N asked).bare.host true) (run asked tag k b A) (s, fun _ => none))
    (fun r => ind r.1.1) = mean (lawWith (world tag μ g k (Keys S N asked).bare.host true) (run asked tag k b' A) (s, fun _ => none))
    fun r => ind r.1.1 := by
  let V (b) : Prog _ (fun _ : Cell S J => S.In) Prop :=
    (·.1.1) <$> ((run asked tag k b A).via (back asked tag μ k true)).serve (flat g (Keys S N asked).bare.host) s
  have e (b) : mean (lawWith (world tag μ g k (Keys S N asked).bare.host true) (run asked tag k b A) (s, fun _ => none))
      (fun r => ind r.1.1) = .ofReal ((Env.random fun _ => μ).Pr (V b)) := by
    rw [Env.ofReal_pr, Env.law_true, ← lawWith_via]
    symm; exact (mean_pure ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
  rw [e, e, pr_eq (whole_tabled (whole_random _) _) fun G => ?_]
  let h (b c) (u : Books S.In (Cell S J) N × _) := fixed G ((fun r => (r.1.1, r.1.2, r.2)) <$>
    ((front asked tag k b c u.1).via (back asked tag μ k true)).serve (flat g (Keys S N asked).bare.host) u.2)
  have push (b c u) : (h b c u).map (fun r => (r.1, clear r.2.1, r.2.2)) = (fixed G ((((fun r => (r.1, clear r.2)) <$>
      front asked tag k b c u.1).via (back asked tag μ k true)).serve (flat g (Keys S N asked).bare.host) u.2)).map
      fun r => (r.1.1, r.1.2, r.2) := by simp only [h, via_map, serve_map, fixed_map, PMF.map_comp]; rfl
  have key (b) : fixed G (V b) = (lawWith (fun c u => (h false c u).map fun r => (r.1, clear r.2.1, r.2.2)) (A k)
      (⟨0, [], [], [], [], [], none, [], []⟩, s)).map (·.1) := by
    refine .trans ?_ (congrArg _ (lawWith_abs (h := h b) (fun u => (clear u.1, u.2)) (fun c u => ?_) (A k) (⟨0, [], [], [], [], [], none, [], []⟩, s)))
    · simp only [V, run, via_serve, serve_serve_pair, fixed_map, fixed_serve, PMF.map_comp, h]; rfl
    rw [push, push, front_clear]
    congr 1
    rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩
    iterate 6 rfl
    simp only [front]
    split
    · rfl
    obtain ⟨l, e⟩ := silent (asked := asked) tag g k plain G (if b then x₁ else x₀) u.1.gen u.2
    obtain ⟨l', e'⟩ := silent (asked := asked) tag g k plain G (if false then x₁ else x₀) u.1.gen u.2
    simp only [_root_.map_bind, via_bind, via_left, serve_seq, fixed_seq, e, e', PMF.pure_bind, Core.right, via_call, back, if_true, map_pure, clear]
  rw [key, key]

/-! ## The bad event -/
variable (asked) in
/-- One of at most `h` calls of `H` names the value of a fresh entry. -/
def named (h : ℕ) : (Keys S N asked).Goal (Prop × Books S.In (Cell S J) N) := fun r s => (· ∧ r.2.hashed.length ≤ h) <$>
  anyOf (List.finRange N ×ˢ r.2.hashed) fun c => (fun y => Fresh s.2.2 (c.1, c.2.2.1) ∧ y ≠ none ∧ y = c.2.2.2) <$>
    (Keys S N asked).output s.1 (c.1, c.2.2.1) s.2.1
variable (asked) in
def gapped : (Keys S N asked).Goal (Prop × Books S.In (Cell S J) N) := fun r s =>
  anyOf r.2.hidden fun e => (· = none) <$> (Keys S N asked).output s.1 e s.2.1
omit [NeZero N] in
theorem hashed_le (b c t) : let n := (c matches .hash _).toNat
    Leaves (fun r => r.2.hashed.length ≤ t.hashed.length + n) (front asked tag k b c t) := by
  rcases c with c | z | x | ⟨x, a⟩ | a | j | ⟨x₀, x₁⟩ <;> simp only [front] <;> (try split) <;>
    first | exact le_rfl | exact Hop.leaves_map _ fun _ => le_rfl |
      exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => le_rfl
theorem good_start (sk : Fin N → S.SK × S.SK) : Good tag g k (fun j => (sk j).1) ⟨0, [], [], [], [], [], none, [], []⟩
    (((k, sk, []), fun _ => none, []) : Ghost S N asked J) := by
  have f (e) : Fresh (S := Keys S N asked) [] e := ⟨fun ⟨_, s, o⟩ => by obtain rfl := List.suffix_nil.1 s; simp at o, by simp⟩
  exact ⟨⟨rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl, fun _ h => absurd rfl h, fun e _ => f e, fun e _ n => absurd (f e) n, by simp, by simp,
    by simp, by simp⟩
include plain in
theorem bad_le {γ : ℝ≥0∞} (hγ : ∀ y, μ y ≤ γ) {h q : ℕ} (hh : Law.Calls (· matches .hash _) (A k) h) (b)
    (hq : Law.Calls (hashes asked) (run asked tag k b A) q) (sk) (inj : Injective fun j => tag j (k j)) :
    let ν := lawWith (ghost μ g) (run asked tag k b A) ((k, sk, []), fun _ => none, [])
    mean ν (fun r => ind (Bad tag g k (fun j => (sk j).1) r.2)) ≤ mean ν (fun r => fixed g (named asked h r.1 r.2.1) True) +
      mean ν (fun r => fixed g (gapped asked r.1 r.2.1) True) + q.choose 2 * γ := by
  intro ν
  refine le_trans ?_ (add_le_add_right (birthday μ g hγ hq (k, sk, [])) _)
  rw [← mean_add, ← mean_add]
  refine mean_mono _ fun r m => ?_
  have G : Good tag g k (fun j => (sk j).1) r.1.2 r.2 := lawWith_serve_inv (good_front plain b) _ (good_start tag g k sk) r m
  have len : r.1.2.hashed.length ≤ h := by
    have e : ν = (lawWith (under (ghost μ g) (front asked tag k b)) (A k) (_, _)).map fun r => ((r.1, r.2.1), r.2.2) :=
      ext_mean fun φ => (mean_lawWith_serve ..).trans (mean_map ..).symm
    obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ m)
    have := lawWith_grows (h := under (ghost μ g) (front asked tag k b)) (μ := fun u => u.1.hashed.length) (k := 1) (fun c u r m => by
      obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      rw [one_mul]
      exact_mod_cast lawWith_leaves (hashed_le tag k b c u.1) _ r m') hh _ r m'
    simpa using this
  by_cases bad : Bad tag g k (fun j => (sk j).1) r.2
  swap; · rw [ind_neg bad]; exact zero_le
  by_cases i : OneToOne r.2.2.1
  swap; · rw [ind_pos i]; exact (ind_le_one _).trans le_add_self
  have out (e) := fixed_output (asked := asked) g plain G.held e
  have pt {e e'} (p : point tag g k (fun j => (sk j).1) e = point tag g k (fun j => (sk j).1) e') : e = e' :=
    Prod.ext (inj (congrArg (·.1) p)) (congrArg (·.2.1) p)
  obtain ⟨fr, nd⟩ := G.secret i
  obtain ⟨e, m, p⟩ := bad.resolve_right (not_not.2 (nd.map fun _ _ => pt))
  have mz := (G.dom _ p).resolve_right fun ⟨e', p, f⟩ => f (pt p ▸ fr e m)
  refine (ind_le_one _).trans (le_add_right ?_)
  by_cases v : value g k (fun j => (sk j).1) e = none
  · rw [gapped, fixed_anyOf g _ (value g k (fun j => (sk j).1) · = none) _ fun e _ => by erw [fixed_map, out, PMF.pure_map]]
    exact le_add_left (by rw [PMF.pure_apply, if_pos (eq_true ⟨e, G.hid ▸ m, v⟩).symm])
  · rw [named, fixed_map, fixed_anyOf g _ (fun c => Fresh r.2.1.2.2 (c.1, c.2.2.1) ∧ value g k (fun j => (sk j).1) (c.1, c.2.2.1) ≠ none ∧
      value g k (fun j => (sk j).1) (c.1, c.2.2.1) = c.2.2.2) _ fun e _ => by erw [fixed_map, out, PMF.pure_map], PMF.pure_map]
    exact le_add_right (by
      rw [PMF.pure_apply, if_pos (eq_true ⟨⟨(e.1, _), List.pair_mem_product.2 ⟨List.mem_finRange _, mz⟩, fr e m, v, rfl⟩, len⟩).symm])

include plain in
/-- The step from one bit to the other, at given keys. -/
theorem at_keys {γ : ℝ} (hγ : ∀ y, μ y ≤ .ofReal γ) {h q : ℕ} (hh : Law.Calls (· matches .hash _) (A k) h)
    (hq : ∀ b, Law.Calls (hashes asked) (run asked tag k b A) q) (sk) (b b') :
    let P b := mean (lawWith (world tag μ g k (Keys S N asked).bare.host false) (run asked tag k b A) ((k, sk), fun _ => none))
      fun r => ind r.1.1
    let ν b := lawWith (ghost μ g) (run asked tag k b A) ((k, sk, []), fun _ => none, [])
    let W b := mean (ν b) fun r => fixed g (named asked h r.1 r.2.1) True
    let G b := mean (ν b) fun r => fixed g (gapped asked r.1 r.2.1) True
    P b ≤ P b' + W b + G b + W b' + G b' + ind (¬ Injective fun j => tag j (k j)) + .ofReal (q ^ 2 * γ) := by
  intro P ν W G
  by_cases inj : Injective fun j => tag j (k j)
  swap; · exact (mean_ind_le_one _ _).trans ((ind_pos inj).ge.trans (le_add_right le_add_self))
  have u (b) (φ : Prop → ℝ≥0∞) (one : ∀ a, φ a ≤ 1) := until_bad tag μ g plain (run asked tag k b A) (φ := fun r => φ r.1) (fun _ => one _)
    (s := (k, sk, [])) (sk := fun j => (sk j).1) ⟨rfl, fun _ => rfl⟩
  have a (b) := ghost_abs tag μ g k bare _ bare_host (run asked tag k b A) ((k, sk, []), fun _ => none, []) fun r => ind r.1.1
  have e : mean (ν b) (fun r => ind r.1.1) = mean (ν b') fun r => ind r.1.1 := (a b).symm.trans ((blind tag μ g k plain A b b' _).trans (a b'))
  have u₁ : P b ≤ mean (ν b') (fun r => ind r.1.1) + _ := (u b ind ind_le_one).trans_eq ((mean_add ..).trans (congrArg (· + _) e))
  have u₂ := add_le_add_right ((u b' (fun a => ind (¬ a)) fun _ => ind_le_one _).trans_eq (mean_add ..)) (P b')
  erw [mean_ind_add_not, ← mean_ind_add_not (ν b') (·.1.1), add_left_comm, add_comm,
    ENNReal.add_le_add_iff_left (mean_ind_ne_top _ _)] at u₂
  have c : (q.choose 2 : ℝ≥0∞) * .ofReal γ + q.choose 2 * .ofReal γ ≤ .ofReal (q ^ 2 * γ) := by
    rw [← add_mul, ENNReal.ofReal_mul (by positivity), ← Nat.cast_pow, ENNReal.ofReal_natCast, ← Nat.cast_add]
    gcongr
    rw [Nat.choose_two_right, sq]
    have := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    omega
  refine (u₁.trans (add_le_add (u₂.trans (add_le_add_right (bad_le tag μ g k plain A hγ hh b' (hq _) sk inj) _))
    (bad_le tag μ g k plain A hγ hh b (hq _) sk inj))).trans (le_trans (le_of_eq ?_) (add_le_add le_self_add c))
  simp only [W, G, ν]; ring

/-! ## From fixed oracles to the games -/
def start : Prog Q R ((Fin N → S.PK) × (Fin N → S.SK × S.SK)) := (Keys S N asked).start
theorem fixed_chance (win : (Keys S N asked).Goal (Prop × Books S.In (Cell S J) N)) (b) :
    fixed g (((Keys S N asked).game win).run (play asked tag μ b A true) ()) True = mean (fixed g (start (asked := asked))) fun y =>
      mean (lawWith (ghost μ g) (run asked tag y.1 b A) ((y.1, y.2, []), fun _ => none, [])) fun r => fixed g (win r.1 r.2.1) True := by
  rw [show ((Keys S N asked).game win).run (play asked tag μ b A true) () = start (asked := asked) >>= fun y =>
    (play asked tag μ b A true y.1).serve (Keys S N asked).host (y.1, y.2, []) >>= fun r => win r.1 r.2 from bind_map_left ..]
  simp only [fixed_seq, ← mean_ind_true, mean_bind, play, fixed_play]
  exact mean_congr _ fun y _ => ghost_abs tag μ g y.1 id _ (fun _ _ => id_map _) _ ((y.1, y.2, []), fun _ => none, [])
    fun r => mean (fixed g (win r.1 r.2)) ind
theorem fixed_real (b) : fixed g ((Keys S N asked).bare.run (fun k => Prod.fst <$> play asked tag μ b A false k) ()) True =
    mean (fixed g (start (asked := asked))) fun y => mean (lawWith (world tag μ g y.1 (Keys S N asked).bare.host false)
      (run asked tag y.1 b A) (y, fun _ => none)) fun r => ind r.1.1 := by
  rw [show (Keys S N asked).bare.run (fun k => Prod.fst <$> play asked tag μ b A false k) () = start (asked := asked) >>= fun y =>
    (Prod.fst <$> play asked tag μ b A false y.1).serve (Keys S N asked).bare.host y >>= fun r => pure r.1 from bind_map_left ..]
  simp only [fixed_seq, ← mean_ind_true, mean_bind, fixed_pure, mean_pure, play]
  refine mean_congr _ fun y _ => ?_
  erw [serve_map, fixed_map, mean_map]
  exact fixed_play tag μ g y.1 _ false _ y fun r : (Prop × _) × _ => ind r.1.1
include plain in
theorem named_le {E : Env Q R} (hE : Quantum.Tabled E fun _ => true) (h b) :
    (Keys S N asked).chance E (named asked h) (play asked tag μ b A true) ≤ ∑ t, (S.system (S.lasting 1 false asked)).chance E
      ((S.system (S.lasting 1 false asked)).predicts h) (predictor asked tag μ b A t) := by
  refine (Many.chance_le hE _ _ ((S.system (Scheme.alone (users S N asked))).predicts h) (fun g a s => ?_) _).trans
    (Finset.sum_le_sum fun t _ => Lone.predicts_le (U := Scheme.alone (users S N asked)) rfl (fun _ => rfl) E h _)
  have out (e) := fixed_output (asked := asked) g plain (s := bare s) ⟨rfl, fun _ => rfl⟩ e
  rw [named, fixed_map, fixed_anyOf g _ _ _ fun e _ => by erw [fixed_map, out, PMF.pure_map], PMF.pure_map, PMF.pure_apply]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨⟨⟨j, z⟩, m, f, n, v⟩, len⟩ := w.mp trivial
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 n
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  rw [System.predicts, List.take_of_length_le ((List.length_filterMap_le ..).trans len),
    fixed_anyOf g _ (fun c => Fresh (Many.solo j s).2.2 c.1 ∧ value g s.1 (fun j => (s.2.1 j).1) (j, c.1.2) = some c.2) _ fun c _ => by
      erw [fixed_map, out (j, c.1.2), PMF.pure_map]; rfl,
    PMF.pure_apply, if_pos (eq_true ⟨((0, z.2.1), y), List.mem_filterMap.2 ⟨z, (List.pair_mem_product.1 m).2, by rw [← v, hy]; rfl⟩,
      Many.fresh_proj (U := users S N asked) j f, hy⟩).symm]

theorem privacy_proof : Privacy := by
  intro Q J R S N _ asked tag μ A E γ h q hE plain sp hh hq one
  have γ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (sp μ.support_nonempty.some)
  have hγ y : μ y ≤ .ofReal γ := (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) γ0).2 (sp y)
  let T := Keys S N asked
  let W b := (T.game (named asked h)).run (play asked tag μ b A true) ()
  let G b := (T.game (gapped asked)).run (play asked tag μ b A true) ()
  let P b := T.bare.run (fun k => Prod.fst <$> play asked tag μ b A false k) ()
  let C := (fun y => ¬ Injective fun j => tag j (y.1 j)) <$> T.start
  have side (b b') : E.Pr (P b) ≤ E.Pr (P b') + E.Pr (W b) + E.Pr (G b) + E.Pr (W b') + E.Pr (G b') + E.Pr C + q ^ 2 * γ := by
    have := linear Finset.univ ![1, -1, -1, -1, -1, -1, -1] ![P b, P b', W b, G b, W b', G b', C] (q ^ 2 * γ) hE fun g => by
      have : fixed g (P b) True ≤ fixed g (P b') True + fixed g (W b) True + fixed g (G b) True + fixed g (W b') True +
          fixed g (G b') True + fixed g C True + .ofReal (q ^ 2 * γ) := by
        have c : fixed g C True = mean (fixed g (start (asked := asked))) fun y => ind (¬ Injective fun j => tag j (y.1 j)) :=
          (mean_ind_true _).symm.trans ((congrArg (mean · ind) (fixed_map ..)).trans (mean_map ..))
        rw [c, fixed_real, fixed_real, fixed_chance, fixed_chance, fixed_chance, fixed_chance]
        rw [← mean_add, ← mean_add, ← mean_add, ← mean_add, ← mean_add, ← mean_add_const]
        exact mean_mono _ fun y _ => at_keys tag μ g y.1 plain A hγ (hh _) (hq _) y.2 b b'
      have fin (p : Prog Q R Prop) := PMF.apply_ne_top (fixed g p) True
      have := toReal_le_add_ofReal (by simp [fin]) (by positivity) this
      repeat rw [ENNReal.toReal_add (by simp [fin]) (fin _)] at this
      simp only [Fin.sum_univ_seven, fixed_pr]
      simp; linarith
    simp only [Fin.sum_univ_seven] at this
    simp at this; linarith
  have w (b) := named_le tag μ plain A hE h b (asked := asked)
  have s₀ := side false true
  have s₁ := side true false
  have w₀ := w false
  have w₁ := w true
  rw [Fintype.sum_bool, abs_sub_le_iff]
  change (E.Pr (P false) - E.Pr (P true) ≤ _ + E.Pr (G true) + (_ + E.Pr (G false)) + _ + E.Pr C) ∧
    E.Pr (P true) - E.Pr (P false) ≤ _ + E.Pr (G true) + (_ + E.Pr (G false)) + _ + E.Pr C
  change E.Pr (W _) ≤ _ at w₀ w₁
  constructor <;> linarith
end Vrf.Transparency.Cascade
