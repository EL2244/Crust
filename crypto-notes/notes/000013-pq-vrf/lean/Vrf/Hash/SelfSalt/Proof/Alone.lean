import Vrf.Hash.SelfSalt.Proof.Secret
/-! The outsider's bound with its own calls alone: the honest values are drawn first, and one new answer must hit one of them. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Core Vrf.Database Vrf.Hash.Bias Vrf.Hash.Delay Common.Hop.Rule
open Quantum.Textbook (Calls Queries Alg random pr Program)
open scoped ENNReal

/-- A game after the values of a family is the game on a table that holds values drawn first, apart from bad values. -/
theorem ahead {X ι κ Y : Type} [Fintype ι] [Fintype Y] [Nonempty Y] {F : Family X ι κ Y} {ε δ a : ℝ} (ok : F.Ok ε δ)
    (G : (ι → Y) → Program X Y Prop)
    (h : ∀ v, F.good v → (mean (lazy (fun _ => unif Y) (G v) (F.put v F.order fun _ => none)) ind).toReal ≤ a) (a0 : 0 ≤ a) :
    (mean (random (sample (unif (ι → Y)) >>= fun s => F.values s >>= G)) ind).toReal ≤ a + ε := by
  have k := F.le_fold (Family.topo ok) (fun y => mean (lazy (fun _ => unif Y) (G y.1) y.2) fun r => ind (¬ r))
    (fun _ _ => none) (fun _ => True) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  have r : _ ≤ mean (random (sample (unif (ι → Y)) >>= fun s => F.values s >>= G)) fun r => ind (¬ r) := k.trans (le_of_eq (by
    show _ = mean ((unif (ι → Y)).bind fun s => lazy _ (F.fold F.order s >>= _) _) _
    simp only [ind_pos trivial, one_mul, mean_bind, lazy_bind]))
  generalize random (sample (unif (ι → Y)) >>= fun s => F.values s >>= G) = p at r ⊢
  have e0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans ok.rare
  have one : (1 : ℝ≥0∞) ≤ mean p (fun r => ind (¬ r)) + (.ofReal a + .ofReal ε) := by
    refine le_trans ?_ (add_le_add r (add_le_add le_rfl (mean_le_of_pr ok.rare)))
    rw [← mean_const (unif (ι → Y)) 1, ← mean_const (unif (ι → Y)) (.ofReal a), ← mean_add, ← mean_add]
    refine mean_mono _ fun v _ => ?_
    by_cases g : F.good v
    · rw [ind_pos ⟨trivial, F.new_of v (Family.topo ok) (fun i hi j hj e =>
        Sum.inl.inj (ok.apart v _ _ g (F.mem_order.1 hi) (F.mem_order.1 hj) e)) fun _ _ => rfl⟩, one_mul,
        ← mean_ind_add_not (lazy (fun _ => unif Y) (G v) (F.put v F.order fun _ => none)) id, add_comm]
      exact add_le_add le_rfl (le_add_right ((ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ ind_le_one) a0).2 (h v g)))
    · rw [ind_pos g]; exact le_add_left le_add_self
  rw [← mean_ind_add_not p id, add_comm] at one
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg a0 e0) ?_
  rw [ENNReal.ofReal_add a0 e0]
  exact (ENNReal.add_le_add_iff_left (mean_ind_ne_top _ _)).1 one

variable {X Msg I α : Type} {w n N : ℕ} [hw : Fact (w ≤ 32)] (e : Point w Msg ↪ X)
/-- One target for each point. -/
def Aim (w : ℕ) (A : I → Code X α) (n : ℕ) (a : ℝ) : Prop := ∃ N b,
  Resists (Frame.mark fun _ => true) (framed A) n 0 N 0 1 (1 / 256 ^ w) 0 0 a b
omit hw in
theorem aim_counted {A : I → Code X α} {q} (h : ∀ i, Calls (A i) q) (n) : Aim w A n ((q + n : ℕ) / 256 ^ w) := ⟨q + n, 0, by
  simpa [div_eq_mul_inv] using Database.claim.1 _ _ _ _ _ q n 0 0 1 (1 / 256 ^ w) 0 0 (relayed.2 _ _ _ _ A _ q h)
    (by positivity) le_rfl le_rfl (by decide)⟩
omit hw in
theorem aim_quantum {A : Alg I X Node α} {q d h} (c : Queries A q d h) (n) :
    Aim w A.shadow n (10 * (q + h + n : ℕ) ^ 2 / 256 ^ w) := ⟨q + h + n, 0, by
  obtain ⟨⟨-, -, -, -, fr, -⟩, -⟩ := Quantum.allClaims
  obtain ⟨e, caps⟩ := fr _ _ _ _ A (fun _ => true) 1 q d h
  rw [← e]
  have := Database.claim.2 _ _ _ A.framed _ q d h n 0 0 1 (1 / 256 ^ w) 0 0 (caps c) (by positivity) le_rfl le_rfl (by decide)
  simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul, add_zero, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 10 * (1 / 256 ^ w) by positivity)] at this
  convert this using 1
  · ring
  · simp⟩
/-- The answer y at x confirms some value b at slot t + 1 of owner i. -/
def Hits (v : Name n N → Node) (x : X) (y : Node) : Prop := ∃ i, ∃ t ≤ N, ∃ b,
  x = e (.link (cw (v (i, none))) (ix (t + 1)) (val w v i (t + 1)) b) ∧ cw y = val w v i t
def aimed (v : Name n N → Node) : Game X Node Empty Unit Unit Empty :=
  ⟨.pure (), fun _ k => k.elim, fun s _ _ => s, fun _ D => ∃ d ∈ D, Hits e v d.1 d.2, fun _ i => i.elim, 1⟩
theorem aimed_ok (hN : N + 1 < 2 ^ 32) {v} (g : (family e n N).good v) (M) : (aimed e v).Ok M (1 / 256 ^ w) 0 0 := by
  refine ⟨fun _ _ => ⟨fun ⟨_, m, _⟩ => Finset.notMem_empty _ m, fun i => i.elim⟩,
    fun _ _ _ _ h => ⟨fun ⟨d, m, k⟩ => ⟨d, h m, k⟩, fun i => i.elim⟩, fun s D x _ no _ => ?_, fun _ _ _ i => i.elim, fun _ _ k => k.elim⟩
  have new {_ : DecidableEq (X × Node)} (y) (h : (aimed e v).wins s (insert (x, y) D)) : Hits e v x y := by
    obtain ⟨d, m, k⟩ := h
    rcases Finset.mem_insert.1 m with rfl | m
    exacts [k, (no ⟨d, m, k⟩).elim]
  by_cases h : ∃ y, Hits e v x y
  · obtain ⟨_, i, t, l, b, rfl, -⟩ := h
    refine (Bias.pr_mono _ fun y k => ?_).trans (pr_cut_eq (val w v i t))
    obtain ⟨i', t', l', b', p, u⟩ := new y k
    obtain ⟨a, c, -⟩ := Point.link.inj (e.injective p)
    obtain rfl : i = i' := g a
    obtain rfl : t = t' := by have := ix_inj (by omega) (by omega) c; omega
    exact u
  · exact (pr_false _ fun y k => h ⟨y, new y k⟩).trans_le (by positivity)
omit hw in
/-- The first slot at which h leaves the list c. -/
theorem first_off {V : Type} (u v : V) {h c : List V} (l : h.length ≤ c.length) (d : ¬ h <+: c) : ∃ t < h.length,
    at' u v h t = at' u v c t ∧ at' u v h (t + 1) = at' u v c (t + 1) ∧ at' u v h (t + 2) ≠ at' u v c (t + 2) := by
  induction h generalizing u v c with
  | nil => exact (d List.nil_prefix).elim
  | cons x h ih =>
    obtain _ | ⟨y, c⟩ := c
    · cases l
    by_cases a : x = y
    · subst a
      obtain ⟨t, lt, k⟩ := ih v x (Nat.le_of_succ_le_succ l) fun p => d (List.cons_prefix_cons.2 ⟨rfl, p⟩)
      have l' : h.length ≤ c.length := Nat.le_of_succ_le_succ l
      have z (g : List V) (s) (m : s < g.length + 2) : at' u v (x :: g) (s + 1) = at' v x g s := by
        simp only [at', List.getD_cons_succ]; rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      exact ⟨t + 1, Nat.succ_lt_succ lt, by rwa [z h _ (by omega), z c _ (by omega), z h _ (by omega), z c _ (by omega),
        z h (t + 2) (by omega), z c (t + 2) (by omega)]⟩
    · exact ⟨0, Nat.succ_pos _, rfl, rfl, a⟩
/-- The point that checks that slot. -/
def offPoint (k : Key w × List (Str w)) (h : List (Str w)) : X :=
  if a : h.length ≤ (k.2.drop 2).length ∧ ¬ h <+: k.2.drop 2 then let t := (first_off k.1.u k.1.v a.1 a.2).choose
    e (.link k.1.salt (ix (t + 1)) (at' k.1.u k.1.v h (t + 1)) (at' k.1.u k.1.v h (t + 2))) else e (.link 0 0 0 0)
abbrev Try (w n : ℕ) := Fin n × List (Move (Str w))
def verdict (N s : ℕ) (k : Fin n → Key w × List (Str w)) (c : Try w n) : Code X Prop :=
  check (oracle e) (k c.1).1 c.2 >>= fun r => pure (skips [c.2] ≤ s ∧ ∃ h ∈ r, h.length ≤ N ∧ ¬ h <+: (k c.1).2.drop 2)
theorem after_le (hN : N + 1 < 2 ^ 32) {s a} {A : _ → Code X (Try w n)} (r : Aim w A (s + 1) a) {v} (g : (family e n N).good v) :
    let k := (layout e n N).state v []
    (mean (lazy (fun _ => unif Node) (A k >>= verdict e N s k) ((family e n N).put v (family e n N).order fun _ => none)) ind).toReal ≤ a := by
  intro k
  obtain ⟨M, b, r⟩ := r
  generalize hT : ((family e n N).put v (family e n N).order fun _ => none) = T
  let post (k : Fin n → Key w × List (Str w)) (c : Try w n) : Code X (Try w n × X) := if skips [c.2] ≤ s then
    (fun h => (c, offPoint e (k c.1) h)) <$> replay (step (oracle e) (k c.1).1.salt) 0 c.2 else pure (c, e (.link 0 0 0 0))
  have hp (k c) : Calls (post k c) s := by
    unfold post; split
    · exact Law.calls_map.2 (Law.calls_mono (calls_replay (calls_step e _) ..) ‹_›)
    · trivial
  have z := (bridge (pure k) post (aimed e v) (fun _ => T) (fun _ c => [c.2]) A
    (fun _ c => (fun y => T c.2 = none ∧ Hits e v c.2 y) <$> call c.2) (fun _ c g => T c.2 = none ∧ Hits e v c.2 (g c.2))
    (fun _ _ _ => rfl) _ fun _ _ c g h => ⟨_, mem_record (.head _), by simpa only [h.1, Option.getD_none] using h.2⟩).trans
    (r _ _ _ _ _ _ (aimed e v) _ (aimed_ok e hN g M) (by simp) rfl fun _ =>
      ⟨(Nat.zero_add s) ▸ layer_fits (n₁ := 0) (n₃ := 1) T (pure k) post (fun c => [c.2]) A trivial hp (fun _ => le_rfl) fun _ => rfl,
        steps_none (fun _ => rfl) fun _ => rfl⟩).1
  refine le_trans (ENNReal.toReal_mono (mean_ne_top _ ind_le_one) ?_) ((congrArg ENNReal.toReal (mean_pure () _)).symm.trans_le z)
  rw [← lazy_reads, ← lazy_reads]
  refine random_le fun f => ?_
  simp only [fixed_reads, verdict, fixed_seq, fixed_pure, fixed_check e, Bias.fixed_map, mean_bind, mean_map, mean_pure]
  generalize (fun x => (T x).getD (f x)) = f
  refine mean_mono _ fun c _ => ?_
  by_cases u : skips [c.2] ≤ s; swap
  · simp [u]
  simp only [post, if_pos u, Bias.fixed_map, fixed_replay (fixed_step e f _), mean_map, mean_pure,
    show ∀ x, fixed f (call x : Code X Node) = .pure (f x) from fun _ => rfl]
  refine ind_mono fun ⟨_, h, hh, l, d⟩ => ?_
  obtain ⟨x, -, y⟩ := follow_some hh
  have len : ((k c.1).2.drop 2).length = N + 1 := by simp [k, layout]
  have a : h.length ≤ ((k c.1).2.drop 2).length ∧ ¬ h <+: (k c.1).2.drop 2 := ⟨by omega, d⟩
  have own (t) (m : t < N + 3) : at' (k c.1).1.u (k c.1).1.v ((k c.1).2.drop 2) t = val w v c.1 t := by
    rcases t with _ | _ | t
    · rfl
    · rfl
    · simp [at', k, layout, add_comm 2 t, m]
  rw [y, offPoint, dif_pos a]
  obtain ⟨lt, p₀, p₁, p₂⟩ := (first_off _ _ a.1 a.2).choose_spec
  generalize (first_off _ _ a.1 a.2).choose = t at lt p₀ p₁ p₂ ⊢
  have link := x.link lt
  rw [own _ (by omega)] at p₀ p₁ p₂
  simp only [p₁] at link ⊢
  refine ⟨?_, c.1, t, by omega, _, rfl, (p₀ ▸ link :)⟩
  rw [← hT]
  refine Family.put_off _ _ (fun j hj p => p₂ ?_) _
  have hj := (Family.mem_order _).1 hj
  obtain ⟨m₀, m₁, -, m₂⟩ := Point.link.inj (e.injective p)
  have i : j.1 = c.1 := g m₀
  have : j.place = t := by have := ix_inj (by have := hj.2; omega) (by omega) m₁; omega
  rw [← m₂, i, this]
theorem alone_le (hN : N + 1 < 2 ^ 32) {s a} {A : _ → Code X (Try w n)} (r : Aim w A (s + 1) a) (a0 : 0 ≤ a) :
    outsider e n N s A ≤ a + n * (n - 1) / 2 ^ 129 := by
  have ok := family_ok (n := n) e hN
  refine le_trans ?_ (ahead ok _ (fun v g => after_le e hN r g) a0)
  rw [outsider, intrudes, rom_pr]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (random_le fun g => le_of_eq ?_)
  have st := congrArg (PMF.map Prod.snd) ((layout_fits (n := n) (N := N) e).start g _ (Family.solves_foldAt ok g))
  have : fixed g (each n fun _ => keygen e N) = _ := Eq.trans (by
    show _ = PMF.map Prod.snd (fixed g (_ <$> each n fun _ => keygen e N))
    rw [Bias.fixed_map, PMF.map_comp]; exact (PMF.map_id _).symm) (st.trans (PMF.map_comp ..))
  rw [fixed_seq, this, fixed_seq, fixed_sample, mean_bind, mean_bind, mean_map]
  refine mean_congr _ fun z _ => ?_
  rw [fixed_seq g (Family.values ..), Family.fixed_values ok (Family.solves_foldAt ok g z), PMF.pure_bind]; rfl
theorem outsidersAlone : OutsidersAlone := fun _ _ _ _ e _ _ s hN =>
  ⟨fun _ _ h => alone_le e hN (aim_counted h (s + 1)) (by positivity),
   fun _ _ _ _ c => alone_le e hN (aim_quantum c (s + 1)) (by positivity)⟩
end Vrf.Hash.SelfSalt
