import Vrf.Lattice.Proof.Secrecy.TriesSteps
import Vrf.Qrom.Plant
import Vrf.Qrom.Played
import Quantum.Lift.Proof.Ladder
/-! # The mean number of attempts in the simulated game -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Count
open Classical Common Vrf.Core Vrf.Lattice.Streams Qrom Function
open scoped ENNReal
variable {P : Params} (r : ℝ) (D : Player P Prop) (S : Secrets P) (rep : List Bool)

/-- The simulated game under given secrets, with its last state as the result. -/
def code : Quantum.Code (Fin 1 → Bytes) (Reply P) Prop Unit (Both P) (St P) :=
  ⟨St P, fun _ => (fun k => (fun _ => k.1.pk, (k, []), [], 0)) <$> left (keyFrom P S rep), joint, fun _ u => pure u⟩
abbrev whole := (code S rep).run D ()
def keyOn (g : Qrom.Table (Both P)) : Key P :=
  let A := sharedAt fun p => g (.inl p)
  made S rep A (.draw _ _ _ P.q (g (.inl (xofIn P 2 (Head.make A S).bytes))))
theorem fixed_key {α : Type} (g : Qrom.Table (Both P)) (f : Key P → Prog _ (Both P) α) :
    fixed g (left (keyFrom P S rep) >>= f) = fixed g (f (keyOn S rep g)) := rfl
theorem fixed_whole (g : Qrom.Table (Both P)) : fixed g (whole D S rep) =
    (fixed g ((D fun _ => (keyOn S rep g).1.pk).serve joint ((keyOn S rep g, []), [], 0))).map Prod.snd :=
  fixed_fmap g _ Prod.snd
/-- More than a share 2^-240 of the answers is poor. -/
def Heavy (k : Key P) : Prop := 2⁻¹ ^ 240 ≤ mean (unif P.Stream) fun σ => ind (Poor r k σ)
def test (k : Key P) : Memo P → Prog _ (Both P) Prop
  | [] => pure False
  | e :: l => .ask (.inl (zero k e.1.1)) fun σ => if Poor r k σ ∧ ¬ Heavy r k then pure True else test k l
def Hit (g : Qrom.Table (Both P)) (z : Bytes ⊕ Bytes) : Prop :=
  ∃ p, z = .inl p ∧ kind P p = .hash 0 ∧ Poor r (keyOn S rep g) (g (.inl p)) ∧ ¬ Heavy r (keyOn S rep g)
abbrev laws (P : Params) : (z : Bytes ⊕ Bytes) → PMF (Both P z) := fun | .inl _ => unif P.Stream | .inr _ => unif P.Stream

theorem test_calls (k : Key P) (l : Memo P) : (test r k l).Calls (zeros (P := P)) l.length := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    refine ⟨(Bool.toNat_le _).trans (by simp), fun σ => ?_⟩
    dsimp only
    split_ifs
    exacts [trivial, ih.mono (by have := Bool.toNat_le (zeros (P := P) (.inl (zero k e.1.1))); simp; omega)]
theorem test_true (g : Qrom.Table (Both P)) (k : Key P) (l : Memo P) (h : ¬ Heavy r k)
    (b : ∃ e ∈ l, Poor r k (g (.inl (zero k e.1.1)))) : fixed g (test r k l) = .pure True := by
  induction l with
  | nil => simp at b
  | cons e l ih =>
    simp only [test, fixed]
    split_ifs with c
    · rfl
    · obtain ⟨a, ha, b⟩ := b
      rcases List.mem_cons.1 ha with rfl | ha
      exacts [(c ⟨b, h⟩).elim, ih ⟨a, ha, b⟩]
theorem test_hit (g : Qrom.Table (Both P)) (l : Memo P) : ∀ y ∈ (fixed g (logged (test r (keyOn S rep g) l))).support,
    y.1 → ∃ z ∈ y.2, Hit r S rep g z := by
  induction l with
  | nil => intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact False.elim
  | cons e l ih =>
    intro y hy t
    simp only [test, logged, fixed] at hy
    rw [fixed_fmap] at hy
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    split_ifs at ha with c
    · exact ⟨_, List.mem_cons_self, _, rfl, kind_hash (pk_length _) .., c⟩
    · obtain ⟨z, hz, b⟩ := ih a ha t
      exact ⟨z, List.mem_cons_of_mem _ hz, b⟩
theorem rare : Qrom.Rare (laws P) (zeros (P := P)) (Hit r S rep) (2⁻¹ ^ 240) := by
  refine ⟨fun g z ⟨p, e, c, _⟩ => by simp [e, zeros, c], fun g z => ?_⟩
  by_cases h : ∃ p, z = .inl p ∧ kind P p = .hash 0
  · obtain ⟨p, rfl, c⟩ := h
    have f v g' (t : Hit r S rep g' (.inl p)) (u : ∀ z ≠ .inl p, g' z = g z) (u' : g' (.inl p) = v) :
        Poor r (keyOn S rep g) v ∧ ¬ Heavy r (keyOn S rep g) := by
      have a {p'} (n : kind P p' ≠ .hash 0) : g' (.inl p') = g (.inl p') := u _ fun e => n (by rw [Sum.inl.inj e, c])
      have : (sharedAt fun p' => g' (.inl p')) = sharedAt fun p' => g (.inl p') :=
        congrArg (Shared.draw P) (funext fun i => a (by rw [kind_matrix]; simp))
      have e : keyOn S rep g' = keyOn S rep g := by unfold keyOn; rw [this]; dsimp only; rw [a (by simp)]
      obtain ⟨p', e', -, b, b'⟩ := t
      obtain rfl := Sum.inl.inj e'
      rw [e, u'] at b; rw [e] at b'; exact ⟨b, b'⟩
    by_cases H : Heavy r (keyOn S rep g)
    · exact mean_le _ fun v _ => le_of_eq_of_le (ind_neg fun t => (f v _ t (fun _ => Core.Proof.up_ne) Core.Proof.up_self).2 H) zero_le
    · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      exact le_trans (mean_ind_mono _ fun v _ t => (f v _ t (fun _ => Core.Proof.up_ne) Core.Proof.up_self).1) (not_le.1 H).le
  · exact mean_le _ fun v _ => le_of_eq_of_le (ind_neg fun ⟨p, e, c, _⟩ => h ⟨p, e, c⟩) zero_le
theorem heavy (h : Succeeds P r) : mean ((rom P).law (keyFrom P S rep)) (fun k => ind (Heavy r k)) ≤ 2⁻¹ ^ 60 := by
  have M := markov ((rom P).law (keyFrom P S rep)) (fun k => mean (unif P.Stream) fun σ => ind (Poor r k σ)) (2⁻¹ ^ 240)
  have b : mean ((rom P).law (keyFrom P S rep)) (fun k => mean (unif P.Stream) fun σ => ind (Poor r k σ)) ≤ 2⁻¹ ^ 240 * 2⁻¹ ^ 60 := by
    have := ENNReal.ofReal_le_ofReal (h S)
    rw [mass, ← mean_ind_set, ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at this
    rw [← pow_add, law_keyFrom]
    simp only [mean_bind', mean_pure', mean_bind, mean_map, inputLaw] at this ⊢
    exact this
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 (M.trans b)
variable {D} {q d h N : ℕ}
theorem counted (F : Fair P D q d h N) : Counted all (zeros (P := P)) 1 q d (h + N) (whole D S rep) := by
  have : Nonempty (St P) := ⟨(keyOn S rep fun | .inl _ => 0 | .inr _ => 0, []), [], 0⟩
  have : ∀ x, Nonempty (Reply P x) := fun
    | .inl _ => inferInstance | .inr (.output _) => inferInstance | .inr (.act (.prove ..)) => ⟨none, [], none, []⟩
    | .inr (.act (.corrupt _)) => inferInstance | .inr (.peek _) => inferInstance
  have A := Qrom.around _ _ _ _ _ _ _ _ D (code S rep) _ _ all (zeros (P := P)) 1 q d h 1 0 (1 * N) 0 F.1
    (fun | .inl p, u, _ => ⟨_, look_reads u.2.1 p, joint_hash p u⟩)
    (fun _ => Law.spends_of_calls (k := 0) ?_ le_rfl fun y _ _ =>
      Quantum.Lifting.own_of_calls (m := (!·.isLeft)) (fun x hx => by simpa using hx) joint_calls (F.2 _) _) fun _ _ => trivial
  · have := ((Qrom.plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ A).1 ()
    simpa [add_comm] using this
  · refine Hop.calls_add (n := 0) (m := 0) (Core.Proof.calls_left.2 (Math.Avoids.calls ?_)) fun _ => trivial
    exact (avoids_shared P fun z c => by simp [zeros, c]).bind fun _ => (Math.Avoids.call (by simp [zeros])).bind fun _ => trivial
theorem each_key (ok : Ok P) (F : Fair P D q d h N) (hr : 0 < r) (s : Succeeds P r) :
    mean ((Env.random (laws P)).law (whole D S rep)) (fun u => (u.2.2 : ℝ≥0∞)) ≤
      N * .ofReal (1 / r) + N * 4096 * (2⁻¹ ^ 60 + .ofReal (work q d (h + 2 * N) * 2⁻¹ ^ 240)) := by
  have : ∀ z, Countable (Both P z) := fun | .inl _ => inferInstance | .inr _ => inferInstance
  let verify (u : St P) := test r u.1.1 (u.1.2.take N)
  have key g : ∀ u ∈ (fixed g (whole D S rep)).support, u.1.1 = keyOn S rep g := fun u hu => by
    rw [fixed_whole] at hu
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact key_stays _ _ _ rfl (F.2 _) y hy
  refine (mean_tables (laws P) _ (left (keyFrom P S rep)) (whole D S rep >>= verify) _ (fun k => ind (Heavy r k)) ind
    (a := N * .ofReal (1 / r)) (C := N * 4096) (by finiteness) fun g => ?_).trans ?_
  · have := potential (g := g) (cnt := fun u : St P => (u.2.2 : ℝ≥0∞)) (bad_mono r) (bad_keeps r) (step r ok.fits hr) _ N
      ((keyOn S rep g, []), [], 0) (F.2 fun _ => (keyOn S rep g).1.pk)
    rw [fixed_whole, mean_map]
    refine this.trans ?_
    simp only [Nat.cast_zero, zero_add]
    gcongr
    by_cases H : Heavy r (keyOn S rep g)
    · refine (mean_ind_le_one _ _).trans (le_trans ?_ le_self_add)
      rw [← bind_pure (left _), fixed_key]
      exact ((mean_pure _ fun k => ind (Heavy r k)).trans (ind_pos H)).ge
    · refine le_trans ?_ le_add_self
      rw [fixed_seq, fixed_whole, mean_bind, mean_map]
      refine mean_mono _ fun y hy => ?_
      by_cases b : Bad r g N y.2
      · have e := key_stays _ _ _ rfl (F.2 _) y hy
        rw [test_true r g _ _ (e ▸ H) b, mean_pure]; exact ind_le_one _ |>.trans (ind_pos trivial).ge
      · rw [ind_neg b]; exact zero_le
  · gcongr
    · rw [← Qrom.besides _ _ _ _ _ (fun _ => unif P.Stream) (fun _ => unif P.Stream) _ _ (fun _ => rfl) fun _ => rfl, Core.Proof.law_left]
      exact heavy r S rep s
    · have L := Qrom.lucky _ _ _ (laws P) (Hit r S rep) (whole D S rep) verify _ 1 q d (h + N) N (2⁻¹ ^ 240) (by positivity) (rare r S rep)
        (counted S rep F) (fun u => ((test_calls r _ _).mono (List.length_take_le _ _)).law) fun g _ u hu => by
          simp only [verify, key g u hu]; exact test_hit r S rep g _
      rw [mean_ind_true, ← Env.ofReal_pr]
      refine ENNReal.ofReal_le_ofReal (L.trans_eq ?_)
      push_cast; ring_nf
end Count
open Classical Common Vrf.Core Vrf.Lattice.Secrecy.Count
theorem tries_le : Tries := fun P _ _ D q d h N ok F r hr s => by
  have W := (sq_nonneg _ : 0 ≤ work q d (h + 2 * N))
  have e S rep : (do (outside P D (← left (keyFrom P S rep))).serve Count.low ([], 0)) >>= (fun y => pure y.2.2) = (·.2.2) <$> Count.whole D S rep := by
    simp only [serve_outside, Count.whole, code, Quantum.Code.run, LawfulMonad.bind_assoc, bind_map_left, _root_.map_bind, map_pure]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Aborts.run, Aborts.world, rom, Qrom.besides _ _ _ _ _ (fun _ => unif P.Stream) (fun _ => unif P.Stream) (laws P) _ (fun _ => rfl) fun _ => rfl]
  simp only [idealKey, left, via_bind, via_sample, LawfulMonad.bind_assoc, Env.law_sample_seq, mean_bind]
  refine mean_le _ fun S _ => mean_le _ fun rep _ => le_trans (le_of_eq ?_) ((each_key r S rep ok F hr s).trans (le_of_eq ?_))
  · have := congrArg (fun p => mean ((Env.random (laws P)).law p) fun n : ℕ => (n : ENNReal)) (e S rep)
    simp only [bind_pure_comp, Env.law_map, mean_map] at this
    exact this
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := 4096 * N) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), div_eq_mul_one_div (N : ℝ), ENNReal.ofReal_mul (p := N) (by positivity),
      ENNReal.ofReal_mul (p := 4096) (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos]
    simp [mul_comm]
end Vrf.Lattice.Secrecy
