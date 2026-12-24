import UniqueSink.Prediction.Schedule
import UniqueSink.Prediction.Spread

/-!
# An instance of level `ℓ` holds for `P ^ ℓ` steps

Section 5.3 of the paper. The secrets are released on a fixed schedule. At each step, the output of the run on any vertex can
be predicted from what has been released by the end of that step, and the run has many persistent coordinates
(Proposition 5.7).

The two claims feed each other. The run goes through phases that have been released, which are predictable outright, until it
comes to the phase that is due (`predictable_phases`). There the decoy has many persistent coordinates, by induction, so it hides
the phase's secret, and the phase is failed, so that the run has many persistent coordinates in turn (`predictable_due_phase`).

Step `t` runs from time `t` to time `t + 1`, and is the paper's round `d = t + 1`.
-/

noncomputable section
namespace UniqueSink
open Finset Real

variable {n P h ℓ t r k total : ℕ} {a : Name n} {W : Finset (Fin n)}

/-! ## The schedule -/

/-- **Definition 5.6.** At level `ℓ + 1`, each of the first `P` phases on a branch has `P ^ ℓ` steps. Its decoy is released on
its own schedule, and its secret at the last of these steps. Later phases are released at the very end. -/
def releaseTime (P : ℕ) : {ℓ : ℕ} → Component n ℓ → ℕ
  | 0, _ => 1
  | ℓ + 1, (a, some c) => if #a < P then #a * P ^ ℓ + releaseTime P c else P ^ (ℓ + 1)
  | ℓ + 1, (a, none) => if #a < P then #a * P ^ ℓ + P ^ ℓ else P ^ (ℓ + 1)

theorem releaseTime_decoy (early : #a < P) (c : Component n ℓ) :
    releaseTime (ℓ := ℓ + 1) P (a, some c) = #a * P ^ ℓ + releaseTime P c := ite_eq_left early

theorem releaseTime_secret (early : #a < P) : releaseTime (n := n) (ℓ := ℓ + 1) P (a, none) = #a * P ^ ℓ + P ^ ℓ := ite_eq_left early

theorem releaseTime_le (c : Component n ℓ) : releaseTime P c ≤ P ^ ℓ := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih =>
    obtain ⟨a, c⟩ := c
    by_cases early : #a < P
    · have : #a * P ^ ℓ + P ^ ℓ ≤ P ^ (ℓ + 1) := by rw [pow_succ', ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ early
      cases c with
      | none => rwa [releaseTime_secret early]
      | some c => rw [releaseTime_decoy early]; exact (Nat.add_le_add_left (ih c) _).trans this
    · cases c <;> exact (ite_eq_right early).le

theorem AgreeAt.decoy {I J : Instance n (ℓ + 1)} (agree : AgreeAt (releaseTime P) t I J) (early : #a < P)
    (past : #a * P ^ ℓ + r ≤ t) : AgreeAt (releaseTime P) r (I.decoy a) (J.decoy a) :=
  fun c released => agree ((releaseTime_decoy early c).trans_le ((Nat.add_le_add_left released _).trans past))

/-- When its steps are over, a phase has been released in full. -/
theorem AgreeAt.phase {I J : Instance n (ℓ + 1)} (agree : AgreeAt (releaseTime P) t I J) (early : #a < P)
    (past : #a * P ^ ℓ + P ^ ℓ ≤ t) : I.secret a = J.secret a ∧ I.decoy a = J.decoy a :=
  ⟨agree ((releaseTime_secret early).trans_le past), funext fun c => agree.decoy early past (releaseTime_le c)⟩

/-- At step `r` of a phase, its decoy is a random instance at step `r`. -/
theorem given_map_decoy (early : #a < P) (J : Instance n (ℓ + 1)) :
    (given (releaseTime P) (#a * P ^ ℓ + r) J).map (Instance.decoy · a) = given (releaseTime P) r (J.decoy a) := by
  refine (Law.pi_map_comp (ι := Component n (ℓ + 1)) _ (e := fun c : Component n ℓ => (a, some c))
    fun _ _ same => Option.some.inj (congrArg Prod.snd same)).trans (congrArg Law.pi (funext fun c => ?_))
  exact if_congr (by rw [releaseTime_decoy early, Nat.add_le_add_iff_left]) rfl rfl

/-- Until its steps are over, the secret of a phase is uniform and independent of its decoy. -/
theorem pr_secret_le (early : #a < P) (during : r < P ^ ℓ) (J : Instance n (ℓ + 1)) (E : Secret n → Instance n ℓ → Prop) {ε : ℝ}
    (rare : ∀ D, (unif (Secret n)).pr (E · D) ≤ ε) :
    (given (releaseTime P) (#a * P ^ ℓ + r) J).pr (fun I => E (Instance.secret I a) (Instance.decoy I a)) ≤ ε := by
  classical
  let c : Component n (ℓ + 1) := (a, none)
  have hidden : ¬releaseTime P c ≤ #a * P ^ ℓ + r := by rw [releaseTime_secret early]; omega
  rw [given, Law.pr_pi_update _ c]
  refine Law.ex_le_const _ fun I => le_of_eq_of_le ?_ (rare (Instance.decoy I a))
  rw [ite_eq_right hidden]
  refine Law.pr_congr _ fun x => ?_
  have secret : Instance.secret (Function.update I c x) a = x := Function.update_self (β := fun _ => Secret n) c x I
  have decoy : Instance.decoy (Function.update I c x) a = Instance.decoy I a := funext fun c' =>
    Function.update_of_ne (β := fun _ : Component n (ℓ + 1) => Secret n) (a' := c)
      (show ((a, some c') : Name n × _) ≠ (a, none) by simp) x I
  rw [secret, decoy]

/-! ## The induction -/

/-- The output of a run: its history, and what it makes of any starting vector. -/
def output (τ : Trace n) : List Bool × (Vertex n → Vertex n) := (history τ, result τ)

/-- The probability with which a prediction may fail at level `ℓ`. -/
def failure (n h ℓ : ℕ) : ℝ := (ℓ + 1) * n * exp (-h / 4)

theorem failure_nonneg : 0 ≤ failure n h ℓ := by unfold failure; positivity

/-- The claim of Proposition 5.7: on `k ≥ 4 P` blocks, at each of `P ^ ℓ` steps, the run of a random instance of level `ℓ` on
any vertex has a predictable output and at least `h k / 4` persistent coordinates. -/
def Holds (n P h ℓ : ℕ) : Prop :=
  ∀ (W : Finset (Fin n)) k, #W = k * (16 ^ ℓ * h) → 4 * P ≤ k → ∀ t < P ^ ℓ, ∀ v (J : Instance n ℓ),
    Predictable (releaseTime P) t J (failure n h ℓ) (fun I : Instance n ℓ => output (run h v (I.script h W k) []))
      fun I : Instance n ℓ => h * k ≤ 4 * #(persistent v (run h v (I.script h W k) []) W)

/-- A single random string holds for one step. -/
theorem holds_zero (hP : 0 < P) (hh : 0 < h) : Holds n P h 0 := by
  intro W k size enough t first v J
  obtain rfl : t = 0 := Nat.lt_one_iff.1 first
  rw [pow_zero, one_mul, mul_comm] at size
  have large : 4 * h ≤ #W := by rw [size, mul_comm]; exact Nat.mul_le_mul_left h (by omega)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ #W).trans (card_finset_fin_le W)
  refine ⟨fun I : Instance n 0 => output (run h v (I.script h W k) []),
    fun I I' agree => by simp only [Instance.script, agree () (Nat.le_refl 1)], ?_⟩
  calc _ ≤ (given (releaseTime P) 0 J).pr fun I => 4 * #(Block.witnesses ⟨W, (I ()).1⟩ v) < #W := by
        refine Law.pr_mono _ fun I bad => not_le.1 fun many => bad ⟨rfl, size.ge.trans (many.trans ?_)⟩
        rw [Instance.script, finish, run_of_allowed allowed_nil rfl]
        exact Nat.mul_le_mul_left 4 (card_le_card fun i => by simp +contextual [mem_persistent, run])
    _ = (unif (Secret n)).pr fun x => 4 * #(Block.witnesses ⟨W, x.1⟩ v) < #W :=
        Law.pr_pi_apply (fun _ : Component n 0 => unif (Secret n)) () fun x => 4 * #(Block.witnesses ⟨W, x.1⟩ v) < #W
    _ ≤ exp (-(#W / 8)) := pr_few_witnesses_le v W
    _ ≤ exp (-h / 4) := exp_le_exp.2 (by rify at large; linarith [h.cast_nonneg (α := ℝ)])
    _ ≤ failure n h 0 := le_mul_of_one_le_left (exp_pos _).le (by simpa using hn)

/-- The run of an instance from its phase `a` on. -/
def Instance.runFrom (I : Instance n (ℓ + 1)) (h total : ℕ) (v : Vertex n) (a : Name n) (W : Finset (Fin n)) (k : ℕ) : Trace n :=
  run h v (phases (16 ^ (ℓ + 1) * h) total I.secret (fun a W k => (I.decoy a).script h W (16 * k)) a W k) []

/-- The phase that is due is hidden by its decoy, so its output is as predictable as the decoy's. -/
theorem predictable_due_phase (decoys : Holds n P h ℓ) (hh : 0 < h) (enough : 4 * P ≤ total) (half : total < 2 * k)
    (size : #W = k * (16 ^ (ℓ + 1) * h)) (early : #a < P) (during : r < P ^ ℓ) (v : Vertex n) (J : Instance n (ℓ + 1)) :
    Predictable (releaseTime P) (#a * P ^ ℓ + r) J (failure n h (ℓ + 1))
      (fun I : Instance n (ℓ + 1) => output (I.runFrom h total v a W k))
      fun I : Instance n (ℓ + 1) => h * k ≤ #(persistent v (I.runFrom h total v a W k) W) := by
  have size' : #W = 16 * k * (16 ^ ℓ * h) := by rw [size]; ring
  have hb : 0 < 16 ^ (ℓ + 1) * h := by positivity
  obtain ⟨g, known, rare⟩ := decoys W (16 * k) size' (by omega) r during v (J.decoy a)
  rw [← given_map_decoy early, Law.pr_map] at rare
  let alone (D : Instance n ℓ) := run h v (D.script h W (16 * k)) []
  -- Given a decoy with many persistent coordinates, the secret is unlikely to spread its witnesses badly.
  let Unlucky (x : Secret n) (D : Instance n ℓ) := 4 * h * k ≤ #(persistent v (alone D) W) ∧
    ∃ j < k, ¬((x.phase W (16 ^ (ℓ + 1) * h)).block j).Survives h v (alone D)
  have unlucky (D) : (unif (Secret n)).pr (Unlucky · D) ≤ n * exp (-h / 4) := by
    by_cases many : 4 * h * k ≤ #(persistent v (alone D) W)
    · have : k ≤ n := (Nat.le_mul_of_pos_right k hb).trans (size.ge.trans (card_finset_fin_le W))
      exact (Law.pr_mono _ fun _ => And.right).trans ((pr_not_survives_le hb size many).trans (by gcongr))
    · exact (Law.pr_eq_zero _ fun _ bad => many bad.1).trans_le (by positivity)
  refine ⟨fun I => (g (Instance.decoy I a)).map (List.replicate k true ++ ·) id,
    fun I I' agree => congrArg (Prod.map _ id) (known (AgreeAt.decoy agree early le_rfl)), ?_⟩
  refine (Law.pr_le_add _ fun (I : Instance n (ℓ + 1)) => ?_).trans
    ((add_le_add rare (pr_secret_le early during J Unlucky unlucky)).trans_eq (by simp only [failure]; push_cast; ring))
  -- If the decoy is as predicted and the secret is not unlucky, then Lemma 5.4 applies.
  rw [← not_and_or.trans (or_congr_right not_not), not_imp_not]
  rintro ⟨⟨right, many⟩, lucky⟩
  have spread : ∀ j < k, (((I.secret a).phase W (16 ^ (ℓ + 1) * h)).block j).Survives h v (alone (I.decoy a)) :=
    fun j hj => by_contra fun dies => lucky ⟨by linarith, j, hj, dies⟩
  have count := fun pass => Phase.Fails.many_persistent (pass := pass) (decoy := (I.decoy a).script h W (16 * k))
    fun j hj => (spread j hj).heavy
  rw [Secret.rest_eq _ size] at count
  simp only [← right, Instance.runFrom, phases_of_lt half rfl]
  have hidden := fun pass => ((I.secret a).phase W _).hidden (pass := pass)
    (fun i hi => (I.decoy a).writes size' v i (Secret.rest_subset _ _ hi)) spread
  exact ⟨Prod.ext (hidden _).1 (hidden _).2, count _⟩

/-- Now start `q` phases before the one that is due. These phases are known. The run tests at least `k - total / 2` blocks of
this level, at most `q` of them are light, and each of the others yields `h` persistent coordinates. This is the sum in Lemma 5.3. -/
theorem predictable_phases (decoys : Holds n P h ℓ) (hh : 0 < h) (enough : 4 * P ≤ total) (during : r < P ^ ℓ) (v : Vertex n)
    (J : Instance n (ℓ + 1)) {p q : ℕ} (early : p < P) (due : #a + q = p) (size : #W = k * (16 ^ (ℓ + 1) * h))
    (named : ∀ U ∈ a, #W ≤ #U) :
    Predictable (releaseTime P) (p * P ^ ℓ + r) J (failure n h (ℓ + 1))
      (fun I : Instance n (ℓ + 1) => output (I.runFrom h total v a W k))
      fun I : Instance n (ℓ + 1) => h * (k - (total / 2 + q)) ≤ #(persistent v (I.runFrom h total v a W k) W) := by
  induction k using Nat.strong_induction_on generalizing a W q with | _ k ih
  have fewer : h * (k - (total / 2 + q)) ≤ h * k := Nat.mul_le_mul_left h (Nat.sub_le ..)
  rcases le_or_gt (2 * k) total with half | half
  · -- Half of the coordinates have been set aside, and the run halts.
    refine .of_known failure_nonneg (output (J.runFrom h total v a W k)) fun I _ => ?_
    simp [Instance.runFrom, phases_of_le half, show k - (total / 2 + q) = 0 by omega]
  rcases q with _ | q
  · obtain rfl : #a = p := due
    exact (predictable_due_phase decoys hh enough half size early during v J).map id fun I _ many => ⟨rfl, fewer.trans many⟩
  -- The phase has been released, so it is the same in every instance that is still possible.
  obtain ⟨φ, hφ⟩ : ∃ φ, (J.secret a).phase W (16 ^ (ℓ + 1) * h) = φ := ⟨_, rfl⟩
  have whole : φ.rest k = W := hφ ▸ Secret.rest_eq _ size
  have released {I : Instance n (ℓ + 1)} (agree : AgreeAt (releaseTime P) (p * P ^ ℓ + r) I J) :
      (I.secret a).phase W (16 ^ (ℓ + 1) * h) = φ ∧ I.decoy a = J.decoy a := by
    obtain ⟨secret, decoy⟩ := agree.phase (a := a) (by omega) (by rw [← due, add_mul, add_mul]; omega)
    exact ⟨secret ▸ hφ, decoy⟩
  rcases φ.fails_or_passes h v k with fails | ⟨j, f, rfl, passes⟩
  · refine .of_known failure_nonneg (output (J.runFrom h total v a W k)) fun I agree => ?_
    simp only [Instance.runFrom, phases_of_lt half (released agree).1, phases_of_lt half hφ]
    exact ⟨by rw [fails.run_eq, fails.run_eq, (released agree).2], fewer.trans (fails.many_persistent.trans_eq (by rw [whole]))⟩
  · have left : #(φ.rest j) = j * (16 ^ (ℓ + 1) * h) := hφ ▸ Secret.card_rest _ size (by omega)
    have smaller : #(φ.rest j) < #W := by rw [left, size]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have next := ih j (by omega) (a := insert (φ.rest j) a) (q := q)
      (by rw [card_insert_of_notMem fun old => (named _ old).not_gt smaller]; omega) left
      ((forall_mem_insert ..).2 ⟨le_rfl, fun U old => smaller.le.trans (named U old)⟩)
    refine next.map (Prod.map (history (φ.passing j f) ++ ·) (· ∘ result (φ.passing j f))) fun I agree many => ?_
    rw [Instance.runFrom, phases_of_lt half (released agree).1]
    constructor
    · rw [passes.run_eq (by exact phases_within fun _ _ _ => Instance.script_within _)]
      exact Prod.ext history_append (funext fun _ => result_append)
    · rw [← whole]
      refine le_trans ?_ (passes.many_persistent (by exact phases_within fun _ _ _ => Instance.script_within _))
      exact le_trans (by rw [← mul_add]; exact Nat.mul_le_mul_left h (by omega)) (Nat.add_le_add_right many (h * f))

/-- **Proposition 5.7.** Each level multiplies by `P` the time for which an instance holds. -/
theorem holds (hP : 0 < P) (hh : 0 < h) : ∀ ℓ, Holds n P h ℓ
  | 0 => holds_zero hP hh
  | ℓ + 1 => fun W k size enough t inTime v J => by
    have early : t / P ^ ℓ < P := Nat.div_lt_of_lt_mul inTime
    have all := predictable_phases (a := ∅) (holds hP hh ℓ) hh enough (Nat.mod_lt t (Nat.pow_pos hP)) v J early (zero_add _) size
      (by simp)
    rw [Nat.div_add_mod'] at all
    refine all.map id fun I _ many => ⟨rfl, le_trans ?_ (Nat.mul_le_mul_left 4 many)⟩
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left h (by omega)

end UniqueSink
