import Vrf.Qrom.Witness.NormalBias
import Vrf.Qrom.Samples
/-! # Witnesses, pins and broken cases for the inner hash -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Quantum (Tabled Attacker Tree Code)
open Common hiding right map_bind
open scoped ENNReal
/-- A program as an attacker with no quantum register. -/
def plainly {I Q α : Type} {R : Q → Type} (p : I → Prog Q R α) : Attacker I Q R α := ⟨bare, fun _ => 1, fun i => Quantum.after (p i) .ret⟩
/-- Adv_weak is 0 for all tests on the small scheme, and 1 - 1/|V| for one sample of a known value. -/
def Weakly : Prop := Sized fun U V _ _ _ _ => ∀ [Nonempty U], (∀ n r D, weak (toy U V) n r .closed (pure fun _ => ()) D = 0) ∧
  ∀ v, weak (flat U V v) 1 1 .closed (pure fun _ => ()) (fun y => pure ((y.2 0 0).2 = some v)) = 1 - 1 / Fintype.card V
/-- The premises of (d) hold for a test of two values for equality. It gains (1 - 1/|V|)/|U|, so the term for collisions of H is
needed. On a known value one request gains 1 - 1/|V|, so Adv_weak is needed. -/
def Collides : Prop := Sized fun U V _ _ _ _ => ∀ [Nonempty U],
  let δ (S : Scheme Empty Nothing) [Fintype S.In] [Nonempty S.In] [Fintype S.Out] [Nonempty S.Out] (k : Fin 1 → S.PK) (A) :=
    (faked ((inner S Bool).system ((inner S Bool).lasting 1)) (left (pure k))).delta (world .closed _ (unif S.In)) (fun _ => unif S.Out) A
  let T := Values (toy U V) Bool 1
  let A := plainly fun _ : T.Pub => do let y ← req (T := T) (.output (0, true)); (y = ·) <$> req (T := T) (.output (0, false))
  A.Meets reading (Law.Plain all · 1) 0 0 2 ∧ δ (toy U V) (fun _ => ()) A.shadow = (1 - 1 / Fintype.card V) / Fintype.card U ∧
  Env.closed.Pr ((fun k => ¬ Injective fun i => (k i).1) <$> each 1 fun _ => (toy U V).keygen) = 0 ∧
  ∀ v, δ (flat U V v) (fun _ => ()) (fun _ => (· = some v) <$> req (T := Values (flat U V v) Bool 1) (.output (0, true))) =
    1 - 1 / Fintype.card V
/-- A guess at the target wins with chance 1/|V|. On a known value it always wins, and a guess at a fixed input only if that is the target. -/
def Aims : Prop := Sized fun U V _ _ _ c => ∀ [Nonempty U] v x,
  target (toy U V) 1 (fun _ _ _ => trivial) c false .closed (fun e _ => pure (some (e, v))) = 1 / Fintype.card V ∧
  target (flat U V v) 1 (fun _ _ _ => trivial) c false .closed (fun e _ => pure (some (e, v))) = 1 ∧
  target (flat U V v) 1 (fun _ _ _ => trivial) c false .closed (fun _ _ => pure (some ((0, x), v))) = 1 / Fintype.card U
/-- In a pool, a known value is guessed at the inputs of the pool alone. -/
def Pooled : Prop := Sized fun U V _ _ _ c => ∀ [Nonempty U] v x, let W := poolValues (flat U V v) 1 1 (fun _ _ _ => trivial) c false
  (probed W true).chance .closed (guesses W true) (fun k => pure (some ((0, (k 0).2 0), v))) = 1 ∧
  (probed W true).chance .closed (guesses W true) (fun _ => pure (some ((0, x), v))) = 1 / Fintype.card U
/-- The premises of (e) hold for an attacker that opens one input and hands in its value at another. It wins with chance
1/|U| + (1 - 1/|U|)/|V|, and its reduction with chance at most r/|V|, so the term for collisions is needed. -/
def Reuses : Prop := Sized fun U V _ _ _ _ => ∀ [Nonempty U] v (r : ℕ) [NeZero r], let S := soft U V ∅ v
  let W := hashedValues S Bool 1 (fun _ _ _ => trivial) false false; let W' := poolValues S 1 r (fun _ _ _ => trivial) false false
  let A := plainly fun _ : (probed W true).Pub => (·.1.map ((0, true), ·)) <$> req (T := probed W true) (.act (.prove 0 false ()))
  A.Meets reading (Law.Plain (probed W true).mark · 1) 0 0 1 ∧ (∀ pk k u, Law.Plain all (S.eval pk k u) 0) ∧
  (probed W true).chance (world .closed _ (unif U)) (guesses W true) A.shadow =
    1 / Fintype.card U + (1 - 1 / Fintype.card U) / Fintype.card V ∧
  ∀ t m, (probed W' true).chance .closed (guesses W' true) (fun k => aside (fun _ => unif U) ((Samples.simulator
    (A.inside (fromInputs S Bool 1 r (fun _ _ _ => trivial) false false ())) t m r none).shadow (fun i => (k i).1, fun j i => (k i).2 j))) ≤
    r / Fintype.card V
/-- The bounds are below 1 at these attackers: (d) for r = 384 and |U| = 128, (e) for r = 192, |V| = 768 and |U| = 256. -/
def Small : Prop := 0 + 24 * 2 ^ 2 / 384 + Real.pi ^ 2 * (2 * 0 + 2) ^ 3 / (3 * 128) < 1 ∧
  192 / 768 + 12 * 2 ^ 2 / 192 + Quantum.collisionBound (0 + 1) (0 + 1) (1 + 1) (1 / 256) < 1
def InnerClaim : Prop := Weakly ∧ Collides ∧ Aims ∧ Pooled ∧ Reuses ∧ Small

section
variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V]
theorem mean_table (p : Prog U (fun _ => V) Prop) : mean (unif (U → V)) (fun k => mean (fixed k p) ind) = lz (unif V) p fun _ => none := by
  rw [lz, Tape.lazy_eq_pi, pi_unif, mean_bind]
/-- Two entries of a uniform table at uniform places. -/
theorem twice [Nonempty U] : (mean (unif (U → V)) fun k => mean (unif U) fun u => mean (unif U) fun u' => ind (k u = k u')).toReal =
    1 / Fintype.card U + (1 - 1 / Fintype.card U) / Fintype.card V := by
  have e (u u' : U) : mean (unif (U → V)) (fun k => ind (k u = k u')) = ind (u' = u) + ind (¬ some u = some u') * (Fintype.card V : ℝ≥0∞)⁻¹ := by
    by_cases h : u' = u
    · simp [h]
    · refine (congrArg _ (funext fun k => (mean_pure _ ind).symm)).trans ((mean_table (.ask u fun a => .ask u' fun b => .ret (a = b))).trans ?_)
      refine (lz_new rfl).trans (mean_all fun a => (lz_new (by simp [h])).trans ((congrArg _ (funext fun b => lz_end.trans (ind_congr eq_comm))).trans ?_))
      simp [mean_ind_eq, h, Ne.symm h]
  rw [mean_comm, mean_all (a := (Fintype.card U : ℝ≥0∞)⁻¹ + .ofReal (1 - 1 / Fintype.card U) * (Fintype.card V : ℝ≥0∞)⁻¹) fun u => by
    rw [mean_comm]; simp only [e, mean_add, mean_mul_const, other, mean_ind_eq, unif_apply],
    ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_ofReal share_le]
  simp [div_eq_mul_inv]
theorem pr_draw {β : Type} (d : PMF β) (f : β → Prog Empty Nothing Prop) :
    Env.closed.Pr (sample d >>= f) = (mean d fun b => .ofReal (Env.closed.Pr (f b))).toReal := by
  simp only [Env.ofReal_pr]
  rw [Env.Pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]; simp only [mean_ind_true]
end
theorem weakly : Weakly := fun U V _ _ _ _ _ => by
  refine ⟨fun n r D => abs_eq_zero.2 (sub_eq_zero.2 (congrArg (fun p : PMF Prop => (p True).toReal) ?_)),
    fun v => gap_eq (one_of _ fun _ _ => rfl) ?_ share_le⟩
  · simp only [Env.closed, Env.law_fixed, map_pure, each_pure, pure_bind, fixed_seq, fixed_sample, each_map, fixed_map, fixed_each,
      PMF.bind_map, ← unif_pi]
    exact PMF.bind_comm ..
  · rw [sub_sub_cancel, ← real_one v, Env.Pr, Env.closed, Env.law_fixed, ← mean_ind_true]
    refine congrArg _ ((mean_bind ..).trans (mean_all fun u => (mean_bind ..).trans ?_))
    refine (congrArg _ (funext fun G => (mean_pure ..).trans (mean_pure _ ind).symm)).trans ?_
    refine (mean_unif_congr (Equiv.funUnique (Fin 1) (U → V)) fun k => mean (fixed k (.ask (u 0 0) fun a => .ret (some a = some v))) ind).trans ?_
    exact (mean_table _).trans ((lz_new rfl).trans (congrArg _ (funext fun a => lz_end.trans (ind_congr Option.some_inj))))
theorem collides : Collides := fun U V _ _ _ _ _ => by
  refine ⟨⟨mass_bare, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_,
    zero_of _ (Hop.leaves_map _ fun _ => not_not.2 fun _ _ _ => Subsingleton.elim ..),
    fun v => gap_eq (one_of _ fun _ _ => rfl) ((ideal_go ..).trans ?_) share_le⟩
  · refine (congrArg₂ (|· - ·|) ((pr_lz _).trans ((congrArg _ (lz_draw.trans (congrArg _ (funext fun k => ?_)))).trans twice))
      ((ideal_go ..).trans ((congrArg _ ?_).trans (real_one (Classical.arbitrary V))))).trans ?_
    · refine (lz_new rfl).trans (congrArg _ (funext fun u => ?_))
      exact (lz_new (by simp)).trans (congrArg _ (funext fun u' => lz_end.trans (ind_congr Option.some_inj)))
    · refine (go_new (by rfl)).trans (mean_all fun y => ?_)
      refine (go_new (by exact Proof.up_ne fun h => nomatch h)).trans ((congrArg _ (funext fun y' => (go_end rfl).trans (ind_congr (Option.some_inj.trans eq_comm)))).trans ?_)
      exact (mean_ind_eq _ y).trans ((unif_apply (α := V) y).trans ((unif_apply _).symm.trans (mean_ind_eq ..).symm))
    · have := share_le (Y := V)
      exact (congrArg _ (by ring)).trans (abs_of_nonneg (by positivity))
  · rw [sub_sub_cancel, ← real_one v]
    exact congrArg _ ((go_new (by rfl)).trans (congrArg _ (funext fun y => (go_end rfl).trans (ind_congr Option.some_inj))))
theorem aims : Aims := fun U V _ _ _ c _ v x => by
  have fr (e) : System.Fresh (S := probed (flatValues U V 1 c v) true) [] e := ⟨flat_shut _ _, fun _ h => nomatch h⟩
  refine ⟨(pr_draw ..).trans ((congrArg _ (mean_all fun e => congrArg ENNReal.ofReal ?_)).trans (ENNReal.toReal_ofReal (r := 1 / Fintype.card V) (by positivity))),
    one_of _ fun e _ => ⟨⟨fr _, rfl⟩, rfl⟩,
    (pr_draw ..).trans ((congrArg _ (congrArg _ (funext fun e => (?_ : _ = ind (e = ((0 : Fin 1), x)))))).trans ((real_one _).trans (by simp)))⟩
  · exact (chance_pure fun _ => rfl).trans ((congrArg _ (mean_probed e.2 true e.1 _ fun y => ind_congr
      ⟨fun h => Option.some.inj h.1.2, fun h => ⟨⟨fresh_nil _, congrArg _ h⟩, rfl⟩⟩)).trans (real_one v))
  · refine (congrArg _ ((chance_pure fun _ => rfl).trans (congrArg _ (mean_all fun y => ind_congr
      ⟨fun h => (Option.some.inj h.2).symm, fun h => ⟨⟨fr _, rfl⟩, congrArg _ h.symm⟩⟩)))).trans (ENNReal.ofReal_toReal (ind_ne_top _))
theorem pooled_holds : Pooled := fun U V _ _ _ c _ v x => by
  have fr (e) : System.Fresh (S := probed (poolValues (flat U V v) 1 1 (fun _ _ _ => trivial) c false) true) [] e :=
    ⟨closedAt _ (fun _ => by simp) _, fun _ h => nomatch h⟩
  have one (g : (Fin 1 → U) → U) {a} (h : mean (unif (Fin 1 → U)) (fun u => ind (g u ∈ Set.range u)) = a) :
      (probed (poolValues (flat U V v) 1 1 (fun _ _ _ => trivial) c false) true).chance .closed (guesses _ true)
        (fun k => pure (some ((0, g (k 0).2), v))) = a.toReal := by
    refine (chance_pure (P := fun y => g (y.1 0).2 ∈ Set.range (y.1 0).2) fun y => ?_).trans (congrArg _ ?_)
    · by_cases u : g (y.1 0).2 ∈ Set.range (y.1 0).2
      · refine (congrArg (Prog.bind · _) (@if_pos _ (_) u _ _ _)).trans ?_
        exact congrArg Prog.ret (propext (iff_of_true ⟨fr _, rfl⟩ u))
      · refine (congrArg (Prog.bind · _) (@if_neg _ (_) u _ _ _)).trans ?_
        exact congrArg Prog.ret (propext (iff_of_false (fun h => nomatch h.2) u))
    · simp only [each, fixed_map, fixed_seq, fixed_sample, fixed_pure, mean_map, mean_bind, mean_pure, Fin.cons_zero, h, mean_const]
  refine ⟨one (· 0) (mean_all fun _ => ind_pos ⟨0, rfl⟩), (one (fun _ => x) rfl).trans ?_⟩
  rw [← mean_unif_congr (Equiv.funUnique (Fin 1) U).symm]
  simpa using real_one x
theorem reuses : Reuses := fun U V _ _ _ _ _ v r _ => by
  refine ⟨⟨mass_bare, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ _ _ => trivial, (pr_lz _).trans ((congrArg _ (lz_draw.trans
    (congrArg _ (funext fun k => (lz_new rfl).trans (congrArg _ (funext fun u => ?_)))))).trans twice), fun t m => ?_⟩
  · refine (lz_new (by simp)).trans (congrArg _ (funext fun u' => lz_end.trans (ind_congr ?_)))
    have : System.Fresh (S := probed (hashedValues (soft U V ∅ v) Bool 1 (fun _ _ _ => trivial) false false) true)
        [⟨.act (.prove 0 false ()), (some (k u), ())⟩] (0, true) := ⟨?_, by simp⟩
    · simpa [this] using eq_comm
    rintro ⟨l, s, o⟩
    rcases List.suffix_cons_iff.1 s with rfl | s
    · simp [List.suffix_cons_iff] at o
    · simp [List.suffix_nil.1 s] at o
  · refine (targets.1 _ _ _ 1 r _ _ _ _ _ (Quantum.Lifting.tabled_fixed _ _)).trans ((mul_le_mul_of_nonneg_left
      ((targets.2 U V ∅ v r).1 _ fun e k u _ j _ => ?_) (by positivity)).trans (by simp [mass, div_eq_mul_inv]))
    refine Hop.calls_via (c := (· matches .inr (.peek (.inr _)))) (k := 1) (n := 0) (Hop.calls_add (m := 0) (calls_keeps _ ?_ _) fun _ => trivial) ?_
    · refine (Samples.main.2.2.2.2.2 _ _ _ _ _ _ _ t m r none _ _ (fun g => ¬ g matches .inl (.inr (.peek (.inr _)))) (fun _ => True) ?_ ?_ trivial).2 _ ?_
      · exact fun _ _ => ⟨nofun, fun y => by rcases y with ⟨_ | _, _⟩ <;> first | trivial | exact fun _ _ => trivial⟩
      · exact fun _ _ y => by rcases y with ⟨_ | _, _⟩ <;> first | trivial | exact fun _ _ => trivial
      · rintro ((_ | _ | _ | _ | _) | _) <;> simp
    · rintro (⟨⟨⟩⟩ | c | (_ | _) | (⟨⟨⟩⟩ | c) | g) <;> dsimp only <;> (try split_ifs) <;>
        first | trivial | exact ⟨Nat.zero_le _, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => trivial⟩
theorem small : Small := by
  have a := Real.pi_lt_four
  have b := Real.pi_pos
  have c : √(2 * (0 + 1) * (0 + 1) : ℝ) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have d := Real.sqrt_nonneg (2 * (0 + 1) * (0 + 1) : ℝ)
  exact ⟨by nlinarith, by unfold Quantum.collisionBound; generalize √(2 * (0 + 1) * (0 + 1) : ℝ) = s at c d; nlinarith⟩
theorem innerClaim : InnerClaim := ⟨weakly, collides, aims, pooled_holds, reuses, small⟩
end Vrf.Qrom.Normal.Witness
