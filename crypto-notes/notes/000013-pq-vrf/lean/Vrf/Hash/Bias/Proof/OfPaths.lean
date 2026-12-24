import Vrf.Hash.Bias.Proof.Checks
import Vrf.Hash.Bias.Statement.Schemes
/-! The three games for a verifier with one output for each proof. -/
noncomputable section
namespace Vrf.Hash.Bias
open Classical Common Quantum Quantum.Textbook Vrf.Core
open scoped ENNReal
variable {X Y Key In Proof Lab : Type} [Fintype Y] [Nonempty Y] [Fintype In]
  {verify : Key → In → Proof → Program X Y (Option Y)} {P : Paths X Y Key In} {v : ℕ} {γ : ℝ} (ok : P.Ok γ)
  (hV : ∀ pk i π, P.Checks v (fun _ : Unit => some (pk, i)) ((fun y => (y.map ((), ·)).toList) <$> verify pk i π))
local notation "S" => (Verifier.mk Key In Y Proof verify : Verifier X fun _ => Y)
def one (verify : Key → In → Proof → Program X Y (Option Y)) (l : Lab) (pk : Key) (i : In) (π : Proof) : Program X Y (List (Lab × Y)) :=
  (fun y => (y.map (l, ·)).toList) <$> verify pk i π
theorem flat_toList {α : Type} {k : ℕ} (u : Fin k → Option α) :
    (List.ofFn fun i => (u i).toList).flatten = (List.ofFn u).filterMap id := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, ih]; cases u 0 <;> rfl
theorem core_late (T : Verifier X fun _ => Y) {m N} (χ : PMF (Fin m → T.In)) (last A) :
    (Env.random fun _ => unif Y).Pr ((T.late (N := N) χ last).run (fun _ => A) ()) = late (fun _ => χ)
      (fun f p => if Function.Injective fun i => (f.1.1 i, f.2 i) then last f p else pure False) A := by
  have host : (T.late (N := N) χ last).host = register fun _ => χ := by funext c s; cases c <;> rfl
  rw [env_pr, late, ← host]; rfl
include hV
omit [Fintype Y] [Nonempty Y] [Fintype In] in
theorem checks_one {place : Lab → Option (Key × In)} {l pk i} (h : place l = some (pk, i)) (π) :
    P.Checks v place (one verify l pk i π) := by
  refine ((hV pk i π).relabel (fun _ => l) fun _ => h).congr fun H => congrArg _ ?_
  rw [one, Functor.map_map]; congr 1; funext y; cases y <;> rfl
include ok
theorem lists (any : AnyKey) : Lists S v (1 / Fintype.card Y + γ) := by
  intro k W ε hε hW
  let all (l : List (Key × In × Proof)) : Program X Y (List ((Key × In) × Y)) :=
    l.foldr (fun c w => do let a ← one verify (c.1, c.2.1) c.1 c.2.1 c.2.2; (a ++ ·) <$> w) (pure [])
  have c l : P.Checks (l.length * v) some (all l) := by
    induction l with
    | nil => exact .nil
    | cons c l ih => exact ((checks_one hV rfl _).append ih).mono (by simp [add_mul, add_comm])
  have e (l : List (Key × In × Proof)) : List.map (fun z => ((z.1, z.2.1), z.2.2)) <$> l.foldr (fun c w => do
      let v ← verify c.1 c.2.1 c.2.2; pure ((v.map (c.1, c.2.1, ·)).toList ++ (← w))) (pure []) = all l := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [all, List.foldr_cons, one, bind_map_left, _root_.map_bind] at ih ⊢
      refine congrArg _ (funext fun y => ?_)
      rw [← ih, Functor.map_map]; cases y <;> simp
  have b := any X Y Key In _ P (fun l => if l.length ≤ k then all l else pure []) W (k * v) γ ε ok
    (fun l => by split; exacts [(c l).mono (Nat.mul_le_mul_right _ ‹_›), .nil]) hε hW
  have le (A : Program X Y (List (Key × In × Proof))) (h : Leaves (·.length ≤ k) A) :
      (S).displays (.random fun _ => unif Y) (fun L => ∃ pk w, W pk w ∧ ∀ z ∈ w, (pk, z) ∈ L) (fun _ => A) ≤
      shows (fun l => if l.length ≤ k then all l else pure []) W A := by
    rw [Verifier.displays, env_pr]
    refine pr_le_of (random_le fun g => ?_)
    simp only [fixed_seq, Common.mean_bind]
    refine mean_mono _ fun l hl => ?_
    have : l.length ≤ k := by
      rw [Common.fixed_eq_lawWith] at hl
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
      exact lawWith_leaves h _ r hr
    rw [if_pos this, ← e, fixed_map, fixed_map, Common.mean_map, Common.mean_map]
    exact mean_ind_mono _ fun L _ ⟨pk, w, a, b⟩ => ⟨pk, w, a, fun z hz => List.mem_map.2 ⟨_, b z hz, rfl⟩⟩
  exact ⟨fun A q h l => (le A l).trans (by simpa using b.1 A q h), fun A q d n h l => (le _ l).trans (by simpa using b.2 A q d n h)⟩
theorem accounts (lt : Late) : Accounts S v (1 / Fintype.card Y + γ) := by
  intro Acc _ account beacon t k W ε hε hW
  let place (f : (Acc → Key) × (Fin t → Node)) (i : In) := if ∃ j, beacon i = f.2 j then some (f.1 (account i), i) else none
  have pl {f i u} (h : u ∈ place f i) : (∃ j, beacon i = f.2 j) ∧ u = (f.1 (account i), i) := by
    simpa [place, eq_comm (a := u)] using h
  have b := lt X Y Key In In (Fin k → In × Proof) _ _ P (fun _ => unif (Fin t → Node)) place
    (fun f => accepted S (fun i => if ∃ j, beacon i = f.2 j then some (f.1 (account i)) else none) (k := k)) W (k * v)
    (Fintype.card Acc) γ (t / 2 ^ 256) ok (fun f l => ?_)
    (fun f l l' u h h' => congrArg Prod.snd ((pl h).2.symm.trans (pl h').2))
    (fun f => ⟨Finset.univ.image f, Finset.card_image_le, fun b l u h => by simp [(pl h).2]⟩) (fun f u => ?_) (by positivity)
  · have al A := allowed_le (X := X) (Show := Fin k → In × Proof) (β := fun _ => unif (Fin t → Node)) (W := W) hε
      (fun keys => (mean_unif_prod fun u => ind (Meets (W (keys, u.1)) u.2)).symm.trans_le ((pr_le_iff hε).1 (hW keys))) A
    refine ⟨fun A q h => ?_, fun A q d n h => ?_⟩
    · have := (b.1 A q h).mono le_rfl (al A)
      simp only [Within, Bool.false_eq_true, if_false] at this
      refine this.trans (le_of_eq ?_); push_cast; ring
    · have := (b.2 A q d n h).mono le_rfl (al _)
      simp only [Within, if_true] at this
      refine this.trans ?_
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℝ) = (q + n : ℕ) + k * v + Fintype.card Acc := ⟨q + n + k * v + Fintype.card Acc, by push_cast; rfl⟩
      simp only [Nat.cast_mul, ← hN]
      have : √(N * (t / 2 ^ 256) : ℝ) ≤ t * N / 2 ^ 128 := Real.sqrt_le_iff.2 ⟨by positivity, by
        have : ((t * N : ℕ) : ℝ) ≤ (t * N : ℕ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero _
        rw [div_pow, ← pow_mul, ← mul_div_assoc]; push_cast at this
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
      rw [show (t * (2 * N / 2 ^ 128) : ℝ) = 2 * (t * N / 2 ^ 128) by ring]; linarith
  · refine (Paths.Checks.each (V := fun j => if ∃ i, beacon (l j).1 = f.2 i then
      one verify (l j).1 (f.1 (account (l j).1)) (l j).1 (l j).2 else pure []) fun j => ?_).congr fun H => congrArg _ ?_
    · split
      · exact checks_one hV (place := place f) (if_pos ‹_›) _
      · exact .nil
    · have : (fun j => if ∃ i, beacon (l j).1 = f.2 i then one verify (l j).1 (f.1 (account (l j).1)) (l j).1 (l j).2 else pure []) =
          fun j => Option.toList <$> (if ∃ i, beacon (l j).1 = f.2 i then some (f.1 (account (l j).1)) else none).elim (pure none)
            fun pk => Option.map ((l j).1, ·) <$> verify pk (l j).1 (l j).2 := funext fun j => by split <;> simp [one]
      rw [this, each_map, accepted, Functor.map_map]
      exact congrArg (· <$> _) (funext fun u => (flat_toList u).symm)
  · refine (pr_mono _ (E' := fun b : Fin t → Node => ∃ j ∈ Finset.univ, beacon u.2 = b j) ?_).trans
      ((pr_exists Finset.univ _ (fun j (b : Fin t → Node) => beacon u.2 = b j) fun j _ => (pr_coord j _).le).trans (le_of_eq ?_))
    · rintro b ⟨l, h⟩
      obtain ⟨⟨j, e⟩, rfl⟩ := pl h; exact ⟨j, Finset.mem_univ _, e⟩
    · rw [card_node]; simp [div_eq_mul_inv]
theorem unbiased (lt : Late) : Unbiased S v (1 / Fintype.card Y + γ) := by
  intro m N χ want μ hχ hμ E
  let Inj (f : (S).Fixed m N) := Function.Injective fun i => (f.1.1 i, f.2 i)
  let place (f : (S).Fixed m N) (j : Fin m) := if Inj f then some (f.1.1 j, f.2 j) else none
  have pl {f j u} (h : u ∈ place f j) : Inj f ∧ u = (f.1.1 j, f.2 j) := by simpa [place, eq_comm (a := u)] using h
  let flat (w : Fin m → Option Y) := (List.ofFn fun j => ((w j).map (j, ·)).toList).flatten
  let V (f : (S).Fixed m N) (p : Fin m → Option Proof) : Program X Y (List (Fin m × Y)) :=
    if Inj f then flat <$> each m fun i => (p i).elim (pure none) (verify (f.1.1 i) (f.2 i)) else pure []
  let W (f : (S).Fixed m N) (w : List (Fin m × Y)) := Inj f ∧ ∃ u, want f u ∧ w = flat u
  have b := lt X Y Key In (Fin m) _ _ _ P (fun _ => χ) place V W (m * v) m γ μ ok (fun f p => ?_)
    (fun f l l' u h h' => (pl h).1 ((pl h).2.symm.trans (pl h').2))
    (fun k => ⟨Finset.univ.image k.1, Finset.card_image_le.trans (by simp), fun b l u h => by simp [(pl h).2]⟩)
    (fun k u => (pr_mono _ fun b ⟨l, h⟩ => ⟨l, by rw [(pl h).2]⟩).trans (hχ u.2)) hμ
  · have l1 A : (S).steers E χ want (fun _ => A) ≤ steers (fun _ => χ) V W A := by
      rw [Verifier.steers, core_late]
      refine late_le _ _ fun f p g => ?_
      by_cases h : Inj f
      · simp only [V, if_pos h, if_pos (show Function.Injective _ from h), fixed_map, Common.mean_map]
        exact mean_ind_mono _ fun u _ w => ⟨_, ⟨h, u, w, rfl⟩, fun _ k => k⟩
      · simp [if_neg (show ¬ Function.Injective _ from h), fixed, Prog.pure_eq]
    have l2 A : allowed (fun _ => χ) W A ≤ (S).allowed E χ want (fun _ => A) (unif Y) := by
      rw [Verifier.allowed, core_late]
      refine late_le _ _ fun f p g => ?_
      by_cases h : Inj f
      · have e (i : Fintype (Fin m → Y)) : @unif _ i _ = each m fun _ => unif Y := by
          rw [← unif_pi]; congr; exact Subsingleton.elim ..
        simp only [if_pos (show Function.Injective _ from h), fixed_map, Common.mean_map]
        rw [e]
        refine mean_ind_mono _ fun y _ ⟨_, ⟨_, u, w, rfl⟩, k⟩ => ⟨{i | (u i).isSome}, ?_⟩
        convert w using 2 with i
        cases e : u i with
        | none => simp [e]
        | some z => simpa [e] using k (i, z) (by simp [flat, List.mem_ofFn']; exact e)
      · simp only [fixed_map, Common.mean_map]
        exact (mean_le _ fun y _ => (ind_neg fun ⟨_, k, _⟩ => h k.1).le).trans zero_le
    exact ⟨fun A q h => by simpa using (b.1 A q h).mono (l1 A) (l2 A), fun A q d n h => by simpa using (b.2 A q d n h).mono (l1 _) (l2 _)⟩
  · simp only [V]; split
    · refine (Paths.Checks.each (V := fun j => (p j).elim (pure []) (one verify j (f.1.1 j) (f.2 j))) fun j => ?_).congr
        fun H => congrArg _ ?_
      · cases p j
        · exact .nil
        · exact checks_one hV (place := place f) (if_pos ‹_›) _
      · have : (fun j => (p j).elim (pure []) (one verify j (f.1.1 j) (f.2 j))) = fun j => (fun y => (y.map (j, ·)).toList) <$>
            (p j).elim (pure none) (verify (f.1.1 j) (f.2 j)) := funext fun j => by cases p j <;> rfl
        rw [this, each_map, Functor.map_map]
    · exact .nil
omit hV ok in
theorem ofPaths (any : AnyKey) (lt : Late) : OfPaths := fun _ _ _ _ _ _ _ _ _ _ _ _ ok hV =>
  ⟨lists ok hV any, accounts ok hV lt, unbiased ok hV lt⟩
end Vrf.Hash.Bias
