import Common.Hops.Witness.Attackers
import Vrf.Hash.Bias.Witness.Grind
import Vrf.Hash.Walk.Proof.Numbers
import Vrf.Hash.Walk.Proof.Public
import Vrf.Hash.Walk.Proof.Search
import Vrf.Hash.Walk.Proof.Unique
/-! # Broken schemes, and runs that need each term -/
noncomputable section
namespace Vrf.Hash.Walk.Witness
open Classical Common Quantum Vrf.Core Vrf.Tape
open scoped ENNReal
/-- The points themselves as the oracle's domain. -/
abbrev Pt (s : Shape) (Msg : Type) := Point s.k (Key s) Msg
abbrev same (s : Shape) (Msg : Type) : Pt s Msg ↪ Pt s Msg := .refl _
/-- 14 tables of 2^20 with public indices, 12 tables of 2^20, and one table of one secret. -/
abbrev bare : Shape := { short with hides := false }
abbrev twelve : Shape := ⟨12, 20, .tree, by norm_num, true⟩
abbrev one : Shape := ⟨1, 0, .flat, by norm_num, true⟩
/-- Public indices lose the game of Theorem 6, within its limits. -/
def PublicLoses : Prop := Finite (Pt bare (Fin (2 ^ 25 + 1))) ∧ ∃ q A, Limits bare (same bare (Fin (2 ^ 25 + 1))) q (2 ^ 10) A ∧
  (2 * q / 2 ^ 128 : ℝ) < 1 / 2 ^ 90 ∧ 0.999 ≤ advantage bare _ A
/-- Any list of outputs, and then any list of challenges. -/
def asks {X Msg : Type} (s : Shape) (e : Point s.k (Key s) Msg ↪ X) (l l' : List Msg) : (owner s e).Tester := fun _ =>
  l.foldr (fun m w => call (R := (owner s e).Tests) (.inr (.inl (.output (0, m)))) >>= fun _ => w)
    (l'.foldr (fun m w => call (R := (owner s e).Tests) (.inr (.inr (0, m))) >>= fun _ => w) (pure True))
/-- Outputs and challenges are free. A hash and a proof are not. -/
def Budgets : Prop := ∀ (X Msg : Type) (s : Shape) (e : Point s.k (Key s) Msg ↪ X), (∀ l l', Limits s e 0 0 (asks s e l l')) ∧
  (∀ Q x, ¬ Limits s e 0 Q fun _ => call (R := (owner s e).Tests) (.inl x) >>= fun _ => pure True) ∧
  ∀ q m, ¬ Limits s e q 0 fun _ => call (R := (owner s e).Tests) (.inr (.inl (.act (.prove 0 m ())))) >>= fun _ => pure True
/-- Plain search beats the bound of Theorem 6 at 35 tables of 2^14 with 2^11 proofs and 2^108 trials, and at 12 tables of 2^20
with 2^10 proofs and 2^120 trials. -/
def SearchWins : Prop :=
  (let Msg := Fin (2 ^ 11) ⊕ Fin (2 ^ 108); Finite (Pt long Msg) ∧ ∃ q A, Limits long (same long Msg) q (2 ^ 11) A ∧
    (2 * q / 2 ^ 128 : ℝ) < 1 / 2 ^ 13 ∧ 1 / 10 ≤ advantage long _ A) ∧
  let Msg := Fin (2 ^ 10) ⊕ Fin (2 ^ 120); Finite (Pt twelve Msg) ∧ ∃ q A, Limits twelve (same twelve Msg) q (2 ^ 10) A ∧
    (2 * q / 2 ^ 128 : ℝ) < 1 / 9 ∧ 4 / 9 ≤ advantage twelve _ A
/-- Both terms of the bound on secrecy are needed. One proof opens a table of one secret, and with no proof a guess remains. -/
def Terms : Prop := Finite (Pt one (Fin 2)) ∧
  (∃ A, Limits one (same one (Fin 2)) 3 1 A ∧ 1 - 1 / 2 ^ 256 ≤ advantage one _ A) ∧
  (∃ A, Limits one (same one (Fin 2)) 2 0 A ∧ 1 / 2 ^ 128 - 1 / 2 ^ 256 ≤ advantage one _ A) ∧ survives (2 ^ 0) 0 1 2 = 0
/-- Two proofs with the secrets 0 and 1, under the key of zeros. -/
def pair : Unit → Prog (Pt one Unit) (Nodes _) ((scheme one (same one Unit)).Claim × Proof one) :=
  fun _ => pure (((0, fun _ _ => 0), (), fun _ => (0, [])), fun _ => (1, []))
/-- A hash under which all leaves are 0. -/
def weak : Pt one Unit → Node | .output _ _ x => Fin.append (x 0) (x 0) | _ => 0
/-- Under that hash the pair is a fork, and the reduction finds a collision. -/
def Pins : Prop := (scheme one (same one Unit)).forks (.fixed weak) pair = 1 ∧
  collision (.fixed weak) (oracle (same one Unit)) ((finder one _).run pair ()) = 1 ∧
  clash one weak (0, fun _ _ => 0) () (fun _ => (0, [])) (fun _ => (1, [])) = some (.leaf 0 0 0, .leaf 0 0 1)
/-- Two trees of two secrets, under a hash that is 0 below the output. Two proofs that differ in the second secret are accepted
with different outputs, and the named pair is that of their leaves. -/
def Second : Prop :=
  let s : Shape := ⟨2, 1, .tree, by norm_num, true⟩
  let g : Pt s Unit → Node := fun | .output _ _ x => Fin.append (x 0) (x 1) | _ => 0
  let π (x : Half) : Proof s := ![(0, [0]), (x, [0])]
  (∀ x, verify (M := Id) s g (0, (0 : Node)) () (π x) = some (Fin.append (0 : Half) x)) ∧
    clash s g (0, (0 : Node)) () (π 0) (π 1) = some (.leaf 0 2 0, .leaf 0 2 1)
/-- A verifier that does not compare the ends of the paths with the key. -/
@[reducible] def loose (Msg : Type) : Verifier (Pt one Msg) (Nodes _) := { (scheme one (same one Msg)).toVerifier with
  verify := fun pk m π => some <$> oracle (same one Msg) (.output pk m (π · |>.1)) }
/-- The calls that `Forks` adds. -/
def added (s : Shape) : ℕ := 2 * (s.k + 1) * (2 + depth s.h s.kind) + 2 + 2
/-- It is forked with no query, by a program and by a quantum adversary, far above both bounds. It also loses the game on
late inputs. -/
def LooseLoses : Prop := Law.Calls All (pair ()) 0 ∧ 1 - birthday 2 ≤ (loose Unit).forks (rom _) pair ∧
  (∃ A : Attacker Unit (Pt one Unit) (Nodes _) ((loose Unit).Claim × Proof one), A.Caps All 1 0 0 0 ∧ A.shadow = pair) ∧
  birthday (0 + added one) < 1 - birthday 2 ∧ cubic 0 0 (0 + added one) < 1 - birthday 2 ∧
  ¬ Bias.Unbiased (loose Node) one.checks ((one.k + 3) / 2 ^ 256)
/-- The collision terms of bias and the bounds on forks are small at 2^100 classical or 2^60 quantum calls. -/
def Small : Prop := short.checks = 310 ∧ long.checks = 72 ∧ added short = 664 ∧ added long = 148 ∧ ∀ s ∈ [short, long],
  ((2 : ℝ) ^ 100) ^ 2 * ((s.k + 3) / 2 ^ 256) < 1 / 2 ^ 50 ∧ 10 * ((2 : ℝ) ^ 60) ^ 3 * ((s.k + 3) / 2 ^ 256) < 1 / 2 ^ 67 ∧
    birthday (2 ^ 100 + added s) < 1 / 2 ^ 56 ∧ cubic (2 ^ 60) (2 ^ 60) (0 + added s) < 1 / 2 ^ 72
def Inhabited' : Prop := Nonempty Shape ∧ ∀ s : Shape, Nonempty (Key s) ∧ Nonempty (Proof s) ∧ Nonempty (Pt s Unit ↪ Pt s Unit) ∧
  ∀ q Q, ∃ A, Limits s (same s Unit) q Q A

theorem finite_pt (s : Shape) (Msg : Type) [Finite Msg] : Finite (Pt s Msg) := by
  have : Finite (Top s.k s.h s.kind) := by generalize s.kind = κ; cases κ <;> unfold Top <;> infer_instance
  let f : (Node × Fin (2 ^ 32)) ⊕ (Half × Fin (2 ^ 32) × Half) ⊕ (Node × Node) ⊕ (Fin s.k → Node) ⊕
      (Key s × Msg × (j : Fin s.k) × (Fin j → Half)) ⊕ Key s × Msg × (Fin s.k → Half) → Pt s Msg
    | .inl a => .secret a.1 a.2 | .inr (.inl a) => .leaf a.1 a.2.1 a.2.2 | .inr (.inr (.inl a)) => .parent a.1 a.2
    | .inr (.inr (.inr (.inl a))) => .roots a | .inr (.inr (.inr (.inr (.inl a)))) => .index a.1 a.2.2.1 a.2.1 a.2.2.2
    | .inr (.inr (.inr (.inr (.inr a)))) => .output a.1 a.2.1 a.2.2
  refine .of_surjective f fun p => ?_
  cases p
  exacts [⟨.inl (_, _), rfl⟩, ⟨.inr (.inl (_, _, _)), rfl⟩, ⟨.inr (.inr (.inl (_, _))), rfl⟩, ⟨.inr (.inr (.inr (.inl _))), rfl⟩,
    ⟨.inr (.inr (.inr (.inr (.inl (_, _, ⟨_, _⟩))))), rfl⟩, ⟨.inr (.inr (.inr (.inr (.inr (_, _, _))))), rfl⟩]
theorem last_out (n : ℕ) : Fin.last n ∉ Set.range (Fin.castSuccEmb (n := n)) := fun ⟨a, h⟩ => (Fin.castSucc_lt_last a).ne h
theorem publicLoses : PublicLoses := by
  have := finite_pt bare (Fin (2 ^ 25 + 1))
  refine ⟨this, _, _, aims_limits _ (Fin.last _) Fin.castSuccEmb (.inr (by norm_num)), by norm_num,
    figures.1.trans (le_of_eq_of_le ?_ (aims_wins _ _ _ (.inl (by simp)) (last_out _)))⟩
  norm_num only
theorem budgets : Budgets := fun _ _ s e => by
  refine ⟨fun l l' pk => ?_, fun _ _ h => absurd (h fun _ => Classical.arbitrary _).1.1 (by simp),
    fun _ _ h => absurd (h fun _ => Classical.arbitrary _).2.1 (by simp [proves])⟩
  unfold asks
  constructor <;> induction l with
  | nil => induction l' with
    | nil => trivial
    | cons a l ih => exact ⟨le_rfl, fun _ => ih⟩
  | cons a l ih => exact ⟨le_rfl, fun _ => ih⟩
theorem le_survives {e Q k a b : ℕ} (hb : 0 < b) (h : a * ((2 ^ e) ^ Q) ^ k ≤ ((2 ^ e) ^ Q - (2 ^ e - 1) ^ Q) ^ k * b) :
    (a / b : ℝ) ≤ survives (2 ^ e) Q k 1 := by
  have e1 := scaled 1 (2 ^ e) Q (by positivity) Nat.one_le_two_pow
  have e2 := scaled ((2 ^ e - 1) ^ Q) ((2 ^ e) ^ Q) k (by positivity) (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  rw [Nat.cast_one] at e1
  rw [one_query, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h
theorem searchWins : SearchWins := by
  have a := finite_pt long (Fin (2 ^ 11) ⊕ Fin (2 ^ 108))
  have b := finite_pt twelve (Fin (2 ^ 10) ⊕ Fin (2 ^ 120))
  have a' := plainSearch _ _ long (same ..) _ _ (.refl (Fin (2 ^ 11) ⊕ Fin (2 ^ 108))) (by decide)
  have b' := plainSearch _ _ twelve (same ..) _ _ (.refl (Fin (2 ^ 10) ⊕ Fin (2 ^ 120))) (by decide)
  have p := le_survives (e := 14) (Q := 2 ^ 11) (k := 35) (a := 91) (b := 100 * 2 ^ 108) (by norm_num) (by decide +kernel)
  have q := le_survives (e := 20) (Q := 2 ^ 10) (k := 12) (a := 99) (b := 100 * 2 ^ 120) (by norm_num) (by decide +kernel)
  refine ⟨⟨a, _, _, a'.1, by norm_num, le_trans ?_ a'.2⟩, b, _, _, b'.1, by norm_num, le_trans ?_ b'.2⟩
  · dsimp only; generalize survives (2 ^ 14) _ _ _ = x at p ⊢; norm_num at p ⊢; linarith
  · dsimp only; generalize survives (2 ^ 20) _ _ _ = x at q ⊢; norm_num at q ⊢; linarith
theorem terms : Terms := by
  have := finite_pt one (Fin 2)
  refine ⟨this, ⟨_, aims_limits _ (Fin.last 1) Fin.castSuccEmb (.inr le_rfl),
    le_of_eq_of_le (by norm_num) (aims_wins _ _ _ (.inr rfl) (last_out 1))⟩,
    ⟨_, aims_limits _ 0 (Function.Embedding.ofIsEmpty (α := Fin 0)) (.inl rfl), le_trans ?_ (le_abs_self _)⟩, ?_⟩
  · have := Fintype.ofFinite (Pt one (Fin 2))
    refine sub_le_sub ?_ (aims_no _ _ _ (.inr rfl) (by simp))
    have : (2 ^ 128 : ℝ≥0∞)⁻¹ ≤ _ :=
        le_trans ?_ (test_eq (same one (Fin 2)) true (aims one _ 0 (Function.Embedding.ofIsEmpty (α := Fin 0)))).ge
    · simpa [Env.Pr] using ENNReal.toReal_mono (PMF.apply_ne_top _ _) this
    refine le_trans ?_ (whole_mono _ (F := fun ω _ => ind (cut 16 (ω.S (0, 0)) = 0)) fun ω U => ?_)
    · unfold whole; iterate 4 refine le_mean _ fun _ _ => ?_
      simp only [Common.mean_const]; rw [mean_update (0, 0)]
      simp only [Function.update_self, Common.mean_const, mean_cut, le_refl]
    · rw [run_aims _ _ _ ω (.inr rfl) (by simp)]
      refine ind_mono fun h => (ω.hash_pt _ (.inr (.inr 0))).symm.trans (congrArg (fun x => ω.H _ (.output _ 0 x)) (funext fun j => ?_))
      rw [found, if_neg (by simp), ← h, World.met, Subsingleton.elim j 0, Subsingleton.elim (α := Fin 1) (ω.idx 0 0) 0]
  · rw [survives, pr_mean, tables, Common.mean_bind, mean_table]
    have (a : Fin 2 → Fin (2 ^ 0)) (b : Fin 0 → Fin (2 ^ 0)) : G a b = 0 := by revert a b; decide
    simp [this, tables, ind]
theorem ne01 : (0 : Half) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)
theorem pins : Pins := by
  have v (x : Half) : verify (M := Id) one (fun p => weak (same one Unit p)) (0, fun _ _ => 0) () (fun _ => (x, [])) =
      some (Fin.append x x) := (verify_eq ..).trans (if_pos ⟨fun _ => rfl, by simp only [fits]; exact decide_eq_true fun _ => rfl⟩)
  have a : (scheme one (same one Unit)).forks (.fixed weak) pair = 1 := by
    rw [Verifier.forks, Env.Pr, Env.law_fixed]
    simp only [pair, pure_bind, fixed_bind, show ∀ a b c, fixed weak _ = _ from sim_verify one (Sim.fixed weak) (sim_oracle _ weak),
      PMF.pure_bind, v]
    have : Fin.append (0 : Half) (0 : Half) ≠ Fin.append (1 : Half) (1 : Half) := fun h => absurd (congrFun h 0) (by decide)
    simp [pure, fixed, this]
  refine ⟨a, le_antisymm (Env.pr_le_one ..) (a ▸ (forks _ _ one _).2.2 _ _ (Lifting.tabled_fixed ..)), ?_⟩
  simp [clash, fits, reach, index, climb, lastDiff, ne01, List.finRange_succ, addr, weak, pos]
theorem second : Second := by
  unfold Second; intro s g π
  refine ⟨fun x => (verify_eq ..).trans (if_pos ⟨by simp [Fin.forall_fin_two, depth, s, π], by simp [fits, s, g, Functor.map]⟩), ?_⟩
  have z : pos 1 0 = 0 := by decide +kernel
  have r : reach (M := Id) s g (0, (0 : Node)) () (π 1) = reach (M := Id) s g (0, (0 : Node)) () (π 0) :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have t (x) : (reach s (noted g) (0, (0 : Node)) () (π x) 1).2 =
    [.index (0, (0 : Node)) 1 () (before (π 0 · |>.1) 1), .leaf 0 2 x, .parent 0 0] := by
    rw [show before (π 0 · |>.1) 1 = before (π x · |>.1) 1 from funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl]
    simp only [reach, index, noted, Functor.map, bind, Function.comp, g, s, z]; rfl
  have f : ((List.finRange s.k).find? fun j => π 0 j ≠ π 1 j) = some 1 := by simp [List.finRange_succ, π, s, ne01]
  simp only [clash, r, f, Option.bind_some, t]
  simp [fits, s, lastDiff, ne01, noted, Functor.map, Function.comp]
open Bias Bias.Witness Textbook in
theorem steered : ¬ Bias.Unbiased (loose Node) one.checks ((one.k + 3) / 2 ^ 256) := fun h => by
  let pk : Key one := (0, fun _ _ => 0)
  let pt (m : Node) (i : Fin 1024) : Pt one Node := .output pk m fun _ => secrets i
  have inj (m) : Function.Injective (pt m) := fun i j h => by injection h with _ _ h; exact secrets.injective (congrFun h 0)
  have b := (h 1 Unit ((unif Node).map fun u _ => u) (fun _ y => ∃ z ∈ y 0, z 0 = 0) (1 / 2 ^ 256) (fun i => ?_)
    (by positivity)).1 (.ask (.inr (fun _ => pk, ())) fun x => left ((fun i _ => some fun _ => (secrets i, [])) <$> grind (pt (x 0)))) 1024
    ⟨Nat.zero_le _, fun _ => (calls_left (calls_grind ..).map).law⟩
  · have inj1 {α : Type} (f : Fin 1 → α) : Function.Injective f := fun _ _ _ => Subsingleton.elim ..
    simp only [Bias.Within, Bool.false_eq_true, if_false, Verifier.steers, Verifier.allowed, core_late, late_first, inj1, if_true] at b
    refine absurd (le_trans (le_pr_bind (c := 3 / 4) fun u => ?_) (b.trans (add_le_add_left (add_le_add_left
      (pr_bind_le (c := 1 / 256) (by positivity) fun u => ?_) _) _))) (by norm_num [Shape.checks, depth])
    · refine le_trans ?_ (random_ge (inj (u 0)) (good := fun ω : _ → Node => ∃ i, ω i 0 = 0) fun H g => ⟨True, ?_, trivial⟩)
      · have := Bias.Witness.misses; rw [pr_not] at this; linarith
      · rw [bind_map_left, fixed_seq, fixed_grind, PMF.pure_bind]
        simp only [each_succ, each_zero, Option.elim]
        exact congrArg PMF.pure (eq_true ⟨_, rfl, pick_spec g⟩)
    · rw [random, extra, lazy_map, pr_map, show lazy _ (sample _) _ = _ from PMF.bind_pure _, ← unif_pi, ← pr_zero]
      refine le_of_le_of_eq (pr_mono _ ?_) (pr_point 0 _)
      rintro y ⟨s, z, a, c⟩
      split at a <;> cases a; exact c
  · rw [pr_map, ← card_node, ← pr_eq_value i]
    exact pr_mono _ fun u ⟨_, e⟩ => e
theorem looseLoses : LooseLoses := by
  refine ⟨trivial, ?_, Hop.Witness.embeds _ _ _ _ _ pair 0 fun _ => trivial, by norm_num [birthday, added, depth], ?_, steered⟩
  · let c := finally' (X := Pt one Unit) fun _ : (loose Unit).Claim × Proof one => pure
      ((.output (0, fun _ _ => 0) () 0, .output (0, fun _ _ => 0) () 1) : Pt one Unit × Pt one Unit)
    have := (rare_of (same one Unit) (c := c) (fun _ => le_rfl) (adds_finally (n := 0) fun _ => trivial)).1 pair 0 trivial
    have t : (rom _).Pr (pure True) ≤ (loose Unit).forks (rom _) pair + collision _ (oracle (same one Unit)) (c.run pair ()) :=
      tabled_le₂ (tabled_rom _) fun g => by
        rw [fixed_collision, run_finally]
        simp only [pair, pure_bind, map_eq_bind_pure_comp, fixed_bind, show ∀ x, fixed g (oracle _ x) = _ from sim_oracle _ g,
          PMF.pure_bind, Function.comp, pure, fixed, Collides, ← mean_ind_true, mean_pure]
        refine le_trans (ind_mono fun _ => ?_) (ind_or_le ..)
        have : (0 : Fin 1 → Half) ≠ 1 := fun h => ne01 (congrFun h 0)
        simp [this]; exact (Classical.em _).symm
    simp only [Env.Pr, Env.law_pure, PMF.pure_apply, if_true, ENNReal.toReal_one] at t
    norm_num at this; linarith
  · refine (div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans_lt ?_
    norm_num [birthday, added, depth]
theorem small : Small := by
  have r : √(2 * 2 ^ 60 * 2 ^ 60) ≤ 3 * 2 ^ 59 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have c (n : ℕ) (h : n ≤ 664) : cubic (2 ^ 60) (2 ^ 60) (0 + n) < 1 / 2 ^ 72 := by
    have : (n : ℝ) ≤ 664 := by exact_mod_cast h
    refine (div_le_div_of_nonneg_right ((min_le_left ..).trans (?_ : _ ≤ (2 * (3 * 2 ^ 59) + (0 + 664) : ℝ) ^ 2 * (2 ^ 60 + (0 + 664))))
      (by positivity)).trans_lt (by norm_num)
    gcongr
  refine ⟨rfl, rfl, rfl, rfl, fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨by norm_num, by norm_num, by norm_num [birthday, added, depth], c _ (by decide)⟩
theorem inhabited' : Inhabited' := ⟨⟨one⟩, fun _ => ⟨inferInstance, inferInstance, ⟨.refl _⟩, fun _ _ =>
  ⟨fun _ => pure True, fun _ => ⟨trivial, trivial⟩⟩⟩⟩
end Vrf.Hash.Walk.Witness
