import Garbling.Separation.OneWay
import Garbling.Separation.Privacy
import Garbling.Separation.Rare

/-! # One adversary wins one game on very few tables (Lemma 7.4, before the union bound) -/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical Filter

variable {α J : Type} {F : Format} {mode : Mode} {m n h w b : ℕ} {γ γ' : Table → ℝ}

/-- What we use about the probability of winning a game that rests on facts of total length `m`. -/
structure Winning (F : Format) (m : ℕ) (γ : Table → ℝ) : Prop where
  insensitive : Insensitive F m γ
  dependsOn : DependsOn γ (queriesUpTo m)

theorem RandomLocal.winning {B : Table → Law α} (h : RandomLocal F B m) (test : α → Prop) :
    Winning F m fun H => (B H).pr test := by
  refine ⟨h.insensitive test, fun H H' agree => ?_⟩
  obtain ⟨_, μ, f, hf, eq⟩ := h
  simp only [eq]
  rw [μ.map_congr_support fun i hi => (hf i hi).dependsOn agree]

namespace Winning

theorem mono (h : Winning F m γ) (le : m ≤ n) : Winning F n γ :=
  ⟨h.1.mono le, h.2.mono fun _ mem => mem_queriesUpTo.2 ((mem_queriesUpTo.1 mem).trans le)⟩

theorem average (μ : Law J) {γ : J → Table → ℝ} (h : ∀ i, Winning F m (γ i)) : Winning F m fun H => μ.ex (γ · H) :=
  ⟨.average μ fun i _ => (h i).1, fun _ _ agree => μ.ex_congr fun i => (h i).2 agree⟩

theorem bind {f : Table → α} (hf : Local F f m) {γ : α → Table → ℝ} (h : ∀ a, Winning F n (γ a)) :
    Winning F (m + n) fun H => γ (f H) H :=
  ⟨.bind hf fun a => (h a).1, fun H _ agree =>
    (congrArg (γ · H) ((hf.mono le_self_add).dependsOn agree)).trans (((h _).mono le_add_self).2 agree)⟩

theorem add (h : Winning F m γ) (h' : Winning F m γ') : Winning F m fun H => γ H + γ' H := by
  refine ⟨⟨fun H => add_nonneg (h.1.nonneg H) (h'.1.nonneg H), fun H _ ν H' ε spread => ?_⟩,
    fun _ _ agree => congrArg₂ (· + ·) (h.2 agree) (h'.2 agree)⟩
  refine le_trans ?_ ((add_le_add (h.1.loss H ν H' ε spread) (h'.1.loss H ν H' ε spread)).trans (mul_add _ _ _).ge)
  rw [← Law.ex_add]
  exact ν.ex_mono fun i => max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (by linarith [le_max_right 0 (γ H - γ (H' i)), le_max_right 0 (γ' H - γ' (H' i))])

/-- A bound on the mean that holds given any few facts holds, a little weakened, on all but very few tables. -/
theorem rare (h : Winning F m γ) (pos : 0 < w)
    (bound : ∀ᶠ N in atTop, Dominated F (tableOn mode (queriesUpTo N)) (2 * w * b * m) γ fun _ => 1 + 1 / (4 * w)) :
    Rare mode (fun H => 1 + 1 / w ≤ γ H) (1 / 2 ^ b) := by
  obtain ⟨N, bound, long⟩ := (bound.and (eventually_ge_atTop m)).exists
  exact rare_of_dependsOn (fun _ _ agree => congrArg _ ((h.mono long).2 agree)) (bound.concentration pos h.1)

end Winning

/-- Two experiments are hard to tell apart if no test is likely both to accept the first and to reject the second. -/
theorem rare_distinguishing {μ ν : Table → Law α} (pos : 0 < w) (hμ : ∀ test, Winning F m fun H => (μ H).pr test)
    (hν : ∀ test, Winning F m fun H => (ν H).pr test)
    (bound : ∀ test : α → Prop, ∀ᶠ N in atTop, Dominated F (tableOn mode (queriesUpTo N)) (2 * w * b * m)
      (fun H => (μ H).pr test + (ν H).pr (¬test ·)) fun _ => 1 + 1 / (4 * w)) (test : α → Prop) :
    Rare mode (fun H => 1 / w ≤ |(μ H).pr test - (ν H).pr test|) (1 / 2 ^ b + 1 / 2 ^ b) := by
  have one (test : α → Prop) := ((hμ test).add (hν (¬test ·))).rare pos (bound test)
  refine ((one test).or (one (¬test ·))).mono (fun H far => ?_) le_rfl
  simp only [Law.pr_not]
  exact (le_abs.1 far).imp (fun _ => by linarith) fun _ => by linarith

variable {L : Language lengths} {ι : Shape} {D : Table → List Bool → Law (List Bool)}

/-! ## The games of Definition 7.1, in terms of the table -/

theorem challenge_oracle (H : Table) (r C x) :
    challenge (oracle F H) ι C x (seedLabels (oracle F H) ι r) = challenge H ι C x (seedLabels H ι r) := by
  have : seedLabels (oracle F H) ι r = seedLabels H ι r := funext fun i => by simp [seedLabels, derive]
  simp only [challenge, this, oracle_garble]

theorem pr_enc (H : Table) (C x) (test) : ((law fun r => enc (ofTable L H) ι r C x).bind (D H)).pr test =
    real (ι := ι) (fun c H => D H (flat c)) test (tagged false C) x H := by
  simp only [enc_implementation, challenge_oracle]; rfl

theorem pr_simulated (H : Table) (y) (test) : ((simulated lengths (ofTable L H) ι y).bind (D H)).pr test =
    real (ι := ι) (fun c H => D H (flat c)) test (tagged true y) default H :=
  Law.ex_congr (unif (Word ι.κ)) fun r => congrArg (fun c => (D H c).pr test)
    ((implementation_sim ι y r).trans (congrArg flat (challenge_oracle H r _ _)))

theorem output_constant (H : Table) (y : Word ι.outputs) : output (ι := ι) (tagged true y) default (format L) H = y :=
  run_format_constant _ ι y _

theorem local_output (short : 18 * (wrap ι).u ≤ h) (C : Code ι) (x) : Local F (output C x F) h :=
  (local_run (F.cost _ _ _)).mono (by have := (wrap ι).size_le_u; omega)

theorem winning_real {B : Challenge ι → Table → Law α} (short : 18 * (wrap ι).u ≤ h)
    (cheap : ∀ c, RandomLocal F (B c) h) (test C x) : Winning F (h + h) (real B test C x) :=
  .average _ fun r => Winning.bind (f := fun H => challenge H ι C x (seedLabels H ι r))
    (by simpa only [run_encode, challenge_oracle] using
      (local_run (F := F) (encode_cost ι r C x)).mono (n := h) (by omega))
    fun c => (cheap c).winning test

theorem ideal_not {B : Challenge ι → Table → Law α} (test : α → Prop) (y) (H : Table) :
    ideal B (¬test ·) y H = 1 - ideal B test y H := by simp only [ideal, Law.pr_not, Law.ex_sub, Law.ex_const]

/-! ## The three games -/

/-- The security parameter is large enough for adversaries of cost `h`, advantage `1 / w`, and all but `2 ^ (-b)` of the
tables. -/
def LargeEnough (κ h w b : ℕ) : Prop := (6 * (2 * w * b * (3 * h)) + 9 * h + 4 * h * h + 8) * (4 * w) ≤ 2 ^ κ

theorem LargeEnough.le {κ k : ℕ} (large : LargeEnough κ h w b) (pos : 0 < w)
    (le : k ≤ 6 * (2 * w * b * (3 * h)) + 9 * h + 4 * h * h + 8) : (k : ℝ) * (1 / 2 ^ κ) ≤ 1 / (4 * w) := by
  have : (0 : ℝ) < w := by exact_mod_cast pos
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ le).trans large

variable (cheap : ∀ c, RandomLocal (format L) (D · c) h) (pos : 0 < w)
include cheap pos

/-- The game of one-wayness. -/
theorem oneWayness_rare {κ : ℕ} (short : 2 * κ + 8 ≤ h) (large : LargeEnough κ h w b) :
    Rare mode (fun H => 1 / w ≤ (randomString κ).ex fun v =>
      (D H (ofTable L H (.f v))).pr fun v' => ofTable L H (.f v') = ofTable L H (.f v)) (1 / 2 ^ b) := by
  let check (y : Word κ) (v : List Bool) (H : Table) :=
    if hashOf H (toWord κ (.bits v)) = y then some (toWord κ (.bits v)) else none
  let B (y : Word κ) (H : Table) := (D H (List.ofFn y)).map (check y · H)
  have cheapB (y) : RandomLocal (format L) (B y) (h + h) := (cheap _).map fun v =>
    ((local_hashOf _).mono short).map fun y' => if y' = y then some (toWord κ (.bits v)) else none
  have wins : Winning (format L) (3 * h) fun H => ((unif _).ex fun v => (B (hashOf H v) H).pr (· ≠ none)) + 1 :=
    ((Winning.average _ fun v => Winning.bind ((local_hashOf v).mono short) fun y => (cheapB y).winning (· ≠ none)).mono
      (by omega)).add ⟨.const zero_le_one, fun _ _ _ => rfl⟩
  have f (H) (v : Word κ) : ofTable L H (.f (List.ofFn v)) = List.ofFn (hashOf H v) := by
    have (n) (e : n = κ) (r : Answer) : List.ofFn (toWord n r) = List.ofFn (toWord κ r) := by rw [e]
    rw [ofTable, implementation_f, oracle_hash]; exact this _ List.length_ofFn _
  refine (wins.rare pos ?_).mono (fun H big => ?_) le_rfl
  · filter_upwards [eventually_ge_atTop (κ + 4)] with N long
    refine ((inverts_dominated (fun v => ?_) cheapB fun y H v mem => ?_).add_const 1).trans (.of_le fun _ _ => ?_)
    · simp only [mem_queriesUpTo, Query.length, List.length_ofFn]; omega
    · obtain ⟨v', -, found⟩ := Law.mem_support_map.1 mem
      obtain ⟨ok, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 found
      exact ok
    · have := large.le pos (k := 2 * (2 * w * b * (3 * h)) + 2 * (h + h) + 3) (by omega)
      rw [mul_one_div] at this; push_cast at this ⊢; linarith
  · rw [add_comm, add_le_add_iff_right]
    refine big.trans (Law.ex_mono (unif (Word κ)) fun v => ?_)
    simp only [Law.ex_pure, f]
    refine Law.pr_mono (D H _) (E' := fun v' => check (hashOf H v) v' H ≠ none) fun v' same => ?_
    have length : v'.length = κ := by simpa [ofTable, implementation_f] using congrArg List.length same
    have read : List.ofFn (toWord κ (.bits v')) = v' :=
      List.ext_getElem (by rw [List.length_ofFn, length]) fun i _ h => by simp [toWord, h]
    rw [← read, f] at same
    simp [check, List.ofFn_injective same]

variable (short : 18 * (wrap ι).u ≤ h) (large : LargeEnough ι.κ h w b)
include short large

/-- The game of privacy. The real and the simulated pair are both as good as the game `G(y)`. -/
theorem privacy_rare (C x) : Rare mode (fun H => 1 / w ≤ distinguishing (D H) (law fun r => enc (ofTable L H) ι r C x)
    (simulated lengths (ofTable L H) ι ((L.circuit ι C x).run (ofTable L H)))) (1 / 2 ^ b + 1 / 2 ^ b) := by
  have cheapB (c : Challenge ι) := cheap (flat c)
  have out (H) : (L.circuit ι C x).run (ofTable L H) = output (ι := ι) (tagged false C) x (format L) H :=
    (run_format _ ι C x).symm
  simp only [out]
  refine rare_distinguishing (F := format L) (m := 3 * h) pos (fun test => ?_) (fun test => ?_) (fun test => ?_) _ <;>
    simp only [pr_enc, pr_simulated]
  · exact (winning_real short cheapB test (tagged false C) x).mono (by omega)
  · exact (Winning.bind (local_output short (tagged false C) x) fun y =>
      winning_real short cheapB test (tagged true y) default).mono (by omega)
  filter_upwards [eventually_ge_atTop (4 * (wrap ι).u)] with N long
  have mem (q : Query) (le : q.length ≤ 4 * (wrap ι).u) := mem_queriesUpTo.2 (le.trans long)
  refine ((real_dominated (tagged false C) x mem cheapB (local_output short (tagged false C) x) test).add
    (Dominated.cases (local_output short (tagged false C) x) fun y =>
      real_dominated (tagged true y) default mem cheapB (local_output short _ _) (¬test ·))).trans
        (.of_le fun H _ => ?_)
  have := large.le pos le_rfl
  simp only [output_constant, ideal_not]
  push_cast at this ⊢; linarith

/-- The game of blindness. A simulated pair and a uniform string are both as good as `G(y)` for a uniform `y`. -/
theorem blindness_rare : Rare .blind (fun H => 1 / w ≤ distinguishing (D H)
    ((unif _).bind (simulated lengths (ofTable L H) ι)) (randomString (lengths.pair ι))) (1 / 2 ^ b + 1 / 2 ^ b) := by
  have cheapB (c : Challenge ι) := cheap (flat c)
  have simulator (H test) : (((unif _).bind (simulated lengths (ofTable L H) ι)).bind (D H)).pr test =
      (unif _).ex fun y : Word ι.outputs => real (ι := ι) (fun c H => D H (flat c)) test (tagged true y) default H := by
    rw [Law.bind_bind, Law.pr_bind]; simp only [pr_simulated]
  have random (H test) : ((randomString (lengths.pair ι)).bind (D H)).pr test =
      (unif (Challenge ι)).ex fun c => (D H (flat c)).pr test := by
    rw [show randomString (lengths.pair ι) = law fun c : Challenge ι => flat c from law_flat.symm]; rfl
  refine rare_distinguishing (F := format L) (m := 3 * h) pos (fun test => ?_) (fun test => ?_) (fun test => ?_) _ <;>
    simp only [simulator, random]
  · exact (Winning.average _ fun y => winning_real short cheapB test (tagged true y) default).mono (by omega)
  · exact (Winning.average _ fun c => (cheapB c).winning test).mono (by omega)
  filter_upwards [eventually_ge_atTop (4 * (wrap ι).u)] with N long
  have mem (q : Query) (le : q.length ≤ 4 * (wrap ι).u) := mem_queriesUpTo.2 (le.trans long)
  refine ((Dominated.average (unif _) fun y =>
    real_dominated (tagged true y) default mem cheapB (local_output short _ _) test).add
    (uniform_dominated (B := fun c H => D H (flat c)) mem (¬test ·))).trans (.of_le fun H _ => ?_)
  have := large.le pos (k := 4 * (2 * w * b * (3 * h)) + 3 * h + 2 * h * h + 5) (by
    nlinarith [Nat.zero_le (2 * w * b * (3 * h))])
  simp only [output_constant, ideal_not, Law.ex_add, Law.ex_sub, Law.ex_const]
  push_cast at this ⊢; linarith

end Garbling.Separation
