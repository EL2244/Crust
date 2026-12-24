import CommitFirst.DecoderCalls
import Mathlib.Analysis.Complex.ExponentialBounds
/-! The search for a nonce: what it finds, that the bytes of a proof hold 32 · 2^g nonces in every round, and the chance that these all fail. -/
set_option autoImplicit false
namespace CommitFirst.ByteVerifier.StepBounds
open SampledLists UniformProbability
open TerminalVerifier (D4)
section
variable {G : In → Out} {z : ℕ → In} {g : ℕ} {k : ℕ × Out → OP (Option Rec)}
/-- ν is the least nonce from i on that passes -/
def Least (G : In → Out) (z : ℕ → In) (g i ν : ℕ) : Prop := i ≤ ν ∧ low g (G (z ν)).e.c = true ∧ ∀ j, i ≤ j → j < ν → ¬ low g (G (z j)).e.c = true
theorem seek_least {ν} : ∀ n i, Least G z g i ν → ν < i + n → (seek z g n i k).run G = (k (ν, G (z ν))).run G
  | 0, _, h, l => by have := h.1; omega
  | n + 1, i, h, l => by
    simp only [seek, OP.run]
    rcases h.1.eq_or_lt with rfl | e
    · rw [if_pos h.2.1]
    · rw [if_neg (h.2.2 i le_rfl e)]; exact seek_least n _ ⟨e, h.2.1, fun j a => h.2.2 j (by omega)⟩ (by omega)
theorem seek_some {r} : ∀ n i, (seek z g n i k).run G = some r → ∃ ν < i + n, Least G z g i ν
  | 0, _, h => by cases h
  | n + 1, i, h => by
    simp only [seek, OP.run] at h; split at h
    · exact ⟨i, by omega, le_rfl, ‹_›, by omega⟩
    · obtain ⟨ν, l, a, b, c⟩ := seek_some n _ h
      exact ⟨ν, by omega, by omega, b, fun j u v => if e : j = i then by rwa [e] else c j (by omega) v⟩
/-- What a search from 0 finds is found among the 2^e nonces that share its upper bits. -/
theorem seek_window {r n} (e) (h : (seek z g n 0 k).run G = some r) : ∃ ν < n, (seek z g (2 ^ e) ((ν >>> e) <<< e) k).run G = some r := by
  obtain ⟨ν, l, u⟩ := seek_some n 0 h
  have a := Nat.div_add_mod ν (2 ^ e); have b := Nat.mod_lt ν (Nat.two_pow_pos e)
  refine ⟨ν, by omega, ?_⟩
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm, seek_least _ _ ⟨by omega, u.2.1, fun j _ => u.2.2 j (Nat.zero_le _)⟩ (by omega), ← seek_least n 0 u l, h]
end
theorem nonce_fits {nb g ν} (a : g ≤ 27) (b : nb = 4 ∨ nb = nby g ∧ nb ≠ 0) (l : ν < 32 <<< g) : ν >>> unsent nb g < 256 ^ nb := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), show 256 = 2 ^ 8 from rfl, ← pow_mul, ← pow_add]
  rw [Nat.shiftLeft_eq, show 32 = 2 ^ 5 from rfl, ← pow_add] at l
  refine l.trans_le (Nat.pow_le_pow_right two_pos ?_)
  unfold unsent nby at *; split_ifs at * <;> omega
/-- A round that ends within 32 · 2^g nonces ends in the same way in the decoder's window, for some value c of the nb bytes that are sent. -/
theorem go_window {s : Sh} {G d i m k r nb} (a : s.rounds[i]!.g ≤ 27) (b : nb = 4 ∨ nb = nby s.rounds[i]!.g ∧ nb ≠ 0) : let g := s.rounds[i]!.g
    (go s d i m 0 (32 <<< g) k).run G = some r → ∃ c < 256 ^ nb, (go s d i m (c <<< unsent nb g) (2 ^ unsent nb g) k).run G = some r := fun h =>
  have ⟨_, l, e⟩ := seek_window _ ((walk_run ..).symm.trans h); ⟨_, nonce_fits a b l, (walk_run ..).trans e⟩
theorem go1_window {s : Sh} {G d i m k r nb} (a : s.rounds1[i - 1]!.g ≤ 27) (b : nb = 4 ∨ nb = nby s.rounds1[i - 1]!.g ∧ nb ≠ 0) : let g := s.rounds1[i - 1]!.g
    (go1 s d i m 0 (32 <<< g) k).run G = some r → ∃ c < 256 ^ nb, (go1 s d i m (c <<< unsent nb g) (2 ^ unsent nb g) k).run G = some r := fun h =>
  have ⟨_, l, e⟩ := seek_window _ ((walk_run ..).symm.trans h); ⟨_, nonce_fits a b l, (walk_run ..).trans e⟩

attribute [local irreducible] Pr rk tg
/-- whatever was answered at squeezes and up to rank b, p gives none with chance at most ε -/
def Stops (b : ℕ) (p : OP (Option Rec)) (ε : ℚ) : Prop := ∀ (L : List In) (A : In → Out), (∀ z ∈ L, sqT z.t ∨ rk z.t ≤ b) →
  Pr (fun G : In → Out => p.run (fun z => if z ∈ L then A z else G z) = none) ≤ ε
variable {b : ℕ} {ε : ℚ}
theorem Stops.mono {p b' ε'} (h : Stops b p ε) (x : b' ≤ b) (y : ε ≤ ε') : Stops b' p ε' :=
  fun L A u => (h L A fun z m => (u z m).imp_right (·.trans x)).trans y
theorem ask_new {z : In} {k : Out → OP (Option Rec)} {L : List In} (A) (m : z ∉ L) : Pr (fun G : In → Out => (OP.ask z k).run (fun y => if y ∈ L then A y else G y) = none) =
    Ex fun o => Pr fun G : In → Out => (k o).run (fun y => if y ∈ z :: L then Function.update A z o y else G y) = none := by
  rw [← Pr_1 (B := Unit), key z]
  refine congrArg _ (funext fun o => (Pr_1 fun G : In → Out => (OP.ask z k).run (fun y => if y ∈ L then A y else Function.update G z o y) = none).trans (congrArg _ (funext fun G => ?_)))
  rw [OP.run, show (fun y => if y ∈ L then A y else Function.update G z o y) = fun y => if y ∈ z :: L then Function.update A z o y else G y from
    funext fun y => by by_cases e : y = z <;> simp [e, m]]
  simp [m]
theorem Stops.ask {z k} (e : 0 ≤ ε) (u : sqT z.t ∨ rk z.t ≤ b) (h : ∀ o, Stops b (k o) ε) : Stops b (.ask z k) ε := fun L A v => by
  by_cases m : z ∈ L
  · simp only [OP.run, if_pos m]; exact h _ L A v
  · rw [ask_new A m]; exact (Ex_mono fun o => h o _ _ (List.forall_mem_cons.2 ⟨u, v⟩)).trans (Ex_const_le e)
theorem Stops.old {α} {f : α → OP (Option Rec)} (e : 0 ≤ ε) (h : ∀ a, Stops b (f a) ε) : ∀ {p : OP α}, Old 0 p → Stops b (p.bind f) ε
  | .ret _, _ => h _
  | .ask .., u => .ask e (.inr (u.1.2.trans (Nat.zero_le _))) fun o => Stops.old e h (u.2 o)
theorem Stops.walk {k} (e : 0 ≤ ε) (h : ∀ o, Stops b (k o) ε) : ∀ l o, (∀ x ∈ l, rk x.1 ≤ b) → Stops b (walk k l o) ε
  | [], _, _ => h _
  | _ :: l, _, u => .ask e (.inr (u _ (.head _))) fun o => Stops.walk e h l o fun x m => u x (.tail _ m)
theorem Stops.sqz {k st} (e : 0 ≤ ε) (h : ∀ q, Stops b (k q) ε) : ∀ l a, (∀ x ∈ l, sqT x) → Stops b (sqz st k l a) ε
  | [], _, _ => h _
  | _ :: l, _, u => .ask e (.inl (u _ (.head _))) fun _ => Stops.sqz e h l _ fun x m => u x (.tail _ m)
theorem low_miss {g} (a : g ≤ 64) : Pr (fun o : Out => ¬ low g o.e.c) ≤ 1 - 1 / 2 ^ g := by
  have := try_pr (lane := 0) (r := { w := 0, g }) ⟨.inl rfl, Nat.zero_le _, a⟩ 0 (p := fun _ => True) (Pr_false fun _ n => n trivial).le
  simp only [and_true, sub_zero] at this
  rwa [Pr_1 fun o : Out => ¬ low g o.e.c] at this
theorem Stops.seek {z g k M} (e : 0 ≤ ε) (a : g ≤ 64) (hz : ∀ i < M, ¬ sqT (z i).t ∧ rk (z i).t = b + i + 1) (h : ∀ x, Stops (b + M) (k x) ε) :
    ∀ n i, i + n ≤ M → Stops (b + i) (seek z g n i k) (ε + (1 - 1 / 2 ^ g) ^ n)
  | 0, _, _ => fun _ _ _ => (Pr_le_one _).trans (by simpa)
  | n + 1, i, l => fun L A v => by
    classical
    have y := hz i (by omega); have r0 := (Pr_nonneg _).trans (low_miss a)
    have w : ∀ x ∈ z i :: L, sqT x.t ∨ rk x.t ≤ b + (i + 1) := List.forall_mem_cons.2 ⟨.inr y.2.le, fun z m => (v z m).imp_right fun c => c.trans (Nat.le_succ _)⟩
    rw [ByteVerifier.seek, ask_new A fun m => (v _ m).elim y.1 (by omega)]
    refine (Ex_mono (g := fun o => ε + (1 - 1 / 2 ^ g) ^ n * if ¬ low g o.e.c then 1 else 0) fun o => ?_).trans ?_
    · by_cases c : low g o.e.c
      · simpa [c] using (h _).mono (by omega) le_rfl _ _ w
      · simpa [c] using Stops.seek e a hz h n (i + 1) (by omega) _ _ w
    · have := low_miss a
      rw [Pr_eq_Ex] at this; rw [Ex_add, Ex_mul, pow_succ]; gcongr
      exacts [Ex_const_le e, by convert this]
theorem tail (g : ℕ) : (1 - 1 / 2 ^ g : ℚ) ^ (32 <<< g) ≤ 1 / 2 ^ 46 := by
  have a : (1 - 1 / 2 ^ g : ℝ) ≤ Real.exp (-(1 / 2 ^ g)) := Real.one_sub_le_exp_neg _
  have b := pow_le_pow_left₀ (sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))) a (32 <<< g)
  have c : (2 : ℝ) ^ 46 ≤ Real.exp 32 := by
    rw [show (32 : ℝ) = (32 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 32)
  rw [← Real.exp_nat_mul, show ((32 <<< g : ℕ) : ℝ) * -(1 / 2 ^ g) = -32 by rw [Nat.shiftLeft_eq]; push_cast; field_simp, Real.exp_neg, ← one_div] at b
  have := b.trans (one_div_le_one_div_of_le (by positivity) c)
  exact (Rat.cast_le (K := ℝ)).1 (by simpa using this)
/-- a round that begins at step a -/
theorem Stops.round {lane a m st} {r : Rs} {k : ℕ × Out → List Out → OP (Option Rec)} (e : 0 ≤ ε) (ok : r.ok) (g : r.g ≤ 27) (l : a + r.k ≤ 4096)
    (h : ∀ x q, Stops (2 * (a + r.k) * 2 ^ 32) (k x q) ε) : let B := r.blks lane a m 0; let y := B.getLast!
    Stops (2 * a * 2 ^ 32) (ByteVerifier.walk (fun o => ByteVerifier.seek (fun n => ⟨y.1 + n.toUInt64, o.d, y.2.1, y.2.2⟩) r.g (32 <<< r.g) 0
      fun x => ByteVerifier.sqz x.2.d (k x) (r.tags lane (a + r.k)) []) B.dropLast ⟨st, {}⟩) (ε + 1 / 2 ^ 46) := by
  intro B y
  obtain ⟨j, hj⟩ : ∃ j, r.k = j + 1 := ⟨r.k - 1, by have := k_pos r; omega⟩
  have t : y.1 = tg lane 1 (a + j) 0 1 := by
    simp only [y, B, Rs.blks, hj, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.range_succ, List.map_append, List.map_singleton, List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some, if_true]
    congr <;> omega
  have n : 32 <<< r.g ≤ 2 ^ 32 := by rw [Nat.shiftLeft_eq, show 32 * _ = 2 ^ (5 + r.g) by rw [pow_add]; rfl]; exact Nat.pow_le_pow_right two_pos (by omega)
  refine Stops.mono (b := (2 * (a + j) + 1) * 2 ^ 32 + 0) (.walk (by positivity) (fun o => (Stops.seek (M := 2 ^ 32) e ok.2.2 (fun i u => ?_) (fun x => .sqz e (fun q => (h x q).mono (by omega) le_rfl) _ _ fun x y => ?_) _ 0 (by omega)).mono
    le_rfl (add_le_add_right (tail _) _)) _ _ ?_) (by omega) le_rfl
  · rw [show y.1 + i.toUInt64 = tg lane 1 (a + j) i 1 by rw [t, ← UInt64.toNat_inj, UInt64.toNat_add, tg_nat, tg_nat, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega]
    simp only [tg_sq, rk_tg, if_true]; omega
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 y; exact tag_sq ok _ _
  · simp only [B, Rs.blks, hj, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.range_succ (n := 2 * j + 1), List.map_append, List.map_singleton, List.dropLast_concat, List.forall_mem_map, List.mem_range, rk_tg, if_true]
    intro h u; rw [if_neg (by omega)]; omega
/-- The rounds l in turn: cm chooses the message of round i, and step plays it. -/
def play (step : DS → ℕ → Ln → DM DS) (cm : ℕ → DS → OP Ln) (fin : DS → Rec) : List ℕ → DS → OP (Option Rec)
  | [], d => .ret (some (fin d))
  | i :: l, d => (cm i d).bind fun m => step d i m (play step cm fin l)
theorem play_stops {step cm fin} {R : List Rs} (o : ℕ) (c : ∀ i d, Old 0 (cm i d))
    (h : ∀ i < R.length, ∀ d m k ε, 0 ≤ ε → (∀ x, Stops (2 * (((R.take i).map (·.k)).sum + R[i]!.k) * 2 ^ 32) (k x) ε) → Stops (2 * ((R.take i).map (·.k)).sum * 2 ^ 32) (step d (i + o) m k) (ε + 1 / 2 ^ 46)) :
    ∀ n i d, i + n ≤ R.length → Stops (2 * ((R.take i).map (·.k)).sum * 2 ^ 32) (play step cm fin (List.range' (i + o) n) d) (n / 2 ^ 46)
  | 0, _, _, _ => fun _ _ _ => (Pr_false nofun).le.trans (by simp)
  | n + 1, i, d, l => .old (by positivity) (fun m => (h i (by omega) d m _ (n / 2 ^ 46) (by positivity) fun x => by
      have := play_stops (fin := fin) o c h n (i + 1) x (by omega)
      rwa [Nat.add_right_comm, List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← getElem!_pos R i (by omega)] at this).mono
      le_rfl (le_of_eq (by push_cast; ring))) (c _ d)
theorem take_le {R : List Rs} {i} (l : i < R.length) : ((R.take i).map (·.k)).sum + R[i]!.k ≤ (R.map (·.k)).sum := by
  have := List.sum_take_add_sum_drop (R.map (·.k)) (i + 1)
  rw [List.sum_take_succ _ _ (by simpa), List.getElem_map, ← List.map_take] at this; rw [getElem!_pos R i l]; omega
/-- the rounds fit the tags and grind at most 27 bits -/
def Fit (R : List Rs) : Prop := (R.map (·.k)).sum ≤ 4096 ∧ ∀ r ∈ R, r.ok ∧ r.g ≤ 27
/-- A prover plays every round with the decoder's search over 32 · 2^g nonces. Its messages come from any programs cm that call outside the chain.
For a uniform function, some search runs out with chance at most 2^-46 a round. -/
theorem search_rounds (s : Sh) {cm} (c : ∀ i d, Old 0 (cm i d)) (fin d) :
    (Fit s.rounds → Pr (fun G => (play (fun d i m => go s d i m 0 (32 <<< s.rounds[i]!.g)) cm fin (List.range' 0 s.rounds.length) d).run G = none) ≤ s.rounds.length / 2 ^ 46) ∧
    (Fit s.rounds1 → Pr (fun G => (play (fun d i m => go1 s d i m 0 (32 <<< s.rounds1[i - 1]!.g)) cm fin (List.range' 1 s.rounds1.length) d).run G = none) ≤ s.rounds1.length / 2 ^ 46) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · simpa using play_stops (R := s.rounds) (fin := fin) (step := fun d i m => go s d i m 0 (32 <<< s.rounds[i]!.g)) 0 c (fun i l d m k ε e h =>
      have u := f.2 _ (getElem!_pos s.rounds i l ▸ List.getElem_mem l); Stops.round e u.1 u.2 ((take_le l).trans f.1) fun _ _ => h _) _ 0 d (by omega) [] default nofun
  · simpa using play_stops (R := s.rounds1) (fin := fin) (step := fun d i m => go1 s d i m 0 (32 <<< s.rounds1[i - 1]!.g)) 1 c (fun i l d m k ε e h =>
      have u := f.2 _ (getElem!_pos s.rounds1 i l ▸ List.getElem_mem l); Stops.round e u.1 u.2 ((take_le l).trans f.1) fun _ _ => h _) _ 0 d (by omega) [] default nofun
instance : DecidablePred Fit := fun _ => by unfold Fit Rs.ok; infer_instance
/-- At the four shapes, some search of a proof runs out with chance at most 2^-39. -/
theorem search_shapes {cm} (c : ∀ i d, Old 0 (cm i d)) (fin d) :
    (∀ s ∈ [fFast, fMid, fShort], Pr (fun G => (play (fun d i m => go s d i m 0 (32 <<< s.rounds[i]!.g)) cm fin (List.range' 0 s.rounds.length) d).run G = none) ≤ 1 / 2 ^ 39) ∧
    let s := { oOneTree with J2 := 1, mt2 := 1, pE := 364 }
    Pr (fun G => (play (fun d i m => go1 s d i m 0 (32 <<< s.rounds1[i - 1]!.g)) cm fin (List.range' 1 s.rounds1.length) d).run G = none) ≤ 1 / 2 ^ 39 := by
  have a : ∀ s ∈ [fFast, fMid, fShort], Fit s.rounds ∧ (s.rounds.length : ℚ) / 2 ^ 46 ≤ 1 / 2 ^ 39 := by decide +kernel
  exact ⟨fun s m => ((search_rounds s c fin d).1 (a s m).1).trans (a s m).2, ((search_rounds _ c fin d).2 (by decide +kernel)).trans (by decide +kernel)⟩
#print axioms seek_least
#print axioms go_window
#print axioms go1_window
#print axioms search_rounds
#print axioms search_shapes
end CommitFirst.ByteVerifier.StepBounds
