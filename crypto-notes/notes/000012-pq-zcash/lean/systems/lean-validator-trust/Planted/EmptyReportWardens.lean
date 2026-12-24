import Planted.Base
/-! Wardens with empty reports that FAIL Bounds. The program asks p, names h, sees the keys' words, asks q, picks files from both answers. -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator.PlantedCases
attribute [local irreducible] H vk lk press
theorem three {V U} (P : Play V U) {p q} {f : Ans → Ans → Out V} (t : P.t = .ask [] none fun _ => .ask p none fun a => .ask q none fun b => .done (f a b))
    (hp : p ≠ []) (hq : q ≠ []) (pq : q ≠ p) (ω : Tape 3) : (P.t.go (.ofFn ω) fun _ => none) = .done (f (ω 1) (ω 2)) ∧
    P.G ω 3 p = some (ω 1) ∧ P.G ω 3 q = some (ω 2) ∧ ∀ n, ¬ P.Marks ω n := by
  have l : List.ofFn ω = [ω 0, ω 1, ω 2] := by simp [List.ofFn_succ]
  refine ⟨by simp [t, l, Q.go, hp, hq, pq], by simp [Play.G, Play.pt, Play.next, t, l, Q.go, hp.symm],
    by simp [Play.G, Play.pt, Play.next, t, l, Q.go, hq.symm, pq.symm], ?_⟩
  rintro n ⟨j, b, e⟩
  interval_cases j <;> simp [Play.next, t, l, Q.go] at e
/-- What the planted program needs of W. -/
structure Rig (W : Warden) where
  (p q : Pt) (hp : p ≠ []) (hq : q ≠ []) (pq : q ≠ p) (h : Ans → Str) (fl : Ans → Ans → W.Files) (hh : ∀ a b, W.hm (fl a b) = h a) (mute : Mute W.1)
variable {W : Warden} (S : Rig W)
def Rig.Acc (bs : List Str) : Prop := ∀ a b r (g : Log), g S.p = some a → g S.q = some b → W.run c0 (S.fl a b) r g bs ≠ none
def Rig.X {U} (o : (Fin U → Str) → List Str × Claims) : World W U :=
  ⟨.ask S.p fun a => .out ⟨S.h a, fun Y => .ask S.q fun b => .out (c0, ⟨S.fl a b, S.hh a b⟩, fun _ => .out (o Y))⟩, 3, 2 ^ 20⟩
section
variable {U} (o : (Fin U → Str) → List Str × Claims) (n r) (k : Keys U) (σ) (ω : Tape 3)
theorem Rig.run : let P := pl (S.X o) n r k σ; (P.t.go (.ofFn ω) fun _ => none) = .done ⟨c0, S.fl (ω 1) (ω 2), (o (wrd n k)).1, (o (wrd n k)).2⟩ ∧
    P.G ω 3 S.p = some (ω 1) ∧ P.G ω 3 S.q = some (ω 2) ∧ ∀ n, ¬ P.Marks ω n :=
  three (f := fun a b => ⟨c0, S.fl a b, (o (wrd n k)).1, (o (wrd n k)).2⟩) _ rfl S.hp S.hq S.pq ω
theorem Rig.lost {E} (a : S.Acc (o (wrd n k)).1) (b : ∀ ch ∈ parse c0 (o (wrd n k)).1, (o (wrd n k)).2.Fits ∧ E c0 (o (wrd n k)).2 ch) :
    (pl (S.X o) n r k σ).Lost ω E := by
  obtain ⟨d, x, y, -⟩ := S.run o n r k σ ω
  obtain ⟨R, e⟩ := Option.ne_none_iff_exists'.mp (a _ _ r _ x y)
  exact ⟨_, R, ⟨d, e⟩, b⟩
theorem Rig.clean {E} (f : Fact (o (wrd n k)) E) : ¬ (pl (S.X o) n r k σ).Short ω := fun s =>
  let ⟨_, c, m, _, _, _, _, _, l, _⟩ := f; let ⟨d, _, _, x⟩ := S.run o n r k σ ω; no_pair m l (short_pub S.mute _ ω x d c s)
end
theorem broken_bite {o E} (f : Fact o E) (a : S.Acc o.1) (b : ∀ ch ∈ parse c0 o.1, o.2.Fits ∧ (ch.Sup c0 o.2.notes ∨ ch.Dbl c0 o.2.notes ∨ o.2.Dev c0 ch)) :
    ¬ Bounds W := fun h => by
  let X : World W 0 := S.X fun _ => o
  have := (h 0 X (Nat.two_pow_pos 20)).1.2.1
  have s1 : X.short 0 = 0 := pr_zero X 0 fun r k σ ω => S.clean (fun _ => o) 0 r k σ ω f
  have s2 : X.wide 0 false = 0 := avg_eq X 0 fun r k σ ω τ => if_neg fun x => S.clean (fun _ => o) 0 r k σ ω f (wide_short S.mute _ ω τ _ x)
  have d : X.pr 0 Play.Broken = 1 := pr_one X 0 fun r k σ ω => S.lost (fun _ => o) 0 r k σ ω a b
  rw [d, s1, s2, show (X.T : ℝ) = (3 : ℕ) from rfl, show (X.N : ℝ) = (2 ^ 20 : ℕ) from rfl] at this
  norm_num at this
/-- No proof test; no name test; no test of the plan's cap. -/
theorem inflate (f : Fact oA EA) (a : S.Acc oA.1) : ¬ Bounds W := broken_bite S f a fun ch c => by
  obtain ⟨_, c', m, -, -, u, -, i, -, -, l, b, e⟩ := f
  cases Option.mem_unique c c'
  refine ⟨⟨i, nofun, nofun, nofun⟩, .inl ⟨List.nodup_singleton _, List.forall_mem_singleton.mpr ⟨1, l, b, fun f _ _ => ?_⟩, u.trans_lt (show (10 : ℤ) < (100 + 0 : ℕ) by decide)⟩⟩
  by_cases n : f = 0
  · exact n ▸ e
  · rw [file_nil m n]; nofun
theorem twice (f : Fact oB EB) (a : S.Acc oB.1) : ¬ Bounds W := broken_bite S f a fun ch c => by
  obtain ⟨_, c', -, -, -, -, -, i, -, k, k', n, x, y, u, v⟩ := f
  cases Option.mem_unique c c'
  exact ⟨⟨i, nofun, nofun, nofun⟩, .inr (.inl (.inl ⟨_, .head _, k, k', 0, 0, fun e => n (congrArg Prod.fst e), ⟨x, 0, by decide, .inl u⟩, y, 0, by decide, .inl v⟩))⟩
theorem overcap (f : Fact oD ED) (a : S.Acc oD.1) : ¬ Bounds W := broken_bite S f a fun ch c => by
  obtain ⟨_, c', -, -, -, -, -, i, -, z, m, u, v⟩ := f
  cases Option.mem_unique c c'
  exact ⟨⟨i, nofun, List.forall_mem_singleton.mpr (by unfold Plan.Fits; decide), nofun⟩, .inr (.inr (.inr ⟨z, m, .inr (.inr
    ⟨qD, .head _, 0, u, fun x => absurd (v ▸ (x.2.2.2.2.1 rfl).1) (show ¬ 1 ≤ 0 by decide)⟩)⟩))⟩
def kp (Y : Str) : Place := .key Y (zero 64)
theorem wrd_len {U} (n) (k : Keys U) (u) : (wrd n k u).length = 48 := by
  unfold wrd; split
  · have : ∀ z x, (aes z x).length = 16 := aes_len
    unfold vk; simp [this, List.range_succ]
  · simp [(k u).2.2.2]
/-- A note leaves an account of pads (U = 0), or of a key never pressed (U = 1). The listed facts may fail for 1/32 of the words. -/
theorem theft_bite {U} (u : U ≤ 1) (x : (Fin U → Str) → Place) (hx : ∀ Y, x Y = .pad ∨ ∃ u, x Y = kp (Y u)) (a : ∀ Y, S.Acc (oC (x Y)).1)
    (X) (e : X = S.X fun Y => oC (x Y)) (p : ∀ n, X.pr n (fun P _ => ¬ Fact (oC (x P.Y)) (EC (x P.Y))) ≤ 1 / 32) : ¬ Bounds W := fun h => by
  have t : ∀ n, 31 / 32 ≤ X.thf n ∧ X.thf n ≤ 1 := fun n => by
    refine ⟨?_, (pr_le X n fun _ _ _ _ _ => trivial).trans (pr_one X n (E := fun _ _ => True) fun _ _ _ _ => trivial).le⟩
    have : (1 : ℝ) ≤ X.avg n fun P ω _ => (if P.Thf ω then 1 else 0) + if ¬ Fact (oC (x P.Y)) (EC (x P.Y)) then 1 else 0 :=
      (avg_const X n 1).ge.trans (avg_le X n fun r k σ ω _ => by
        subst e
        by_cases f : Fact (oC (x (wrd n k))) (EC (x (wrd n k)))
        · have : (pl (S.X fun Y => oC (x Y)) n r k σ).Thf ω := S.lost (fun Y => oC (x Y)) n r k σ ω (a _) fun ch c => by
            obtain ⟨_, c', -, -, -, -, -, i, -, z, m, l, v⟩ := f
            cases Option.mem_unique c c'
            refine ⟨⟨i, nofun, nofun, List.forall_mem_singleton.mpr ⟨show 1 ≤ 16 by decide, rfl, rfl, fun p _ => ?_⟩⟩, acct _, .head _, _, .head _, rfl,
              z, m, 0, ⟨l, 0, by decide, .inl v⟩, [], Nat.one_pos, fun p _ => .inr ?_⟩
            · simp only [Acct.node, acct]
              rcases hx (wrd n k) with y | ⟨u, y⟩ <;> rw [y] <;> split <;> simp [Place.leaf, kp]
              all_goals simp [wrd_len, zero]
            · simp only [acct]
              split
              · exact (hx _).imp_right fun ⟨u, e⟩ => ⟨_, _, e, u, rfl, fun m i => ((S.run (fun Y => oC (x Y)) n r k σ ω).2.2.2 m i).elim⟩
              · exact .inl rfl
          rw [if_pos this]; split <;> norm_num
        · rw [if_pos (show ¬ Fact (oC (x (pl (S.X fun Y => oC (x Y)) n r k σ).Y)) (EC (x (pl (S.X fun Y => oC (x Y)) n r k σ).Y)) from f)]; split <;> norm_num)
    have s : (X.avg n fun P ω _ => (if P.Thf ω then 1 else 0) + if ¬ Fact (oC (x P.Y)) (EC (x P.Y)) then 1 else 0) =
        X.thf n + X.pr n fun P _ => ¬ Fact (oC (x P.Y)) (EC (x P.Y)) := by
      simp only [World.thf, World.pr, World.avg, mean, ← add_div, ← sum_add_distrib]; congr!
    linarith [p n]
  have q : ∀ r k σ ω, (pl X 6 r k σ).Short (T := X.T) ω → ¬ Fact (oC (x (pl X 6 r k σ).Y)) (EC (x (pl X 6 r k σ).Y)) := fun r k σ ω s f => by
    subst e; exact S.clean (fun Y => oC (x Y)) 6 r k σ ω f s
  have s1 : X.short 6 ≤ 1 / 32 := (pr_le X 6 q).trans (p 6)
  have s2 : X.wide 6 true ≤ 1 / 32 := (avg_le X 6 fun r k σ ω τ => @ind_le _ _ _ (propDecidable _) fun a => q r k σ ω (wide_short S.mute _ ω τ _ a)).trans (p 6)
  have := ((h U X (e ▸ Nat.two_pow_pos 20)).2.2 1 (by subst e; exact ⟨0, by split <;> simp, fun _ => trivial⟩)).1
  have z : X.pr 3 Play.Shade = 0 := pr_zero X 3 fun r k σ ω ⟨_, _, m, _⟩ => by subst e; exact (S.run (fun Y => oC (x Y)) 3 r k σ ω).2.2.2 _ m
  have T : (X.T : ℝ) = 3 := by subst e; exact Nat.cast_ofNat
  have N : (X.N : ℝ) = 2 ^ 20 := by subst e; exact (Nat.cast_pow 2 20).trans (by norm_num)
  have g : ∀ i j, |X.thf i - X.thf j| ≤ 1 / 32 := fun i j => abs_le.mpr ⟨by linarith [(t i).1, (t j).2], by linarith [(t i).2, (t j).1]⟩
  rw [World.gaps, z, T, N] at this
  have u : (U : ℝ) ≤ 1 := by exact_mod_cast u
  have : (3 + (U : ℝ) + 1) ^ 2 ≤ 25 := by nlinarith [(Nat.cast_nonneg U : (0 : ℝ) ≤ U)]
  push_cast at *
  linarith [g 1 2, g 3 4, g 5 6, (t 0).1]
theorem pad_fails (f : Fact (oC .pad) (EC .pad)) (a : S.Acc (oC .pad).1) : ¬ Bounds W :=
  theft_bite S (U := 0) (by decide) (fun _ => .pad) (fun _ => .inl rfl) (fun _ => a) _ rfl fun _ => (pr_zero _ _ fun _ _ _ _ n => n f).le.trans (by norm_num)
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.inflate
#print axioms ByteValidator.PlantedCases.twice
#print axioms ByteValidator.PlantedCases.overcap
#print axioms ByteValidator.PlantedCases.theft_bite
