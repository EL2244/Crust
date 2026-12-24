import PRFDepth.Constructions.Hashing
import PRFDepth.Constructions.Reductions
/-!
# GGM with Levin's hashing

The first call expands the key into a hash function and the root of a tree. The hash of the input chooses a leaf.
-/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Filter

section
variable {n M : ℕ} (b r : ℕ) (g : Str n → Str M)

/-- The leaf for `x`, when the first two blocks of `y` are the hash function and the root. -/
def hashedLeaf (y : Str M) (x : Str n) : Str n := walk g (hashPath b r (block n y 0) x) 0 r (block n y 1)

/-- The function with a given number of calls, on a tree of arity `2 ^ b`. -/
def levin : (calls : ℕ) → (key x : Str n) → Str n
  | 0, key => fun _ => key
  | r + 1, key => hashedLeaf b r g (g key)

/-- What a test gains in the two steps that rest on the generator: the expanded key is made uniform, and then the leaves. -/
def levinSteps (test : (Str n → Str n) → Bool) : ℝ :=
  (gap ((law g).iid Unit) ((unif _).iid Unit) fun y => test (hashedLeaf b r g (y ()))) +
    (unif (Str n)).ex fun key => gap (law fun seed x => walk g (hashPath b r key x) 0 r seed)
      (law fun (leaves : (Fin r → Fin (2 ^ b)) → Str n) x => leaves (nodeAt r (hashPath b r key x))) test

/-- After these steps, only a collision of the hash function can help the adversary. -/
theorem gap_levin_le (room : 2 * n ≤ M) (A : List (Str n) → Str n × Bool) (p : ℕ) :
    gap (law (levin b g (r + 1))) (unif _) (interact A · p []) ≤
      levinSteps b r g (interact A · p []) + p * (p * (1 / 2 ^ (r * b))) := by
  have hashing := gap_hashed_le (A := A) (p := p) (hashPath_universal n b r)
  have real := pr_unif_comp (law_apply (K := fun _ : Unit => Str n) ()) fun key =>
    interact A (hashedLeaf b r g (g key)) p [] = true
  have halves : (law fun y : Unit → Str M => (block n (y ()) 0, block n (y ()) 1)) = unif _ :=
    (law_comp (law_blocks room (fun i : Fin 2 => ((), i)) fun _ _ => congrArg Prod.snd) fun v => (v 0, v 1)).trans
      (law_bijective (finTwoArrowEquiv _).bijective)
  have uniform := (pr_unif_comp halves fun v =>
    interact A (fun x => walk g (hashPath b r v.1 x) 0 r v.2) p [] = true).trans (pr_unif_prod _)
  unfold levinSteps levin hashedLeaf at *
  simp only [gap, Law.iid, ← law_pi_eq_pi, ← unif_pi, pr_law, ex_law, card_leaves, Law.pr_bind, Law.ex_sub]
    at hashing uniform ⊢
  linarith

end

/-- GGM with Levin's hashing, with `r n` calls and the arity `2 ^ b n`. -/
abbrev hashedTree (m b r : ℕ → ℕ) : Construction m := .function fun n f => levin (b n) (f.at n) (r n)

variable {m b r : ℕ → ℕ}

/-! ## Cost -/

theorem hashedTree_within : (hashedTree m b r).Within r (fun _ => 1) fun n => n := by
  intro n key x
  show InRounds (r n) 1 _ fun f : Oracle m => levin (b n) (f.at n) (r n) key x
  cases r n with
  | zero => exact .const key
  | succ r =>
    exact (InRounds.call (R := fun p : Point => Str (m p.1)) (allowed := (·.1 ≤ n)) ⟨n, key⟩ le_rfl).bind fun y =>
      inRounds_walk (hashPath (b n) r (block n y 0) x) 0 r (block n y 1)

/-- The machine keeps the hash function and the present seed. -/
theorem hashedTree_runsInPolyTime (arity : PolyTime fun n => 2 ^ b n) (hr : PolyTime r) :
    (hashedTree m b r).RunsInPolyTime r := by
  have arity' : PTime enc fun x : Σ n, Str n × Str n => 2 ^ b x.1 := arity.call PTime.self.sigmaFst
  have hr' : PTime enc fun x : Σ n, Str n × Str n => r x.1 := hr.call PTime.self.sigmaFst
  refine Construction.runsInPolyTime_of_states (fun x => Str x.1 × Str x.1) (fun x => (x.2.1, x.2.1)) (fun _ s => [⟨_, s.2⟩])
    (fun x s round =>
      let y := (round.1.headD ⟨_, s.2⟩).2
      if round.2 = 0 then (block _ y 0, block _ y 1)
      else (s.1, block _ y (hashPath (b x.1) (r x.1 - 1) s.1 x.2.2 (round.2 - 1))))
    (fun _ s => ⟨_, s.2⟩) (fun ⟨n, key, x⟩ f => congrArg (Sigma.mk n) ?correct) hr ?_ ?_ ?_ ?_ ?_
  case correct =>
    dsimp only
    cases r n with
    | zero => rfl
    | succ r =>
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, levin, hashedLeaf, walk, ← List.range_eq_range']
      exact congrArg Prod.snd (List.foldl_hom (Prod.mk (block n (f ⟨n, key⟩) 0)) fun _ _ => rfl)
  all_goals dsimp only; ptime

/-! ## Security -/

variable {advice : ℕ → Tree} (hk : PTime advice fun k => k) (hm : PTime advice m) (arity : PTime advice fun k => 2 ^ b k)
  (hr : PTime advice r) (room : ∀ k, 2 ^ b k * k ≤ m k) (deep : Superlogarithmic fun n => (r n - 1) * b n) (c : ℕ)
include hk hm arity hr room deep

/-- The reduction for any game that it can play by making a random choice `z` and then running an adaptive adversary `A`. -/
theorem reducesWith_of_plays {G : Game m} [∀ n, Coded (G.Input n)] [∀ n, Coded (G.Output n)] {Z : G.World × ℕ → Type}
    [∀ a, Coded (Z a)] (ζ : ∀ a, Law (Z a)) (A : ∀ a, Z a → List (Str a.2) → Str a.2 × Bool)
    (plays : ∀ w n, G.advantage w.oracle n (w.adversary n) = (ζ (w, n)).ex fun z =>
      gap (law (levin (b n) (w.oracle.at n) (r n))) (unif _) (interact (A (w, n) z) · (n ^ c) []))
    (hA : OTime (ext (ext (fun a => advice a.2) Z) fun q => List (Str q.1.2)) (fun q => A q.1.1 q.1.2 q.2)
      fun q => q.1.1.1.both)
    (hζ : PSample (fun a => advice a.2) ζ) (hZ : Bounded (fun a => advice a.2) Z) : G.ReducesWith advice c := by
  replace hk := G.inWorlds hk
  replace hm := G.inWorlds hm
  replace arity := G.inWorlds arity
  replace hr := G.inWorlds hr
  have steps : Exploits (fun a => advice a.2) (fun a => (ζ a).ex fun z =>
      levinSteps (b a.2) (r a.2 - 1) (a.1.oracle.at a.2) (interact (A a z) · (a.2 ^ c) [])) (fun a => a.1) fun a => a.2 := by
    refine .ex (.add ?_ (.ex ?_)) hζ hZ
    · refine .table (N := fun _ => Unit) (A := fun q : Σ a, Z a => A q.1 q.2) ?_ ?_ ?_ (fun _ _ => ())
        (fun q => hashedLeaf (b q.1.2) (r q.1.2 - 1) (q.1.1.oracle.at q.1.2)) ?_ (by unfold hashedLeaf; ptime) ?_ ?_ <;> ptime
    · refine .tree _ _ (fun _ => room _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> ptime
  refine steps.reducesWith ((deep.negligible.poly_mul (PolyBounded.id.pow c)).poly_mul (PolyBounded.id.pow c)) ?_
  filter_upwards [superlogarithmic_iff.1 deep 1, eventually_ge_atTop 2] with n deep large w
  have ⟨calls, wide⟩ : r n - 1 ≠ 0 ∧ b n ≠ 0 := Nat.mul_ne_zero_iff.1 (by have := Nat.log_pos one_lt_two large; omega)
  have two : 2 * n ≤ m n := (Nat.mul_le_mul_right n (Nat.one_lt_two_pow wide)).trans (room n)
  have le := (ζ (w, n)).ex_mono fun z => gap_levin_le (b n) (r n - 1) (w.oracle.at n) two (A (w, n) z) (n ^ c)
  rwa [Nat.sub_add_cancel (by omega), ← plays, Law.ex_add, Law.ex_const] at le

/-- The reduction tosses the adversary's coins. -/
theorem hashedTree_isPRF : ((hashedTree m b r).prfGame (· ^ c)).ReducesWith advice c := by
  have := ((hashedTree m b r).prfGame (· ^ c)).inWorlds hk
  refine reducesWith_of_plays hk hm arity hr room deep c (fun a => unif (Str (a.2 ^ c)))
    (fun a coins ys => a.1.adversary a.2 (coins, ys)) (fun _ _ => rfl) (otime_adversary ?_ ?_) ?_ ?_ <;> ptime

/-- For a weak adversary, it draws the points. -/
theorem hashedTree_isWeakPRF : ((hashedTree m b r).weakPRFGame (· ^ c)).ReducesWith advice c := by
  have := ((hashedTree m b r).weakPRFGame (· ^ c)).inWorlds hk
  refine reducesWith_of_plays hk hm arity hr room deep c (fun a => unif (Fin (a.2 ^ c) → Str a.2))
    (fun a xs ys => (orZero xs ys.length, a.1.adversary a.2 fun i => (xs i, ys.getD i 0))) (fun w n => ?plays)
    (.pair (PTime.oTime ?_) (otime_adversary ?_ ?_)) ?_ ?_
  case plays =>
    have verdict (xs : Fin (n ^ c) → Str n) (F : Str n → Str n) :
        interact (fun ys => (orZero xs ys.length, w.adversary n fun i => (xs i, ys.getD i 0))) F (n ^ c) [] =
          w.adversary n fun i => (xs i, F (xs i)) := by
      rw [interact_of_fixed xs fun _ h => dite_eq_left h]
      simp
    simp only [gap, verdict, Law.ex_sub]
    exact congrArg₂ (· - ·) (Law.ex_comm _ (unif (Fin (n ^ c) → Str n)) _) (Law.ex_comm _ (unif (Fin (n ^ c) → Str n)) _)
  all_goals ptime

end PRFDepth
