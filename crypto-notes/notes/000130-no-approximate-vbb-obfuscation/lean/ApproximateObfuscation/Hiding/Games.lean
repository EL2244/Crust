import ApproximateObfuscation.Hiding.Keys

/-!
# The games

Game 1 replaces the pseudorandom function `R` by a random one, and Game 2 does the same for the answers of `Key`. To justify the
second step, Game 3 bounds the probability of Hit, with truly random secrets. Each reduction has to make few queries and to run in
polynomial time.

The reduction for Game 3 has to play two random functions, for `Mask` and `Key`. It uses a pseudorandom function for this.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Hiding

open Complexity Cryptography Shared Function

/-! ## Counting queries -/

section
variable {n : ℕ} {K : Type} [AddCommGroup K]

theorem hasQueries_answer {Q R : Type} (s : Secrets n) {mask key : (Q → R) → Point n → K} (hmask : ∀ p, HasQueries (mask · p) 1)
    (hkey : ∀ p, HasQueries (key · p) 1) (x : Query n) : HasQueries (fun O => (s.services (mask O) (key O)).answer x) 2 :=
  ((hmask x.2.2.2).pair (hkey x.2.2.2)).map fun y => (s.services (fun _ => y.1) fun _ => y.2).answer x

theorem determined_π (i : Fin 5) (forward : Bool) (x : Str n) : Determined access (fun s => (access s (forward, x)).1 i) 1 :=
  (Determined.ask access (forward, x)).map (·.1 i)

theorem determined_H (r : Str n) : Determined access (fun s : Secrets n => s.H r) 1 :=
  (Determined.ask access (true, r)).map (·.2.1)

theorem determined_val (q : Instruction n) : Determined access (fun s : Secrets n => s.val q) 7 :=
  have votes (c : Fin 3 → Ciphertext n) : Determined access (fun (s : Secrets n) j => s.decrypt (c j)) 3 :=
    .tuple fun j => (determined_H (c j).1).map ((c j).2 + ·)
  ((determined_π 3 true q.2.1.1).pair ((votes q.2.2.2.1).pair (votes q.2.2.2.2))).map fun y =>
    if q.1 = 0 then bitAt y.1 q.2.1.2 else q.2.2.1 (maj y.2.1) (maj y.2.2)

theorem determined_answer (mask key : Point n → K) (x : Query n) :
    Determined access (fun s : Secrets n => (s.services mask key).answer x) 18 :=
  have hash : Determined access (fun s : Secrets n => s.M.hash x.2.1) 1 :=
    (Determined.ask access (true, 0)).map (·.2.2.hash x.2.1)
  have perm := determined_π 4 true x.2.2.1.1
  have lab (i) := hash.bind (determined_π i true)
  have add := ((determined_π 0 false x.2.2.1.1).pair (determined_π 1 false x.2.2.1.2)).bind fun u =>
    determined_π 2 true (u.1 + u.2)
  have hom := (((lab 2).bind determined_H).pair (determined_val x.2.1.1)).map fun b => b.1 + b.2
  (perm.pair ((lab 0).pair ((lab 1).pair (add.pair hom)))).map fun y =>
    Services.answer ⟨fun _ => y.1, fun _ => y.2.1, fun _ => y.2.2.1, fun _ => y.2.2.2.1, fun _ => y.2.2.2.2, mask, key⟩ x

theorem determined_matching (p : Point n) : Determined access (fun s : Secrets n => s.matching p) (n + 2) :=
  ((Determined.tuple fun i => determined_H (p.1 i)).pair ((determined_π 3 true p.2).bind (determined_π 4 true))).map
    fun y => (p.1, y.1 + y.2)

/-- Game 2 can be run, and Hit detected, with few queries to the secrets. -/
theorem determined_hit {α : Type} {Q : ℕ} {A : QueryAlg (Query n) (Answer n K) α} (hA : A.AtMost Q) (O : Point n ⊕ Point n → K) :
    Determined access (fun s => Hit s (A.asked (decoy s O))) (Q * (20 + n)) := by
  rw [show Q * (20 + n) = Q * 18 + Q * 1 * (n + 2) by ring]
  have queries := Determined.comp (determined_answer (fun p => O (.inl p)) fun p => O (.inr p)) (hasQueries_run_asked hA)
  have test (l : List (Query n)) : Determined access (Hit · (l.take Q)) (Q * 1 * (n + 2)) := by
    have partners := Determined.comp determined_matching
      ((HasQueries.listMap (l.take Q) fun x _ => .query x.2.2.2).mono (Nat.mul_le_mul_right 1 (l.length_take_le Q)))
    simpa only [Hit, List.mem_map, exists_exists_and_eq_and] using partners.map fun ys => ∃ y ∈ ys, ∃ x ∈ l.take Q, y = x.2.2.2
  simpa only [List.take_of_length_le (hA.length_le _), decoy] using queries.bind fun view => test view.2

end

/-! ## Running time -/

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {s : ∀ a, Secrets (n a)} {X K : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (K a)]
  [∀ a, AddCommGroup (K a)] {D : ∀ a, OracleMachine (X a) (Query (n a)) (Answer (n a) (K a))} {x : ∀ a, X a}
  {ρ : ∀ a, Str (D a).coins}

/-- A machine can be run against the services, and Hit can be detected, if the secrets, `Mask` and `Key` are efficient. -/
theorem ptime_game (hD : OracleMachine.Computed e D) (hs : Secrets.Computed e s) (hx : PTime e x) (hρ : PTime e ρ)
    (mask key : ∀ a, Point (n a) → K a) (hmask : PTime (ext e fun a => Point (n a)) fun p => mask p.1 p.2)
    (hkey : PTime (ext e fun a => Point (n a)) fun p => key p.1 p.2) (short : Bounded e K) (zero : PTime e fun a => (0 : K a)) :
    (PDec e fun a => ((D a).start (x a) (ρ a)).run ((s a).services (mask a) (key a)).answer = 1) ∧
      PDec e fun a => Hit (s a) (((D a).start (x a) (ρ a)).asked ((s a).services (mask a) (key a)).answer) := by
  have hn := hs.length
  have answers : Bounded e fun a => Answer (n a) (K a) := by ptime
  have point : PTime (ext e fun a => Query (n a)) fun p => p.2.2.2.2 := PTime.var.snd.snd.snd
  have oracle : PTime (ext e fun a => Query (n a)) fun p => ((s p.1).services (mask p.1) (key p.1)).answer p.2 :=
    (hs.pull _ ptree_ext).answer zero.weaken (hmask.substAlong _ ptree_ext point) (hkey.substAlong _ ptree_ext point) .var
  have hit {l : ∀ a, List (Query (n a))} (hl : PTime e l) : PDec e fun a => Hit (s a) (l a) := by
    unfold Hit
    ptime
  exact ⟨.eq (hD.run answers hx hρ oracle) (.const 1), hit (hD.asked answers hx hρ oracle)⟩

end

/-! ## The games -/

variable {𝒜 : Attackers} {e : ℕ → Tree} {a : ℕ → ℕ}

/-- The keys `k`: the secret `w`, and the bits that specify the other secrets. -/
abbrev Keys (a : ℕ → ℕ) (n : ℕ) : Type := Str n × Str (a n)

/-- An attacker on the family. -/
abbrev Distinguisher (a : ℕ → ℕ) : Type := ∀ n, OracleMachine (Str n) (Query (n + n)) (Answer (n + n) (Keys a n))

/-- The choices that are common to all the games: the secret `w`, the attacker's input, its coins, and the rest of the key. -/
abbrev Choices (D : Distinguisher a) (n : ℕ) : Type := ((Str n × Str n) × Str (D n).coins) × Str (a n)

/-- The mean of `game k A` over these choices, where `k` is the key and `A` is the attacker with its input and coins fixed. The
secret and the input are drawn from `ζ`, and the rest is uniform. -/
def average (D : Distinguisher a) (n : ℕ) (ζ : Law (Str n × Str n))
    (game : Keys a n → QueryAlg (Query (n + n)) (Answer (n + n) (Keys a n)) F2 → ℝ) : ℝ :=
  ((ζ.prod (unif (Str (D n).coins))).prod (unif (Str (a n)))).ex fun z => game (z.1.1.1, z.2) ((D n).start z.1.1.2 z.1.2)

variable {D : Distinguisher a} {ζ : ∀ n, Law (Str n × Str n)} {s : ∀ n, Str (a n) → Secrets (n + n)}

/-- A reduction that has made these choices can compute the secrets. -/
theorem computed_choices (he : 𝒜.Knows e) (hs : Secrets.Computed (ext enc fun n => Str (a n)) fun p => s p.1 p.2)
    (K : ℕ → Type) [∀ n, Coded (K n)] : Secrets.Computed (ext (ext e K) fun p => Choices D p.1) fun p => s p.1.1 p.2.2 :=
  hs.pull (fun p : Σ p : Σ n, K n, Choices D p.1 => ⟨p.1.1, p.2.2⟩) (PTree.node he.parameter.weaken.weaken PTime.var.snd)

/-- **Game 1.** The function `R` may as well be random. -/
theorem game_one (he : 𝒜.Knows e) (hD : OracleMachine.Computed e D) (hζ : PSample e ζ) (ha : PTime e a)
    (hs : Secrets.Computed (ext enc fun n => Str (a n)) fun p => s p.1 p.2) {masks : ∀ n, Law (Point (n + n) → Keys a n)}
    (secure : 𝒜.OracleIndist masks fun _ => unif _) :
    Negligible fun n => average D n (ζ n) fun k A =>
      ((masks n).pr fun R => A.run ((s n k.2).function k R) = 1) - (unif _).pr fun R => A.run ((s n k.2).function k R) = 1 := by
  refine secure.event he ((hζ.prod (.unif (.cube hD.coins))).prod (.unif (.cube ha)))
    (fun n z R => ((D n).start z.1.1.2 z.1.2).run ((s n z.2).function (z.1.1.1, z.2) R) = 1) (hD.rounds.pbound.mul (.const 2))
    (fun n z => ?_) fun K _ F hF => ?_
  · exact (((D n).atMost_start _ _).hasQueries.comp
      (hasQueries_answer (s n z.2) HasQueries.query fun p => (HasQueries.query _).map (_ - ·))).map (· = 1)
  have hn := he.parameter
  replace hs := computed_choices (D := D) he hs K
  exact (ptime_game (hD.pull _ PTree.self.fst.fst) hs PTime.var.fst.fst.snd PTime.var.fst.snd
    (fun p => F p.1.1 p.1.2) (fun p x => (p.2.1.1.1, p.2.2) - F p.1.1 p.1.2 ((s p.1.1 p.2.2).matching x))
    (by ptime [hF.call₂]) (by ptime [hF.call₂, PTime.sub']) (by ptime) (by ptime)).1

/-- **Game 3.** If `Mask` and `Key` are answered by efficient functions, then the secrets may as well be truly random, and so
Hit is negligible. -/
theorem game_three (he : 𝒜.Knows e) (hD : OracleMachine.Computed e D) (hζ : PSample e ζ) (ha : PTime e a)
    (secure : LooksRandom 𝒜 fun n => law (s n)) {b : ℕ → ℕ} (hb : PTime e b)
    {F : ∀ n, Str (b n) → Point (n + n) ⊕ Point (n + n) → Keys a n} (hF : Efficient fun n => uncurry (F n)) :
    Negligible fun n => average D n (ζ n) fun k A => (law (F n)).pr fun O => Hit (s n k.2) (A.asked (decoy (s n k.2) O)) := by
  have hn := he.parameter
  have rounds := hD.rounds
  have coins := (hζ.prod (.unif (.cube hD.coins))).prod (.unif (.cube hb))
  let hit (n) (z : ((Str n × Str n) × Str (D n).coins) × Str (b n)) (s : Secrets (n + n)) :=
    Hit s (((D n).start z.1.1.2 z.1.2).asked (decoy s (F n z.2)))
  have change := secure e he coins hit (rounds.pbound.mul (by ptime : PBound e fun n => 20 + (n + n)))
    (fun n z => determined_hit ((D n).atMost_start _ _) _) fun n z s he' hz hs => by
      have hn := hn.pull n he'
      have ha := ha.pull n he'
      exact (ptime_game (hD.pull n he') hs hz.fst.fst.snd hz.fst.snd (fun c p => F (n c) (z c).2 (.inl p))
        (fun c p => F (n c) (z c).2 (.inr p)) (by ptime [hF.call₂]) (by ptime [hF.call₂]) (by ptime) (by ptime)).2
  have ideal : Negligible fun n => (((ζ n).prod (unif _)).prod (unif _)).ex fun z => (unif _).pr (hit n z) :=
    (negligible_div_two_pow (s := fun n => (D n).rounds * (D n).rounds * (19 * ((D n).rounds + 1) ^ 2))
      (he.polyBounded (by ptime))).of_le <| .of_forall fun n => Law.abs_ex_le_const _ fun z =>
        (abs_of_nonneg (Law.pr_nonneg _ _)).trans_le <| (pr_hit_le ((D n).atMost_start _ _) _).trans <|
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_left n n))
  refine (change.add ideal).congr fun n => Eq.symm ?_
  rw [Law.ex_sub, sub_add_cancel]
  exact ((ζ n).prod (unif _)).ex_congr fun z => ex_pr_comm (unif _) (unif _) fun r seed => hit n (z, seed) (s n r)

/-- **Game 2.** The answers of `Key` may as well be random too, since Hit is negligible. -/
theorem game_two (h : OneWayFunctionsExist 𝒜) (he : 𝒜.Knows e) (hD : OracleMachine.Computed e D) (hζ : PSample e ζ)
    (ha : PTime enc a) (hs : Secrets.Computed (ext enc fun n => Str (a n)) fun p => s p.1 p.2)
    (secure : LooksRandom 𝒜 fun n => law (s n)) :
    Negligible fun n => average D n (ζ n) fun k A =>
      ((unif _).pr fun R => A.run ((s n k.2).function k R) = 1) - (unif _).pr fun O => A.run (decoy (s n k.2) O) = 1 := by
  obtain ⟨b, F, hb, hF, prf⟩ := h.prf (fun n => Point (n + n) ⊕ Point (n + n)) (Keys a) (by ptime) (by ptime)
  have hn := he.parameter
  replace ha := he.ptime ha
  have change := prf.symm.event he ((hζ.prod (.unif (.cube hD.coins))).prod (.unif (.cube ha)))
    (fun n z O => Hit (s n z.2) (((D n).start z.1.1.2 z.1.2).asked (decoy (s n z.2) O))) (hD.rounds.pbound.mul (.const 2))
    (fun n z => ((hasQueries_run_asked ((D n).atMost_start _ _)).comp
      (hasQueries_answer (s n z.2) (fun p => .query (Sum.inl p)) fun p => .query (Sum.inr p))).map (Hit _ ·.2))
    fun K _ G hG => (ptime_game (hD.pull _ PTree.self.fst.fst) (computed_choices he hs K) PTime.var.fst.fst.snd PTime.var.fst.snd
      (fun p x => G p.1.1 p.1.2 (.inl x)) (fun p x => G p.1.1 p.1.2 (.inr x))
      (by ptime [hG.call₂]) (by ptime [hG.call₂]) (by ptime) (by ptime)).2
  refine (change.add (game_three he hD hζ ha secure (he.ptime hb) hF)).of_le (.of_forall fun n => ?_)
  rw [Law.ex_sub, average, average, sub_add_cancel]
  exact (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun _ => identical_until_hit ..)

end ApproximateObfuscation.Hiding
