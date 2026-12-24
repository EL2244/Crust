import Vrf.Math.Late.Witness.Engine
/-! # What a desk answers, and cases for each claim on desks -/
noncomputable section
namespace Vrf.Late.Witness
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal

/-- A query reads the newest write, then older ones, then the table. A repeated request gets the old reply if once holds, and is
served again if not. A book is bad just if two entries take one slot or a flag is set. Each program that is counted on the
hash, quantum or not, stays a player with the same counts after a request and another call. -/
def Desk : Prop := ∀ (G Z St P K : Type) (RG : G → Type) (V : Z → Type) (side : Table RG) (g B : Table V)
  (serve : St → PMF (Out V P K)) (s s' : St) (r r' : Out V P K) (l : Book V St P K) (x : G) (z : Z),
  (∀ once, desk side once g serve (.other x) l = .pure (side x, l) ∧ desk side once g serve (.hash z) [] = .pure (g z, []) ∧
    desk side once g serve (.hash z) ((s, r) :: l) = .pure ((r.writes z).getD (view l g z), (s, r) :: l) ∧
    desk side once g serve (.prove s ()) [] = (serve s).map fun y => (y.reply, [(s, y)])) ∧
  desk side True g serve (.prove s ()) ((s, r) :: l) = .pure (r.reply, (s, r) :: l) ∧
  (desk side False g serve (.prove s ()) l = (serve s).map fun y => (y.reply, (s, y) :: l)) ∧
  (Bad [(s, r), (s', r')] ↔ (∃ k, r.key = some k ∧ r'.key = some k) ∨ r.flag ∨ r'.flag) ∧
  (∀ S, (S z → patch S B g z = B z) ∧ (¬ S z → patch S B g z = g z)) ∧
  ∀ (α : Type) (p : Prog Z V α) j q d h, Counted all all j q d h p → Plays (RG := RG) (St := St) (P := P) j q d h
    (p.via (fun y => call (.hash y)) >>= fun a => call (.prove s ()) >>= fun _ => call (.other x) >>= fun _ => pure a)
theorem desks : Desk := fun G Z St P K RG V side g B serve s s' r r' l x z => by
  refine ⟨fun once => ⟨rfl, rfl, ?_, rfl⟩, by simp [desk], by simp [desk, List.find?_eq_none.2], ?_,
    fun S => ⟨fun h => if_pos h, fun h => if_neg h⟩, fun α p j q d h c => ?_⟩
  · simp only [desk, view, List.findSome?_cons]; cases r.writes z <;> rfl
  · cases e : r.key <;> cases e' : r'.key <;> simp [Bad, e, e', eq_comm]
  · have := ((closed _ _ _ _ _ _).2 _ _ _ _ c).2.2.2 (Ask G Z St Unit) (Ask.Reply RG V P) (fun y => .ask (.hash y) .ret)
      (fun c => !(c matches .prove ..)) (· matches .hash _) 1 fun y => ⟨rfl, le_rfl, fun _ => trivial⟩
    rw [mul_one, one_mul] at this
    exact ((closed _ _ _ _ _ _).2 _ _ _ _ this).2.2.1 _ _ 0 fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩

/-- Players with no other calls, on a table of bits. -/
abbrev Player (Z St P : Type) := Asker (fun _ : Empty => Unit) (fun _ : Z => Bool) St Unit P
abbrev bits (Z : Type) [Fintype Z] : PMF (Z → Bool) := pi fun _ => unif Bool
theorem bit {Z : Type} [Fintype Z] (z : Z) (b : Bool) : mean (bits Z) (fun g => ind (g z = b)) = 2⁻¹ := by
  rw [Tape.pi_update _ z]; simp [mean_ind_eq]
theorem match4 {Z : Type} [Fintype Z] {ν : Z → PMF Bool} {e : Fin 4 → Z} (h : Injective e) (hν : ∀ x, ν (e x) = unif Bool) (y : Fin 4) :
    mean (pi ν) (fun g => mean (unif (Fin 4)) fun x => ind (g (e x) = g (e y))) = 5 / 8 := by
  have one (x) : mean (pi ν) (fun g => ind (g (e x) = g (e y))) = if x = y then 1 else 2⁻¹ := by
    split_ifs with c
    · simp [c]
    · rw [Tape.pi_update _ (e x), mean_comm]; simp [update_of_ne (h.ne c).symm, mean_ind_eq, hν]
  rw [mean_comm]; simp only [one, mean_unif, Fin.sum_univ_four]
  fin_cases y <;> simp <;>
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 (by simp (disch := finiteness) [ENNReal.toReal_add]; norm_num)

/-- A request draws a value in D. It takes that slot, or, if flags holds, sets its flag at the value y. -/
def draws {D : Type} [Fintype D] [Nonempty D] (y : D) (flags : Prop) (_ : Unit → Bool) (_ : Unit) : PMF (Out (fun _ : Unit => Bool) Unit D) :=
  (unif D).map fun k => ⟨none, if flags then none else some k, fun _ => none, flags ∧ k = y⟩
/-- Slots meet the premises with η = 0 and δ = 1/|D|, and two requests spoil the book with chance 1/|D|. Flags meet them with
η = 1/|D| and δ = 0, and one request meets the bound. Kernels that differ on half of the tables meet the bound of Congr. -/
def Spoiled : Prop := (∀ (D : Type) [Fintype D] [Nonempty D] (y : D), let e : ℝ := 1 / Fintype.card D
    let ask : Player Unit Unit Unit (Option Unit) := .ask (.prove () ()) .ret
    (∀ g s, mean (draws y False g s) (fun r => ind r.flag) ≤ .ofReal 0 ∧ mean (draws y True g s) (fun r => ind r.flag) ≤ .ofReal e) ∧
    (∀ g s (l : Book (fun _ : Unit => Bool) Unit Unit D),
      mean (draws y False g s) (fun r => ind (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key)) ≤ l.length * .ofReal e ∧
      mean (draws y True g s) (fun r => ind (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key)) ≤ l.length * .ofReal 0) ∧
    lost (play nofun False (bits _) (draws y False) (ask >>= fun _ => ask)) = e ∧ lost (play nofun False (bits _) (draws y True) ask) = e) ∧
  let serve (b : Bool) (g : Unit → Bool) (_ : Unit) : PMF (Out (fun _ : Unit => Bool) Bool Unit) := .pure ⟨some (b && g ()), none, fun _ => none, False⟩
  let p : Player Unit Unit Bool Prop := .ask (.prove () ()) fun r => .ret (r = some true)
  (∀ g s, g () = false → serve true g s = serve false g s) ∧ won (play nofun True (bits _) (serve true) p) = 1 / 2 ∧
    won (play nofun True (bits _) (serve false) p) = 0 ∧ (mean (bits Unit) fun g => ind (¬ g () = false)).toReal = 1 / 2
theorem spoiled : Spoiled := by
  refine ⟨fun D _ _ y => ⟨fun g s => ⟨by simp [draws], by simpa [draws] using (one_point D y).le⟩, fun g s l => ⟨?_, by simp [draws]⟩, ?_, ?_⟩,
    fun g _ h => by simp [h], ?_, ?_, by simp [bit]⟩
  · simp only [draws, mean_map, if_false, Option.mem_def, Option.some.injEq, exists_eq_left']
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.exists_mem_cons_iff, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      refine (mean_ind_or_le ..).trans ((add_le_add ?_ ih).trans_eq (add_comm ..))
      cases a.2.key with
      | none => simp
      | some k => simpa [eq_comm (a := k)] using (one_point D k).le
  · simp [lost, play, draws, desk, bind, Prog.bind, lawWith, Bad, mean_ind_eq]
  · simp [lost, play, draws, desk, lawWith, Bad, mean_ind_eq]
  · simp [won, play, desk, lawWith, bit]
  · simp [won, play, desk, lawWith]

/-- The reply to a request under the prefix y: y, the bit at the point with that prefix, and the bit with no prefix. -/
def shows {D : Type} (g : Option D → Bool) (_ : Unit) (y : D) : PMF (Out (fun _ : Option D => Bool) (D × Bool × Bool) Unit) :=
  .pure ⟨some (y, g (some y), g none), none, fun _ => none, False⟩
/-- The premises on prefixes hold. A query at the prefix x before the request agrees with a reply under x with chance 1/|D| on
the left and half that on the right. A query after the request agrees with the reply on both sides. -/
def Prefixed : Prop := ∀ (D : Type) [Fintype D] [Nonempty D] (x : D), let e : ℝ := 1 / Fintype.card D
  let L p := won (play nofun False (bits _) (fun g s => (unif D).bind (shows g s)) p)
  let R p := won (play nofun False (bits _) (fun g s => (unif D).bind fun y => (bits _).bind fun B =>
    (shows (patch (· = some y) B g) s y).map fun r =>
      { r with writes := fun z => (r.writes z).or (if z = some y then some (B z) else none) }) p)
  let early : Player _ Unit _ Prop := .ask (.hash (some x)) fun a => .ask (.prove () ()) fun r => .ret (∃ b, r = some (x, a, b))
  let late : Player _ Unit _ Prop := .ask (.prove () ()) fun r => .ask (.hash (some x)) fun a => .ret (∃ b, r = some (x, a, b))
  (∀ g g' s (y : D), (∀ z, z = some y ∨ z = none → g z = g' z) → shows g s y = shows g' s y) ∧ Plays 0 0 0 1 early ∧
  (L early = e ∧ R early = e / 2 ∧ |L early - R early| ≤ √e + e / 2) ∧ L late = e ∧ R late = e
theorem prefixed : Prefixed := fun D _ _ x => by
  intro e L R early late
  have near g g' s (y : D) (h : ∀ z, z = some y ∨ z = none → g z = g' z) : shows g s y = shows g' s y := by
    simp [shows, h none, h (some y)]
  have c : Plays 0 0 0 1 early := .classical ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have a (g : Option D → Bool) (y : D) : y = x ∧ g (some y) = g (some x) ↔ y = x := and_iff_left_of_imp (· ▸ rfl)
  have a' (B g : Option D → Bool) (y : D) : y = x ∧ B (some y) = (if x = y then some (B (some x)) else none).getD (g (some x)) ↔ y = x :=
    and_iff_left_of_imp (by rintro rfl; simp)
  refine ⟨near, c, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  pick_goal 3
  · have := prefixes _ _ _ _ _ D _ _ nofun False (fun _ => unif Bool) id shows early 0 0 0 1 1 c
      ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ near fun g s y r m => by cases (PMF.mem_support_pure_iff ..).1 m; simp
    refine this.trans_eq ?_
    simp [Core.work, e, div_eq_mul_inv, mul_comm]
  all_goals simp [L, R, e, early, late, won, play, desk, view, shows, patch, lawWith, a, a', mean_ind_eq, ← and_assoc, -Bool.exists_bool]
  simp [ind_and, mean_mul, bit, mean_mul_const, mean_ind_eq, div_eq_mul_inv]

/-- The points some κ hold the coins, and a reply also reads the point none. A query at the key 0 agrees with the coin with
chance 5/8 on the left and 1/2 on the right, within the bound 1/2. -/
def Coined : Prop :=
  let f (g : Option (Fin 4) → Bool) (_ : Unit) (x : Bool) : PMF (Out (fun _ : Option (Fin 4) => Bool) (Bool × Bool) Unit) :=
    .pure ⟨some (x, g none), none, fun _ => none, False⟩
  let p : Player (Option (Fin 4)) Unit _ Prop := .ask (.hash (some 0)) fun a => .ask (.prove () ()) fun r => .ret (∃ b, r = some (a, b))
  let L := won ((unif (Unit → Fin 4)).bind fun κ => play nofun True (bits _) (fun g s => f g s (g (some (κ ())))) p)
  let R := won (play nofun True (bits _) (fun g s => (unif Bool).bind (f g s)) p)
  (∀ g g' s x, (∀ z, (∀ κ, z ≠ some κ) → g z = g' z) → f g s x = f g' s x) ∧ Plays 0 0 0 1 p ∧ L = 5 / 8 ∧ R = 1 / 2 ∧ |L - R| ≤ 1 / 2
theorem coined : Coined := by
  unfold Coined; intro f p L R
  have near g g' s x (h : ∀ z, (∀ κ, z ≠ some κ) → g z = g' z) : f g s x = f g' s x := by simp [f, h none]
  have c : Plays 0 0 0 1 p := .classical ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ⟨near, c, ?_, ?_, ?_⟩
  · simp only [L, won, play, mean_bind]
    rw [mean_comm]
    have u (g : Option (Fin 4) → Bool) : mean (unif (Unit → Fin 4)) (fun κ => ind (g (some (κ ())) = g (some 0))) = _ :=
      mean_unif_congr (Equiv.funUnique Unit (Fin 4)) fun x => ind (g (some x) = g (some 0))
    simp [p, f, desk, view, lawWith, u, match4 (ν := fun _ => unif Bool) (Option.some_injective _) fun _ => rfl, -Bool.exists_bool]
  · simp [R, won, play, p, f, desk, view, lawWith, mean_ind_eq, -Bool.exists_bool]
  · have := keyed _ _ _ _ _ Unit (Fin 4) Bool _ _ nofun (fun _ => unif Bool) (unif Bool) (fun κ _ => some κ) (fun _ _ => id) id f p 0 0 0 1 c
      (by simp) (fun _ _ => PMF.map_id _) fun g g' s x h => near g g' s x fun z n => h z fun κ _ => n κ
    refine (le_of_eq (by simp only [L, R]; congr!)).trans (this.trans_eq ?_)
    rw [show (1 : ℝ) / 2 = √((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    norm_num [Core.work]

/-- Points of two slots with four places each, and the point none, which has no slot. -/
abbrev Places := Option (Bool × Fin 4)
/-- The place that the coins x name in the slot k. If the bit at none is set, it is always the place 0. -/
def place (g : Places → Bool) (k : Bool) (x : Fin 4) : Places := some (k, if g none then 0 else x)
def stamp (z : Places) : Option Bool := if z = none then some true else none
/-- A request names its slot, and its note is the bit at none. The left replies with the bit at a secret place. The right replies
with a fresh bit, or, if it cheats, with false, and then it is stuck at the bit true. Both write at none. -/
abbrev slots (cheats : Bool) : Slots (fun _ : Places => Bool) Bool (Bool × Bool) Bool where
  N := Bool
  X := Fin 4
  W := Bool
  U := Fin 4
  slot z := z.map Prod.fst
  pick g s := .pure (some (s, g none))
  coins _ := unif _
  cell _ := unif _
  rest _ := unif _
  plant k w u g := (u, update g (place g k u) w)
  stuck w := cheats ∧ w
  left k r _ x g := .pure (some (r, g (place g k x)), stamp)
  both _ r _ w _ := .pure (some (r, w && !cheats), stamp, stamp)
def tables (ν : PMF Bool) : PMF (Places → Bool) := pi fun z => if z = none then ν else unif Bool
/-- The premises hold with the share 1/4 on the tables with false at none, and on all tables they fail below 1/2. A query at the
place 0 agrees with the reply with chance 5/8 on the left and 1/2 on the right. One request to a right side that cheats meets
the bound: the gap and the chance of a bad book are both 1/2. -/
def Planted : Prop := (∀ c ν, (slots c).Ok (tables ν) (· none = false) (1 / 4) ∧ ∀ ε, 0 ≤ ε → (slots c).Ok (tables ν) (fun _ => True) ε → 1 / 2 ≤ ε) ∧
  let τ := tables (.pure false)
  let p : Player Places Bool _ Prop := .ask (.hash (some (true, 0))) fun a => .ask (.prove true ()) fun r => .ret (r = some (false, a))
  let p' : Player Places Bool _ Prop := .ask (.prove true ()) fun r => .ret (r = some (false, true))
  mean τ (fun g => ind (¬ g none = false)) = 0 ∧
  (Plays 0 0 0 1 p ∧ won (play nofun True τ (slots false).serveL p) = 5 / 8 ∧ won (play nofun True τ (slots false).serveR p) = 1 / 2 ∧
    lost (play nofun True τ (slots false).serveR p) = 0) ∧
  Plays 0 0 0 0 p' ∧ won (play nofun True τ (slots true).serveL p') = 1 / 2 ∧ won (play nofun True τ (slots true).serveR p') = 0 ∧
    lost (play nofun True τ (slots true).serveR p') = 1 / 2
theorem again (ν : PMF Bool) (z : Places) (F : (Places → Bool) → ℝ≥0∞) :
    mean (tables ν) F = mean (if z = none then ν else unif Bool) fun v => mean (tables ν) fun g => F (update g z v) := by
  convert Tape.pi_update (fun z => if z = none then ν else unif Bool) z F <;> rfl
theorem planted : Planted := by
  have share k w (g : Places → Bool) (h : g none = false) z : mean (unif (Fin 4)) (fun u => ind (update g (place g k u) w z ≠ g z)) ≤ .ofReal (1 / 4) := by
    refine (mean_ind_mono (E' := (· = (z.getD (k, 0)).2)) _ fun u _ e => by_contra fun n => e (update_of_ne (fun c => n ?_) ..)).trans
      (by simpa using (one_point (Fin 4) _).le)
    simp [c, place, h]
  have fix (F : (Places → Bool) → ℝ≥0∞) : mean (tables (.pure false)) F = mean (tables (.pure false)) fun g => F (update g none false) := by
    rw [again _ none]; simp
  refine ⟨fun c ν => ⟨⟨fun k => ext_mean fun φ => ?_, fun g g' h => by simp [h none rfl], fun k w u g g' n => ⟨rfl, fun z h => ?_⟩,
    fun k w u g z n => update_of_ne (fun e => n (by rw [e]; rfl)) .., fun k r s x g g' n => ?_, fun g s k r _ w _ u _ n => ?_,
    fun k r s w g y hy z => ?_, fun k g z h _ => mean_le _ fun w _ => share k w g h z, fun g s k r _ w _ _ h y hy z e => ?_⟩,
    fun ε h ok => ?_⟩, by rw [fix]; simp, ⟨.classical ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_, ?_⟩,
    .classical ⟨le_rfl, fun _ => trivial⟩, ?_, ?_, ?_⟩
  · simp only [mean_bind, mean_map]
    refine (mean_comm ..).trans (congrArg _ (funext fun u => ?_))
    rw [again _ none fun g => φ (u, g), mean_congr _ fun w _ => again _ none fun g => φ (u, update g (place g k u) w)]
    refine (mean_comm ..).trans (congrArg _ (funext fun v => ?_))
    rw [again _ (some (k, if v then 0 else u)) fun g => φ (u, update g none v)]
    simp [place, update_comm (Option.some_ne_none _)]
  · simp only [place, n none (.inr rfl), update_apply, n z h]
  · have : place g k x = place g' k x := by simp [place, n none (.inr rfl)]
    simp only [n (place g k x) (.inl rfl)]; rw [this]
  · have : place (update g (place g k u) w) k u = place g k u := by simp [place]
    cases c <;> cases w <;> simp_all [PMF.pure_map]
  · cases (PMF.mem_support_pure_iff ..).1 hy
    exact ⟨fun _ => rfl, fun _ e _ => by cases z <;> simp_all [stamp]⟩
  · cases (PMF.mem_support_pure_iff ..).1 hy
    cases z with
    | none => cases e
    | some z => exact share k w g h _
  · have := ok.before true (fun _ => true) (some (true, 0)) trivial rfl
    simp [place, mean_ind_eq] at this
    exact (ENNReal.ofReal_le_ofReal_iff h).1 (by simpa [ENNReal.ofReal_inv_of_pos] using this)
  all_goals simp only [won, lost, play, mean_bind]; rw [fix]
  all_goals simp [desk, view, lawWith, Slots.serveL, Slots.serveR, place, Bad, mean_ind_eq]
  · rw [tables, match4 (e := fun x => some (true, x)) (fun _ _ => by simp) fun _ => rfl]; simp
  · rw [mean_comm, mean_congr _ fun x _ => again _ (some (true, x)) _]; simp [mean_ind_eq]
end Vrf.Late.Witness
