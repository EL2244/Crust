import Vrf.Vole.Proof.Val
import Vrf.Math.Late.Main
import Vrf.Select.Main
import Vrf.Qrom.Played
import Vrf.Qrom.Counted
import Vrf.Core.Proof.Tables
import Quantum.Lift.Proof.Ladder
/-! # Two requests that read different points rarely read one value -/
noncomputable section
namespace Vrf.Vole.Meet
open Classical Common Common.Subgaussian Qrom Late Function Nizk Fintype
open scoped ENNReal
variable {G Z St P K N α : Type} {RG : G → Type} {V : Z → Type}

/-- The union bound over a book. -/
theorem clash_le (μ : PMF (Out V P K)) (δ : ℝ≥0∞) (l : Book V St P K)
    (h : ∀ y ∈ l, ∀ k ∈ y.2.key, mean μ (fun r => ind (k ∈ r.key)) ≤ δ) :
    mean μ (fun r => ind (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key)) ≤ l.length * δ := by
  induction l with
  | nil => simp [ind]
  | cons x l ih =>
    simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (mean_mono _ fun r _ => ind_mono (p' := (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key) ∨ ∃ k ∈ x.2.key, k ∈ r.key) ?_).trans
      ((mean_ind_or_le ..).trans (add_le_add (ih fun y hy => h y (.tail _ hy)) ?_))
    · rintro ⟨k, a, y, b, c⟩
      rcases List.mem_cons.1 b with rfl | b
      exacts [.inr ⟨k, c, a⟩, .inl ⟨k, a, y, b, c⟩]
    · cases e : x.2.key with
      | none => simp [ind]
      | some k => simpa using h x (.head _) k e

/-- A request picks a point with a note, takes the value there as its slot, and f serves it. -/
structure Desk (V : Z → Type) (St P K N : Type) where
  (I : Z → Prop) (read : (z : Z) → V z → K) (pick : St → PMF (Option (Z × N))) (f : Table V → St → K → N → PMF (Out V P K))
namespace Desk
variable (D : Desk V St P K N)
def serve (g : Table V) (s : St) : PMF (Out V P K) := (D.pick s).bind fun y =>
  y.elim (.pure ⟨none, none, fun _ => none, False⟩) fun y => D.f g s (D.read y.1 (g y.1)) y.2
def name (z : Z) (r : Out V P K) : Out V P (K × Z) := ⟨r.reply, r.key.map (·, z), r.writes, r.flag⟩
def drop (r : Out V P (K × Z)) : Out V P K := ⟨r.reply, r.key.map (·.1), r.writes, r.flag⟩
/-- The same, where the slot also names the point. -/
def named (g : Table V) (s : St) : PMF (Out V P (K × Z)) := (D.pick s).bind fun y =>
  y.elim (.pure ⟨none, none, fun _ => none, False⟩) fun y => (D.f g s (D.read y.1 (g y.1)) y.2).map (name y.1)
theorem named_drop (g s) : (D.named g s).map drop = D.serve g s := by
  simp only [named, serve, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  rcases y with _ | y
  · exact PMF.pure_map ..
  · have : drop ∘ name (V := V) (P := P) (K := K) y.1 = id := funext fun r => by simp [drop, name, Function.comp_def]
    simp only [Option.elim_some, PMF.map_comp, this, PMF.map_id]
/-- Two records have one value at different points. -/
def Cross (l : Book V St P (K × Z)) (z : Fin 2 → Z) : Prop :=
  z 0 ≠ z 1 ∧ ∃ k, ∀ i, ∃ y ∈ l, y.2.key = some (k, z i)
theorem bad_drop {l : Book V St P (K × Z)} (h : Bad (l.map (Prod.map id drop))) : Bad l ∨ ∃ z, Cross l z := by
  by_contra n
  obtain ⟨a, b⟩ := not_or.1 n
  obtain ⟨a, a'⟩ := not_or.1 a
  rcases h with h | ⟨y, hy, h⟩
  · refine h ?_
    have : (l.map (Prod.map id drop)).filterMap (·.2.key) = (l.filterMap (·.2.key)).map (·.1) := by
      rw [List.filterMap_map, List.map_filterMap]; rfl
    rw [this]
    refine (not_not.1 a).map_on fun ⟨k, z⟩ hx ⟨k', z'⟩ hx' e => ?_
    obtain rfl : k = k' := e
    refine congrArg _ (by_contra fun ne => b ⟨![z, z'], ne, k, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
    exacts [List.mem_filterMap.1 hx, List.mem_filterMap.1 hx']
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact a' ⟨x, hx, h⟩
theorem lost_drop (side : Table RG) (once : Prop) (g : Table V) (p : Asker RG V St Unit P α) :
    mean (lawWith (desk side once g (D.serve g)) p []) (fun r => ind (Bad r.2)) =
      mean (lawWith (desk side once g (D.named g)) p []) fun r => ind (Bad (r.2.map (Prod.map id drop))) := by
  refine (through (List.map (Prod.map id drop)) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x l _ ψ => ?_) p
    (fun r => ind (Bad r.2)) [] trivial).symm
  cases x with
  | other x => simp [desk]
  | hash z => simp [desk, view, List.findSome?_map, Function.comp_def, drop]
  | prove s u =>
    simp only [desk, List.find?_map, Function.comp_def, Prod.map_fst, id]
    cases l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => simp [drop]
    | none => simp only [Option.map_none, ← D.named_drop, mean_map]; rfl

variable [Fintype Z] [∀ z, Nonempty (V z)]
/-- All points that I does not mark. -/
def others : Prog Z V (Table V) := allD fun z => if D.I z then pure (Classical.arbitrary _) else call z
/-- The desk as code on the oracle, with one marked call for a query or a request. -/
def host (side : Table RG) (once : Prop) : (c : Ask G Z St Unit) → Book V St P (K × Z) →
    Prog Z V (c.Reply RG V P × Book V St P (K × Z))
  | .other x, l => pure (side x, l)
  | .hash z, l => (·, l) <$> (l.findSome? (·.2.writes z)).elim (call z) pure
  | .prove s _, l => match l.find? fun y => decide (once ∧ y.1 = s) with
    | some y => pure (y.2.reply, l)
    | none => sample (D.pick s) >>= fun y => y.elim (pure (none, (s, ⟨none, none, fun _ => none, False⟩) :: l)) fun y =>
      call y.1 >>= fun v => D.others >>= fun g => (fun r => (r.reply, (s, name y.1 r) :: l)) <$> sample (D.f g s (D.read y.1 v) y.2)
theorem fixed_host (far : ∀ g g', (∀ z, ¬ D.I z → g z = g' z) → D.f g = D.f g') (side : Table RG) (once g c l) :
    fixed g (D.host side once c l) = desk side once g (D.named g) c l := by
  cases c with
  | other x => rfl
  | hash z =>
    simp only [host, desk, view]
    cases l.findSome? (·.2.writes z) <;> rfl
  | prove s u =>
    simp only [host, desk]
    generalize (l.find? fun y => decide (once ∧ y.1 = s)) = o
    rcases o with _ | y
    swap; · rfl
    dsimp only
    rw [fixed_bind, Math.fixed_sample, named, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    rcases y with _ | y
    · exact Eq.symm (PMF.pure_map _ _)
    have n : NoDraw D.others := noDraw_allD fun _ => noDraw_ite trivial (noDraw_call _)
    simp only [Option.elim_some]
    rw [fixed_bind_val _ (noDraw_call _), fixed_bind_val _ n, fixed_map, Math.fixed_sample, PMF.map_comp,
      far _ g fun z hz => by simp [others, if_neg hz]]
    rfl
theorem counted (side : Table RG) (once : Prop) {p : Asker RG V St Unit P α} {q d h n} (hp : Late.Plays 1 q d h p)
    (hn : Law.Calls (fun c => match c with | .prove .. => true | _ => false) p n) :
    Counted Qrom.all (fun z => decide (D.I z)) 1 q d (h + n) (p.serve (D.host side once) []) := by
  have ne : ∀ c : Ask G Z St Unit, Nonempty (c.Reply RG V P) := fun c => by
    cases c with
    | other x => exact ⟨side x⟩
    | _ => infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have played := (playing.1 Unit _ _ _ _ _ 1 q d h).2.2.2.1 p hp
  have := playing.2.1 Unit Unit _ _ α (α × Book V St P (K × Z)) _ _ _
    ⟨_, fun _ => pure ((), []), D.host side once, fun a l => pure (a, l)⟩ _ _ Qrom.all (fun z => decide (D.I z))
    1 q d h 1 0 (1 * n) 0 played (fun
      | .other g, s, _ => ⟨pure (side g), trivial, rfl⟩
      | .hash z, s, _ => ⟨_, by
          cases s.findSome? (·.2.writes z)
          · exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩
          · trivial, rfl⟩)
    (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => by
        simp only [host]
        split
        · trivial
        refine lawCalls_bind (a := 0) (b := 1) (Hop.calls_sample _) fun y => ?_
        rcases y with _ | y
        · trivial
        refine lawCalls_bind (a := 1) (b := 0) (Hop.calls_call _ (Bool.toNat_le _)) fun v =>
          lawCalls_bind (a := 0) (b := 0) ?_ fun _ => lawCalls_map _ (Hop.calls_sample _)
        refine Prog.Calls.law (calls_allD (a := 0) fun z => ?_)
        split
        · trivial
        · exact ⟨by simp [*], fun _ => trivial⟩
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hn _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + 1 * n + 0 + 1 * h = h + n by ring] at this
  convert this using 1
  exact (bind_pure _).symm
omit [Fintype Z] [∀ z, Nonempty (V z)] in
theorem density [Fintype K] [Nonempty K] (fits read) : (⟨fits, read, fun _ => unif K⟩ : Select.Places V K 2).density {y | y 0 = y 1} ≤
    .ofReal (1 / card K) := by
  have : ∀ y : K × K, (∏ i, unif K ((finTwoArrowEquiv K).symm y i)) * ind ((finTwoArrowEquiv K).symm y ∈ {y : Fin 2 → K | y 0 = y 1}) =
      unif K y.1 * (unif K y.2 * ind (y.2 ∈ ({y.1} : Set K))) := fun y => by simp [mul_assoc, eq_comm, sq]
  rw [Select.Places.density, ← (finTwoArrowEquiv K).symm.tsum_eq, tsum_congr this, ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine mean_le (unif K) fun k _ => (mean_unif_set _ 1 (by simp)).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast card_pos)]; simp
omit [Fintype Z] [∀ z, Nonempty (V z)] in
theorem named_key {g s} (picks : ∀ s, ∀ y ∈ (D.pick s).support, ∀ x ∈ y, D.I x.1)
    (key : ∀ g s k r, ∀ y ∈ (D.f g s k r).support, y.key = some k) {y} (hy : y ∈ (D.named g s).support) {k z} (e : y.key = some (k, z)) :
    D.I z ∧ D.read z (g z) = k ∧ ∃ r, some (z, r) ∈ (D.pick s).support := by
  obtain ⟨_ | ⟨z', r⟩, a, b⟩ := (PMF.mem_support_bind_iff ..).1 hy
  · rw [(PMF.mem_support_pure_iff ..).1 b] at e; cases e
  · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 b
    simp only [name, key _ _ _ _ c hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨picks s _ a _ rfl, rfl, r, a⟩
omit [Fintype Z] [∀ z, Nonempty (V z)] in
theorem desk_inv (side : Table RG) (once : Prop) (g : Table V) (serve : St → PMF (Out V P K)) (p : Asker RG V St Unit P α) :
    ∀ r ∈ (lawWith (desk side once g serve) p []).support, ∀ y ∈ r.2, y.2 ∈ (serve y.1).support := by
  refine lawWith_inv (Inv := fun l : Book V St P K => ∀ y ∈ l, y.2 ∈ (serve y.1).support) (fun x l i r hr => ?_) p (by simp)
  cases x with
  | prove s u =>
    simp only [desk] at hr
    split at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
    · obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact List.forall_mem_cons.2 ⟨hb, i⟩
  | _ => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
variable [Fintype K] [Nonempty K] [Nonempty Z] [∀ z, Fintype (V z)] {ν : (z : Z) → PMF (V z)}
structure Ok (ν : (z : Z) → PMF (V z)) : Prop where
  far : ∀ g g', (∀ z, ¬ D.I z → g z = g' z) → D.f g = D.f g'
  picks : ∀ s, ∀ y ∈ (D.pick s).support, ∀ x ∈ y, D.I x.1
  key : ∀ g s k r, ∀ y ∈ (D.f g s k r).support, y.key = some k
  law : ∀ z, D.I z → (ν z).map (D.read z) = unif K
/-- One value at two points is a collision of the oracle (Vrf.Select.selection, with t = 2). -/
theorem cross_le (ok : D.Ok ν) (side : Table RG) (once : Prop) {p : Asker RG V St Unit P α} {q d h n} (hp : Late.Plays 1 q d h p)
    (hn : Law.Calls (fun c => match c with | .prove .. => true | _ => false) p n) :
    mean (play side once (pi ν) D.named p) (fun r => ind (∃ z, Cross r.2 z)) ≤ .ofReal (Core.work q d (h + n + 1) ^ 2 * (1 / card K)) := by
  have run (g) : fixed g (p.serve (D.host side once) []) = lawWith (desk side once g (D.named g)) p [] := by
    rw [Late.fixed_serve]; congr 1; funext c l; exact D.fixed_host ok.far ..
  have := Select.tuples Unit Z Empty K (α × Book V St P (K × Z)) V (fun _ => Unit) ν (.pure ()) (fun _ => .closed) Qrom.all
    (fun z => decide (D.I z)) 2 ⟨fun _ => D.I, fun _ => D.read, fun _ => unif K⟩ (fun _ => {y | y 0 = y 1})
    (fun _ => Core.left (p.serve (D.host side once) [])) (fun _ r => ∃ z, Cross r.2 z) (fun r => epsilon (Cross r.2)) q d (h + n) (1 / card K)
    (fun _ z i => ⟨decide_eq_true i, fun y => by rw [ok.law z i]⟩) (fun _ => ⟨Quantum.Lifting.tabled_fixed .., ?_, fun g _ y hy t => ?_⟩)
    (by rw [mean_pure]; exact density ..)
  · rw [mean_pure, Select.passes, ← mean_ind_true, law_map, mean_map, Core.Proof.law_left, Env.law_random, Tape.lazy_eq_pi] at this
    simpa only [run, play, Nat.cast_add] using this
  · have := ((closed _ _ _ _ _ _).2 _ _ _ _ (D.counted side once hp hn)).2.2.2 (Z ⊕ Empty) (Two V fun _ => Unit)
      (fun x => call (R := Two V fun _ => Unit) (.inl x)) (Sum.elim Qrom.all Qrom.all) (Sum.elim (fun z => decide (D.I z)) fun _ => false) 1
      fun z => ⟨rfl, by cases e : decide (D.I z) <;> simp [e], fun _ => trivial⟩
    rwa [one_mul, one_mul] at this
  · rw [Env.closed, Env.law_fixed, Select.given, Math.fixed_via _ _ (Math.join g fun _ => ()) (fun c => by cases c <;> rfl),
      Math.fixed_left] at hy
    obtain ⟨a, k, b⟩ := epsilon_spec t
    choose x hx e using b
    have c (i) := D.named_key ok.picks ok.key (desk_inv _ _ _ _ _ _ (run g ▸ hy) _ (hx i)) (e i)
    refine ⟨fun i j e => ?_, fun i => (c i).1, (c 0).2.1.trans (c 1).2.1.symm⟩
    revert i j; simp only [Fin.forall_fin_two]; tauto
/-- A request spoils the book by its flag, by a point that was picked before, or by a collision. -/
theorem lost_le (ok : D.Ok ν) (side : Table RG) (once : Prop) {p : Asker RG V St Unit P α} {q d h n} (hp : Late.Plays 1 q d h p)
    (hn : Law.Calls (fun c => match c with | .prove .. => true | _ => false) p n) {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (flag : ∀ g s k r, mean (D.f g s k r) (fun y => ind y.flag) ≤ .ofReal η)
    (again : ∀ s s' z r, (once → s' ≠ s) → some (z, r) ∈ (D.pick s').support →
      mean (D.pick s) (fun y => ind (∃ x ∈ y, x.1 = z)) ≤ .ofReal δ) :
    lost (play side once (pi ν) D.serve p) ≤ n * η + n ^ 2 / 2 * δ + Core.work q d (h + n + 1) ^ 2 * (1 / card K) := by
  have a := spoils _ _ _ _ _ _ RG V side once (pi ν) D.named p n η δ hη hδ (by convert hn using 2)
    (fun g s => ?_) fun g s l new old => clash_le _ _ _ fun y hy ⟨k, z⟩ e => ?_
  · have b := ENNReal.toReal_le_of_le_ofReal (by positivity) (D.cross_le ok side once hp hn)
    refine le_trans ?_ (add_le_add a b)
    refine toReal_le_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _) ?_
    rw [← mean_add]
    simp only [play, mean_bind, lost_drop]
    exact mean_mono _ fun g _ => mean_mono _ fun r _ => (ind_mono bad_drop).trans (ind_or_le ..)
  · rw [named, mean_bind]
    refine mean_le _ fun y _ => ?_
    rcases y with _ | y
    · simp [ind]
    · exact (mean_map ..).trans_le (flag ..)
  · obtain ⟨-, -, r, hr⟩ := D.named_key ok.picks ok.key (old y hy) e
    refine le_trans ?_ (again s y.1 z r (new · y hy) hr)
    rw [named, mean_bind]
    refine mean_mono _ fun x _ => ?_
    rcases x with _ | x
    · simp [ind]
    · refine (mean_map ..).trans_le (mean_le _ fun c _ => ind_mono fun m => ⟨x, rfl, ?_⟩)
      obtain ⟨_, -, m⟩ := Option.map_eq_some_iff.1 m
      exact congrArg Prod.snd m
end Desk
end Vrf.Vole.Meet
