import Vrf.Ring.Quantum.Witness.Trial
import Vrf.Ring.Witness.AnyKeyToy
/-! # Witnesses, broken schemes and pins for parts 1 and 2 against quantum queries -/
noncomputable section
namespace Vrf.Ring.Owned.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Vrf.Ring.Scheme Vrf.Ring.Witness
open Vrf.Vole (val fixed_eq_val)
open scoped ENNReal
variable (f : Bool → Option Unit → Bool) (loose lax : Prop)

/-- Each list is a ring. -/
def anyList : (toy f loose lax).Listed := ⟨some, fun _ _ e _ => by cases e; rfl, fun _ _ => .pure (), fun _ _ _ _ e m => by cases e; exact .inr m⟩
abbrev mute : Env (toy f loose lax).Z (toy f loose lax).RZ := .fixed fun _ => ()
abbrev ring := (anyList f loose lax).vrf Bool
abbrev world := (toy f loose lax).upon (mute f loose lax) Bool
variable {f loose lax}
/-- A proof by the key `k` of the value `v` for the ring `g`. -/
abbrev claim (g : List Bool) (v k : Bool) : (ring f loose lax).Claim := (g, (), (), some (v, k))
abbrev some₀ : (toy f loose lax).St × (toy f loose lax).Pf := (⟨[], (), (), true⟩, true)
abbrev Hands (f loose lax) := Prog _ ((toy f loose lax).Hashes Bool) (List (ring f loose lax).Claim)
abbrev lie (f loose lax) (A : Hands f loose lax) := (toy f loose lax).lies (outerHash Unit Bool Bool) (mute ..) ((anyList ..).liar some₀ A)
abbrev twins (f loose lax) (B) := twin (toy f loose lax).F (Scheme.side (Y := Bool) (mute f loose lax)) B
abbrev same : Bool → Option Unit → Bool := fun k _ => k
/-- Both keys have one public key, or one value. -/
abbrev onePk : Bool → Option Unit → Bool := fun k a => a.isNone || k
abbrev oneValue : Bool → Option Unit → Bool := fun k a => a.isSome || k

theorem plain : (toy f loose lax).Plain := ⟨fun _ _ => trivial, fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩
theorem read : (anyList f False lax).Read := ⟨fun _ _ _ _ h => h.resolve_left id, fun _ _ _ _ _ a b e => by cases a; cases b; exact e⟩
def kit (f : Bool → Option Unit → Bool) (lax : Prop) : AnyKey .none Bool Unit Unit Bool := ⟨toy f False lax, anyList .., mute .., read, plain, (Quantum.Lifting.mixtures.1 _ _ _).1 _⟩
theorem pr_never {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (h : Leaves Not p) : E.law p True = 0 :=
  (Env.law_true _ _).trans (le_zero_iff.1 (mean_le _ fun s _ => mean_le _ fun r hr => (ind_neg (lawWith_leaves h s r hr)).le))
theorem sound : (toy f loose False).QSound (mute ..) fun _ _ _ => 0 := fun _ _ _ B _ _ _ _ _ =>
  le_of_eq (congrArg ENNReal.toReal (pr_never _ (Hop.leaves_bind (Hop.leaves_true _) fun x _ => by
    exact fun u => u.2 ⟨x.2, (@of_decide_eq_true _ (_) u.1).resolve_left id⟩)))
theorem lie_zero (A : Hands f loose False) : lie f loose False A = 0 := congrArg ENNReal.toReal (pr_never _ (Hop.leaves_bind (Hop.leaves_true _)
  fun x _ => by exact fun u => u.2 ⟨x.2, (@of_decide_eq_true _ (_) u.1).resolve_left id⟩))
theorem twins_eq (B) : twins f loose lax B = ((Core.beside (.fixed (World.none.g ())) (Scheme.side (Y := Bool) (mute f loose lax))).law
    ((fun l => ∃ c ∈ l, ∃ k k', k ≠ k' ∧ f k c.1 = c.2 ∧ f k' c.1 = c.2) <$> B) True).toReal :=
  congrArg (fun p : PMF Prop => (p True).toReal) (PMF.pure_bind () _)
theorem twin_zero {B} {P : Option Unit → Prop} (h : ∀ a, P a → Injective (f · a)) (l : Leaves (fun l : List (Option Unit × Bool) => ∀ c ∈ l, P c.1) B) :
    twins f loose lax B = 0 :=
  (twins_eq B).trans (congrArg ENNReal.toReal (pr_never _ (Hop.leaves_bind l
    fun _ hl => by exact fun ⟨c, m, _, _, ne, e, e'⟩ => ne (h _ (hl c m) (e.trans e'.symm)))))
theorem twin_same (B) : twins same loose lax B = 0 :=
  twin_zero (P := fun _ => True) (fun _ _ _ _ => id) (by simpa only [implies_true] using Hop.leaves_true B)
/-- The tables, with H as the outer hash. -/
def tab (H : Unit × Bool → Bool) : Table ((toy f loose lax).Hashes Bool) | .inl (.inl z) => z.elim | .inl (.inr _) => () | .inr a => H a
def values : (Unit × Bool → Bool) ≃ Bool × Bool :=
  ⟨fun T => (T ((), true), T ((), false)), fun u z => if z.2 then u.1 else u.2, fun _ => funext fun | (_, true) | (_, false) => rfl, fun _ => rfl⟩
theorem world_pr (p : Prog _ _ Prop) (φ : (Unit × Bool → Bool) → Prop) (h : ∀ H, fixed (tab H) p = .pure (φ H)) :
    (world f loose lax).Pr p = four fun u => φ (values.symm u) := by
  rw [← two_bits, Env.Pr, upon_law, PMF.pure_bind, Scheme.side, ← law_fill, outerHash, random_unif, ← mean_ind_true, mean_bind]
  refine congrArg ENNReal.toReal (congrArg₂ mean (by congr!) (funext fun H => ?_))
  rw [Math.fixed_fill, Math.fixed_via _ _ (tab H) fun | .inl (.inl z) => z.elim | .inl (.inr _) | .inr _ => rfl, h, mean_pure]
theorem check_eq (H g v k) : val (tab H) ((ring f loose lax).check (claim g v k)) =
    if lax ∨ (loose ∨ f k none ∈ g) ∧ f k (some ()) = v then some (H ((), v)) else none :=
  ((anyList ..).check_val (ω := ()) (funext nofun) _).trans (if_congr decide_eq_true_iff rfl rfl)
theorem reaches_eq (Φ : QGoal Unit Bool Bool Unit Unit) (l : List (List Bool × Bool × Bool)) :
    (anyList f loose lax).reaches (mute ..) coin Φ (.ret (l.map fun c => claim c.1 c.2.1 c.2.2)) = four fun u => Φ [] (l.filterMap fun c =>
      if lax ∨ (loose ∨ f c.2.2 none ∈ c.1) ∧ f c.2.2 (some ()) = c.2.1 then some ⟨c.1, (), values.symm u ((), c.2.1)⟩ else none) :=
  world_pr (f := f) (loose := loose) (lax := lax) _ (fun H => Φ [] (l.filterMap fun c : List Bool × Bool × Bool =>
      if lax ∨ (loose ∨ f c.2.2 none ∈ c.1) ∧ f c.2.2 (some ()) = c.2.1 then some ⟨c.1, (), H ((), c.2.1)⟩ else none)) fun H => by
    rw [Listed.judged, run_bind, Math.fixed_map, Math.fixed_seq]
    refine (congrArg _ (PMF.pure_bind ..)).trans ?_
    rw [Math.fixed_map, fixed_eq_val _ ((anyList ..).outputs_plain plain _), Listed.outputs_val, PMF.pure_map, PMF.pure_map, List.filterMap_map]
    refine congrArg (fun k => PMF.pure (Φ [] (l.filterMap k))) (funext fun c => (congrArg _ (check_eq ..)).trans ?_)
    split_ifs <;> rfl
theorem empty_wrong (v k) : (ring f loose lax).wrong (world ..) ((toy ..).truth Bool plain.F) (fun _ => .ret [claim [] v k]) =
    if lax ∨ loose ∧ f k (some ()) = v then 1 else 0 := by
  rw [Core.Ring.wrong, world_pr _ (fun _ => lax ∨ loose ∧ f k (some ()) = v) fun H => ?_]
  · unfold four; split_ifs <;> norm_num
  change fixed _ ((ring f loose lax).check (claim [] v k) >>= _ >>= _) = _
  rw [Math.fixed_seq, Math.fixed_seq, fixed_eq_val _ ((anyList ..).check_plain plain _), check_eq]
  simp [Core.anyOf, or_iff_not_imp_left]

/-- **The premises hold together.** In the sound toy scheme both errors vanish, an honest claim is accepted with its output, and claims by an
unlisted key or of a false value are refused. -/
theorem sound_kit : (kit same False).Bounds (fun _ _ _ => 0) 0 ∧ (∀ A : Hands same False False, lie _ _ _ A = 0) ∧
    (∀ B, twins same False False B = 0) ∧
    (anyList same False False).reaches (N := Unit) (mute ..) coin (fun _ l => l.length = 1) (.ret [claim [true] true true]) = 1 ∧
    (anyList same False False).reaches (mute ..) coin hit (.ret [claim [true] true true]) = 1 / 2 ∧
    (anyList same False False).reaches (N := Unit) (mute ..) coin (fun _ l => l ≠ []) (.ret [claim [true] false false]) = 0 ∧
    (anyList same False False).reaches (N := Unit) (mute ..) coin (fun _ l => l ≠ []) (.ret [claim [true] false true]) = 0 := by
  refine ⟨qAnyKey _ _ _ _ _ _ _ _ ⟨some₀⟩ sound fun _ _ => trivial, lie_zero, twin_same, (reaches_eq _ [(_, _, _)]).trans ?_,
    (reaches_eq _ [(_, _, _)]).trans ?_, (reaches_eq _ [(_, _, _)]).trans ?_, (reaches_eq _ [(_, _, _)]).trans ?_⟩ <;>
    simp [four, values, qhitsAll] <;> norm_num
/-- **A verifier that accepts all** loses, and the liar wins. -/
theorem lax_kit : let A : Unit → Hands same False True := fun _ => .ret [claim [] true true]
    (ring same False True).wrong (world same False True) ((toy same False True).truth Bool plain.F) A = 1 ∧ twins same False True ((anyList same False True).keysOf (A ())) = 0 ∧ lie same False True (A ()) = 1 := by
  intro A
  have := (qUnique _ _ _ _ _ Bool (kit same True) some₀ A).1
  have w := (empty_wrong (f := same) (loose := False) (lax := True) true true).trans (if_pos (.inl trivial))
  exact ⟨w, twin_same _, le_antisymm (Env.pr_le_one ..) (w.ge.trans (this.trans_eq ((congrArg (_ + ·) (twin_same _)).trans (add_zero _))))⟩
/-- **A ring in which unlisted keys have paths** loses while both errors vanish, so the verifier must read the ring. -/
theorem loose_kit : let A : Unit → Hands same True False := fun _ => .ret [claim [] true true]
    (ring same True False).wrong (world same True False) ((toy same True False).truth Bool plain.F) A = 1 ∧ twins same True False ((anyList same True False).keysOf (A ())) = 0 ∧ lie same True False (A ()) = 0 :=
  ⟨(empty_wrong ..).trans (if_pos (.inr ⟨trivial, rfl⟩)), twin_same _, lie_zero _⟩
/-- **Two keys under one public key** give more outputs than keys, and the lister of keys wins. -/
theorem shared_kit : let A : Unit → Hands onePk False False := fun _ => .ret [claim [true] true true, claim [true] false false]
    (ring onePk False False).exceeds (world onePk False False) A = 1 / 2 ∧ lie onePk False False (A ()) = 0 ∧ twins onePk False False ((anyList onePk False False).keysOf (A ())) = 1 := by
  refine ⟨?_, lie_zero _, ?_⟩
  · rw [Core.Ring.exceeds, world_pr _ (fun H => H ((), true) ≠ H ((), false)) fun H => ?_]
    · simp [four, values]; norm_num
    change fixed _ (List.mapM _ _ >>= _) = _
    rw [Math.fixed_seq, Math.fixed_mapM _ _ _ _ fun c _ => fixed_eq_val _ ((anyList onePk False False).check_plain plain c), PMF.pure_bind]
    refine congrArg PMF.pure ?_
    simp only [List.map]
    erw [check_eq, check_eq]
    by_cases e : H ((), true) = H ((), false) <;> simp [e]
  · refine (twins_eq _).trans ((congrArg (fun p : PMF Prop => (p True).toReal) (Env.law_pure ..)).trans ?_)
    rw [← mean_ind_true, mean_pure, ind_pos ⟨(none, true), List.mem_cons_self, true, false, nofun, rfl, rfl⟩]; rfl
/-- **One value for two public keys** ties their outputs. No player does so, and the keys alone show no twin, so the values must be listed. -/
theorem tied_kit : let A : (anyList oneValue False False).QOwner Bool Unit Unit := .ret [claim [true] true true, claim [false] true false]
    let A' := Prod.fst <$> A.run coin
    (anyList oneValue False False).reaches (mute oneValue False False) coin equal A = 1 ∧ qtrial (Scheme.side (mute oneValue False False)) coin equal ((anyList oneValue False False).player A) ≤ 1 / 2 ∧ lie oneValue False False A' = 0 ∧
    twins oneValue False False ((anyList oneValue False False).keysOf A') = 0 ∧ 1 / 2 ≤ twins oneValue False False ((anyList oneValue False False).pairsOf A') := by
  intro A A'
  have r : (anyList oneValue False False).reaches (mute oneValue False False) coin equal A = 1 := (reaches_eq _ [(_, _, _), (_, _, _)]).trans (by simp [four, equal]; norm_num)
  have t := equal_le (side_tabled (Y := Bool) _ (kit oneValue False).tabled) ((anyList oneValue False False).player A)
  have := qUnbiased _ _ _ _ _ Bool _ _ (kit oneValue False) some₀ coin equal A
  have z := lie_zero (f := oneValue) (loose := False) A'
  refine ⟨r, t, z, twin_zero (P := (· = none)) (by rintro _ rfl _ _ e; exact e) fun c m => ?_, ?_⟩
  · obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
  · change _ ≤ _ + lie oneValue False False A' + twins oneValue False False _ at this
    erw [r, z] at this; linarith!
/-- Pins for the reductions: the listers name the keys of rings and the values, and the player asks O at the key that holds a value. -/
theorem reduction_pins : (anyList same False False).keysOf (.ret [claim [true] false true, ([false], (), (), none)] : Hands ..) = .ret [(none, true)] ∧
    (anyList same False False).pairsOf (.ret [claim [true] false true] : Hands ..) = .ret [(none, true), (some (), false)] ∧
    (∀ v, asPlayer (S := toy same False False) (Y := Bool) (N := Unit) (B := Unit) () (.inl (.inr ((), v))) = .ask (.inl (.inr (v, ()))) .ret) ∧
    asPlayer (S := toy oneValue False False) (Y := Bool) (N := Unit) (B := Unit) () (.inl (.inr ((), false))) =
      .ask (.inl (.inl (.inr ((), false)))) .ret := by
  refine ⟨rfl, rfl, fun v => ?_, ?_⟩
  · have c (pk) : (toy same False False).chosen () pk = some pk :=
      have e : ∃ k, ((toy same False False).F k none).val () = pk := ⟨pk, rfl⟩
      (dif_pos e).trans (congrArg some e.choose_spec)
    have e : ∃ pk, ∃ k ∈ (toy same False False).chosen () pk, ((toy same False False).F k (some ())).val () = v := ⟨v, v, c v, rfl⟩
    obtain ⟨k, a, b⟩ := e.choose_spec
    rw [asPlayer, Scheme.holder, dif_pos e, Option.some.inj ((c _).symm.trans a), show k = v from b]; rfl
  · rw [asPlayer, Scheme.holder, dif_neg (by rintro ⟨_, _, -, e⟩; cases e)]; rfl
/-- Pins for the marks, the side world and the player. -/
theorem mark_pins {W : Ideal.World} {K X M V Y N B : Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed)
    (o z p a m E₀) : (onWorld (S := S) o (.inl (.inl z)) = o z ∧ onWorld (S := S) o (.inl (.inr p)) = false ∧ onWorld (S := S) o (.inr a) = false) ∧
    (onProof (S := S) (.inl (.inl z)) = false ∧ onProof (S := S) (.inl (.inr p)) = true ∧ onProof (S := S) (.inr a) = false) ∧
    (onLast (E := N) (.inl (.inl p) : (S.Z ⊕ X × V) ⊕ N) = false ∧ onLast (G := S.Z) (E := N) (.inl (.inr a)) = true ∧
      onLast (G := S.Z) (P := X × V) (.inr m : _ ⊕ N) = false) ∧
    Scheme.side (S := S) (Y := Y) E₀ = Core.beside E₀ (.random fun _ : X × V => unif Y) ∧
    L.player (Y := Y) (N := N) (B := B) (.ret []) = .draw W.μ fun _ => .ret [] :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
/-- Bias by choice of key: one claim hits a set of density 1/2 with chance 1/2, so the verifier's call counts. -/
theorem hits_pin : (ring same False False).hits (world ..) (fun _ => {true}) (fun _ => .ret (claim [true] true true)) = 1 / 2 := by
  rw [Core.Ring.hits, world_pr _ (fun H => H ((), true) = true) fun H => ?_]
  · simp [four, values]; norm_num
  change fixed _ ((ring same False False).check (claim [true] true true) >>= _) = _
  rw [Math.fixed_seq, fixed_eq_val _ ((anyList ..).check_plain plain _), check_eq]; simp
instance : Nonempty (AnyKey .none Bool Unit Unit Bool) := ⟨kit same False⟩
end Vrf.Ring.Owned.Witness
