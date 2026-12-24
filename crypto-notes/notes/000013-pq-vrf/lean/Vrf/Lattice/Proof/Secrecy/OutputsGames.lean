import Vrf.Lattice.Proof.Secrecy.OutputsDigits
import Vrf.Lattice.Proof.Lifts.Sim
import Vrf.Core.Proof.Lifts
import Vrf.Math.Apart
import Vrf.Math.Tables
import Vrf.Qrom.Hide
import Vrf.Qrom.Played
/-! # Step 7 as a pair of games that differ at H(2, digits) of unopened inputs -/
noncomputable section
namespace Vrf.Lattice.Secrecy.Out
open Classical Common Core Quantum Streams Qrom Claims Function
variable (P : Params)

/-- The honest code's own calls of the hash, the attacker's under the key pk, an output, and the scalars of an input. -/
inductive Call | plain (p : Bytes) | att (pk p : Bytes) | out (x : Input) | val (x : Input)
abbrev Call.Reply : Call → Type | .plain _ => P.Stream | .att .. => P.Stream | .out _ => Output | .val _ => Value P
def plain (p : Bytes) : Prog Call (Call.Reply P) P.Stream := call (R := Call.Reply P) (.plain p)
def core [NeZero P.q] : Code (Fin 1 → Bytes) (Reply P) Prop Unit (Call.Reply P) Prop where
  σ := Public P × Notes P
  first _ := (fun k => (fun _ => k.pk, k, [], [])) <$> (uniformKey P).via (plain P)
  host
    | .inl p, s => (·, s) <$> lookup (fun p => call (R := Call.Reply P) (.att s.1.pk p)) s.2 p
    | .inr (.output e), s => (fun y => (some y, s)) <$> call (R := Call.Reply P) (.out e.2)
    | .inr (.act (.prove _ x rnd)), s => do
      let w ← call (R := Call.Reply P) (.val x)
      (fun r => (r.1, s.1, r.2)) <$> (simProve call (fun _ => pure (claimOf P (lift P w))) s.1 x rnd s.2 : Hashing P _).via (plain P)
    | .inr (.act (.corrupt _)), s => pure (none, s)
    | .inr (.peek e), _ => e.elim
  last a _ := pure a

/-- The scalars, the hash and the outputs. -/
abbrev Tabs : Input ⊕ Bytes ⊕ Input → Type := Two (fun _ => Value P) (Two (fun _ => P.Stream) fun _ => Output)
def laws : (z : Input ⊕ Bytes ⊕ Input) → PMF (Tabs P z) :=
  Vrf.Core.Proof.twoLaws (fun _ => unif (Value P)) (Vrf.Core.Proof.twoLaws (fun _ => unif P.Stream) fun _ => unif Output)
def H (p : Bytes) : Prog _ (Tabs P) P.Stream := call (R := Tabs P) (.inr (.inl p))
def W (x : Input) : Prog _ (Tabs P) (Value P) := call (R := Tabs P) (.inl x)
def Y (x : Input) : Prog _ (Tabs P) Output := call (R := Tabs P) (.inr (.inr x))
def named (pk p : Bytes) : Option Input := inputOf P pk 2 (fun x => p.drop (hashIn P pk x 2 []).length) p
def point (pk : Bytes) (x : Input) (w : Value P) : Bytes := hashIn P pk x 2 (digits P (lift P w))
/-- The hash, set to match the output at the inputs that op names. -/
def hash2 (op : Input → Prop) (pk p : Bytes) : Prog _ (Tabs P) P.Stream := match named P pk p with
  | none => H P p
  | some x => if op x then do
      let w ← W P x; let σ ← H P p
      if p = point P pk x w then overBytes σ <$> Y P x else pure σ
    else H P p
def answer (b : Bool) : (c : Call) → Set Input → Prog _ (Tabs P) (c.Reply P × Set Input)
  | .plain p, s => (·, s) <$> H P p
  | .att pk p, s => (·, s) <$> hash2 P (fun x => b ∨ x ∈ s) pk p
  | .out x, s => (·, s) <$> Y P x
  | .val x, s => (·, insert x s) <$> W P x
@[reducible] def games : Games (Call.Reply P) (Tabs P) where
  σ := Set Input
  start := pure ∅
  host := answer P
  hit
    | s, .att pk p => match named P pk p with
      | none => pure False
      | some x => (fun w => x ∉ s ∧ p = point P pk x w) <$> W P x
    | _, _ => pure False
def oracle : Call → Bool | .val _ => false | _ => true
def counts : Call → Bool | .att .. => true | _ => false
variable {P}

theorem noDraw_hash2 (op pk p) : NoDraw (hash2 P op pk p) := by
  unfold hash2; split
  · exact fun _ => trivial
  · split_ifs
    · intro w σ; show NoDraw (if _ then _ else _); split_ifs
      exacts [fun _ => trivial, trivial]
    · exact fun _ => trivial
theorem noDraw_hit (s c) : NoDraw ((games P).hit s c) := by
  cases c <;> try exact trivial
  dsimp only; split
  exacts [trivial, fun _ => trivial]
theorem ok : (games P).Ok oracle counts := by
  refine ⟨fun b c s a => ?_, noDraw_hit, fun g c s u => ?_⟩
  · cases c
    exacts [⟨H P _, fun _ => trivial, rfl⟩, ⟨_, noDraw_hash2 .., rfl⟩, ⟨Y P _, fun _ => trivial, rfl⟩, nomatch a]
  · rcases c with _ | ⟨pk, p⟩ | _ | _ <;> try rfl
    replace u := u.resolve_left fun v => v.2 rfl
    simp only [answer, hash2] at u ⊢
    cases e : named P pk p with
    | none => rfl
    | some x =>
      simp only [e] at u
      by_cases m : x ∈ s
      · simp only [m, or_true]
      · have : p ≠ point P pk x (g (.inl x)) := fun n => by
          have : (PMF.pure (x ∉ s ∧ p = point P pk x (g (.inl x))) : PMF Prop) = .pure False := u
          exact cast ((PMF.mem_support_pure_iff _ _).1 (this ▸ (PMF.mem_support_pure_iff _ _).2 rfl)) ⟨m, n⟩
        simp only [m, true_or, if_true, Bool.false_eq_true, false_or, if_false]
        show fixed g ((if _ then _ else _ : Prog _ _ P.Stream).bind _) = _
        rw [if_neg this]; rfl
def cell : Call → Input ⊕ Bytes ⊕ Input
  | .att pk p => (named P pk p).elim (.inr (.inl [])) .inl
  | _ => .inr (.inl [])
def shown (s : Set Input) : Input ⊕ Bytes ⊕ Input → Prop | .inl x => x ∈ s | _ => True
theorem drop_hashIn (pk x t d) : (hashIn P pk x t d).drop (hashIn P pk x t []).length = d := by
  rw [show hashIn P pk x t d = hashIn P pk x t [] ++ d by simp [hashIn, xofIn], List.drop_left]
theorem leaves_mono {Z α : Type} {V : Z → Type} {A B : α → Prop} (i : ∀ a, A a → B a) : ∀ {p : Prog Z V α}, Leaves A p → Leaves B p
  | .ret a, h => i a h
  | .draw .., h => fun b => leaves_mono i (h b)
  | .ask .., h => fun b => leaves_mono i (h b)
theorem hidden' (h : P.Sized) : (games P).Hidden (.random (laws P)) oracle counts (2⁻¹ ^ (P.m * P.β)) := by
  refine hidden.2.2 _ _ _ _ _ _ (cell (P := P)) shown _ _ _ (by positivity) noDraw_hit (fun _ m => nomatch m) (fun c s => ?_)
    (fun g s c _ o m => ?_) fun g s c _ o => ?_
  · suffices Leaves (fun r => ∀ z, z ∈ r.2 ∨ shown s z → shown r.1.2 z) (logged ((games P).host false c s)) from
      leaves_mono (fun r u x => u _) this
    have one (p) : Leaves (fun r => ∀ z, z ∈ r.2 ∨ shown s z → shown r.1.2 z) (logged ((·, s) <$> H P p)) := by
      rintro σ z (m | m)
      · obtain rfl := List.mem_singleton.1 m; trivial
      · exact m
    rcases c with p | ⟨pk, p⟩ | x | x
    · exact one p
    · simp only [answer, hash2, Bool.false_eq_true, false_or]
      split
      · exact one p
      · split_ifs with m
        · intro w σ
          show Leaves _ (_ <$> _ <$> logged ((if _ then _ else _ : Prog _ _ P.Stream).bind _))
          split_ifs
          · rintro y z (n | n)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at n
              rcases n with rfl | rfl | rfl <;> first | exact m | trivial
            · exact n
          · rintro z (n | n)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at n
              rcases n with rfl | rfl <;> first | exact m | trivial
            · exact n
        · exact one p
    · rintro σ z (m | m)
      · obtain rfl := List.mem_singleton.1 m; trivial
      · exact m
    · rintro σ z (m | m)
      · obtain rfl := List.mem_singleton.1 m; exact Set.mem_insert ..
      · rcases z with z | z
        exacts [Set.mem_insert_of_mem _ m, trivial]
  · rcases c with _ | ⟨pk, p⟩ | _ | _ <;> try rfl
    simp only [cell] at m ⊢
    cases e : named P pk p with
    | none => rfl
    | some x => rw [e] at m; exact congrArg PMF.pure (eq_false fun n => n.1 m)
  · rcases c with _ | ⟨pk, p⟩ | _ | _ <;> try cases o
    simp only [cell]
    cases named P pk p with
    | none => exact mean_le _ fun _ _ => by simp [pure]
    | some x =>
      refine le_trans (mean_mono _ fun v _ => ?_) (digits_share h (p.drop (hashIn P pk x 2 []).length))
      refine ((mean_ind_true _).symm.trans (mean_pure _ ind)).trans_le (ind_mono fun n => ?_)
      have := n.2.trans (congrArg (point P pk x) Vrf.Core.Proof.up_self)
      rw [this]; exact drop_hashIn ..
theorem event (E) (p : Prog _ (Call.Reply P) Prop) : (games P).event E oracle p = 0 := by
  have : (games P).watch oracle = (games P).watch all := by funext c u; cases c <;> rfl
  rw [Games.event, this]; exact event_all _ E p
theorem replies : ∀ c, Nonempty (Reply P c)
  | .inl _ | .inr (.output _) | .inr (.act (.prove ..)) | .inr (.act (.corrupt _)) | .inr (.peek _) => inferInstance
theorem free {α : Type} (p : Hashing P α) : Law.Calls counts (p.via (plain P)) 0 := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
variable [NeZero P.q]
theorem counted {D q d h} (f : Played Sum.isLeft Sum.isLeft 1 q d h D) : Counted oracle counts 1 q d h ((core P).run D ()) := by
  have := replies (P := P)
  have := playing.2.1 _ _ _ _ _ _ _ _ D (core P) _ _ oracle counts 1 q d h 1 0 0 0 f
    (fun | .inl _, s, _ => ⟨_, Lifts.lookup_reads (k := 1) (H := fun p => call (R := Call.Reply P) (.att s.1.pk p)) ⟨rfl, le_rfl, fun _ => trivial⟩ s.2, rfl⟩)
    (fun _ => Law.spends_of_calls (Law.calls_map.2 (free _)) le_rfl fun y _ _ => Vrf.Core.Proof.own_zero (fun
      | .inl _, _, n => (n rfl).elim
      | .inr (.output _), _, _ => ⟨le_rfl, fun _ => trivial⟩
      | .inr (.act (.prove ..)), _, _ => ⟨le_rfl, fun _ => Law.calls_map.2 (free _)⟩
      | .inr (.act (.corrupt _)), _, _ => trivial) _ _) fun _ _ => trivial
  simpa using (playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this |>.1 ()
def chance (P : Params) [NeZero P.q] (D : Player P Prop) (b : Bool) : ℝ :=
  (games P).chance (.random (laws P)) b ((core P).run D ()) fun r _ => pure r
theorem close (h : P.Sized) {D q d n} (f : Played Sum.isLeft Sum.isLeft 1 q d n D) :
    |chance P D true - chance P D false| ≤ gain q d n (2⁻¹ ^ (P.m * P.β)) := by
  have := (hides.1 _ _ _ _ _ (games P) _ _ (fun r _ => pure r) _ _ 1 q d n _ (by positivity)
    (Vrf.Core.Proof.whole_tabled (Vrf.Core.Proof.whole_random _) _) ok (hidden' h) (counted f)).1.1
  rw [event, Nat.cast_one, one_mul, add_zero, add_comm] at this
  exact this
end Vrf.Lattice.Secrecy.Out
