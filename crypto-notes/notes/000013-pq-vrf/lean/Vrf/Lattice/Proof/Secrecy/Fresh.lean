import Vrf.Lattice.Proof.Secrecy.Plan
import Vrf.Lattice.Proof.Streams.Main
import Vrf.Core.Proof.Tables
import Vrf.Math.Once
/-! # Step 1, second half: noted answers, fresh coins and ideal secrets -/
noncomputable section
namespace Vrf.Lattice.Secrecy
open Classical Common Core Quantum Streams ReadOnce
variable {P : Params} {G G' : Type} {RG : G → Type} {RG' : G' → Type}

/-! ## The honest code under other oracles -/
theorem untilBody_via (f : (x : G) → Prog G' RG' (RG x)) (t : ℕ → Prog G RG (Verdict P)) (l : List ℕ) :
    (untilBody t l).via f = untilBody (fun a => (t a).via f) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [untilBody, via_bind, via_ite, via_map, via_pure, ih]
theorem honest_via (f : (x : G) → Prog G' RG' (RG x)) (H : Bytes → Prog G RG P.Stream) (att) (memo first) (D : Player P Prop) :
    ((honest H att memo first).run D ()).via f =
      (honest (fun p => (H p).via f) (fun r rnd a => (att r rnd a).via f) memo (first.via f)).run D () := by
  simp only [Code.run, via_bind, via_serve]
  congr 1
  · exact via_map ..
  funext y
  congr 2
  funext c s
  rcases c with p | e | (⟨i, x, rnd⟩ | i) | e
  · exact via_map ..
  · simp only [honest, via_bind, via_pure]
  · simp only [honest]
    split
    · rfl
    · simp only [via_map, proveBy, via_bind]
      congr 2; funext σ
      split
      · rfl
      · simp only [via_bind, via_pure, untilBody_via]
  · rfl
  · exact e.elim

/-! ## Noted answers -/
theorem noDraw_untilBody {t : ℕ → Prog G RG (Verdict P)} (h : ∀ a, NoDraw (t a)) (l : List ℕ) : NoDraw (untilBody t l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine Hop.noDraw_bind (h a) fun v => ?_
    split
    exacts [trivial, Hop.noDraw_map _ ih]
theorem fixed_memo (g : (x : G) → RG x) {H : Bytes → Prog G RG P.Stream} {att} (hH : ∀ p, NoDraw (H p))
    (ha : ∀ r rnd a, NoDraw (att r rnd a)) (first) (D : Player P Prop) :
    fixed g ((honest H att false first).run D ()) = fixed g ((honest H att true first).run D ()) := by
  have pb k x rnd : NoDraw (proveBy H att k x rnd) := Hop.noDraw_bind (hH _) fun σ => by
    dsimp only
    generalize List.range 4096 = l
    split
    exacts [trivial, Hop.noDraw_bind (noDraw_untilBody (fun _ => ha ..) _) fun _ => trivial]
  have ev {α β : Type} {p : Prog G RG α} (h : NoDraw p) (f : α → β) : fixed g (f <$> p) = .pure (f (Hop.eval g p)) := by
    rw [Hop.fixed_eval g (Hop.noDraw_map f h), Hop.eval_map]
  have run (m : Bool) : (honest H att m first).run D () = first >>= fun k =>
      Prod.fst <$> (D fun _ => k.1.pk).serve (honest H att m first).host (k, []) := by
    simp only [Code.run, honest, bind_map_left, bind_pure_comp]
  rw [run, run, Hop.fixed_bind, Hop.fixed_bind]
  refine congrArg _ (funext fun k => fixed_serve g (I := fun s t => s.1 = t.1 ∧
    ∀ e ∈ t.2, Hop.eval g (proveBy H att t.1 e.1.1 e.1.2) = e.2) ?_ _ ⟨rfl, by simp⟩)
  rintro c ⟨k, l⟩ ⟨_, l'⟩ ⟨rfl, i⟩
  rcases c with p | e | (⟨j, x, rnd⟩ | j) | e
  · exact ⟨_, _, _, ev (hH p) _, ev (hH p) _, rfl, i⟩
  · have n (s : Key P × Memo P) : NoDraw ((honest H att true first).host (.inr (.output e)) s) :=
      Hop.noDraw_bind (hH _) fun _ => Hop.noDraw_bind (hH _) fun _ => trivial
    refine ⟨(Hop.eval g ((honest H att true first).host (.inr (.output e)) (k, l))).1, (k, l), (k, l'), (Hop.fixed_eval g (n (k, l))).trans ?_, (Hop.fixed_eval g (n (k, l'))).trans ?_, rfl, i⟩ <;>
      simp only [honest, Hop.eval_bind, Hop.eval_pure]
  · cases f : l'.find? (·.1 = (x, rnd)) with
    | none =>
      refine ⟨_, _, (k, _ :: l'), ev (pb k x rnd) _, by simp only [honest, if_true, f]; exact ev (pb k x rnd) _, rfl, ?_⟩
      rintro e (_ | ⟨_, he⟩)
      exacts [rfl, i e he]
    | some e =>
      have a : e.1 = (x, rnd) := by simpa using List.find?_some f
      have b := i e (List.mem_of_find?_eq_some f)
      rw [a] at b
      exact ⟨_, _, (k, l'), ev (pb k x rnd) _, by simp only [honest, if_true, f]; rw [b]; rfl, rfl, i⟩
  · exact ⟨_, _, _, rfl, rfl, rfl, i⟩
  · exact e.elim

/-! ## Each cell is read once -/
variable (rule : Rule)
abbrev plain (p : Bytes) : Prog _ (Celled P) P.Stream := call (R := Celled P) (.inl p)
abbrev celled (r : Walk.Request P) (rnd : Seed) (a : ℕ) : Prog _ (Celled P) (Verdict P) := do
  tryOn plain rule r (← call (R := Celled P) (.inr (some (r.2.pk, r.2.x, rnd, a))))
theorem once_untilBody (r : Walk.Request P) (rnd : Seed) (l : List ℕ) (hl : l.Nodup) (S : Set Cell)
    (hS : ∀ a ∈ l, some (r.2.pk, r.2.x, rnd, a) ∉ S) :
    Once (fun _ S' => ∀ c ∈ S', c ∈ S ∨ ∃ a, c = some (r.2.pk, r.2.x, rnd, a)) (untilBody (celled rule r rnd) l) S := by
  induction l generalizing S with
  | nil => exact fun _ => .inl
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have new : ∀ c ∈ insert (some (r.2.pk, r.2.x, rnd, a)) S, c ∈ S ∨ ∃ a, c = some (r.2.pk, r.2.x, rnd, a) := by
      rintro c (rfl | h)
      exacts [.inr ⟨a, rfl⟩, .inl h]
    refine Once.bind ⟨hS a (by simp), fun s σ => ?_⟩
    show ReadOnce.Once _ (ite _ _ _) _
    split
    · exact new
    · refine Once.map ((ih hl.2 _ ?_).mono fun _ S' h c hc => (h c hc).elim (new c) .inr)
      rintro b hb (e | e)
      · obtain rfl : b = a := by simpa using e
        exact hl.1 hb
      · exact hS b (by simp [hb]) e
theorem once_run (first : P.Stream → Hashing P (Key P)) (D : Player P Prop) :
    Once (fun _ _ => True) ((honest plain (celled rule) true
      (call (R := Celled P) (.inr none) >>= fun s => left (first s))).run D ()) ∅ := by
  refine Once.bind (Once.map (Once.bind ⟨id, fun s => (free_left _).once fun k => Once.bind ((Once.serve
    (I := fun s S => ∀ pk x rnd a, some (pk, x, rnd, a) ∈ S → ∃ e ∈ s.2, e.1 = (x, rnd)) ?_ _ (by simp)).mono fun _ _ _ => trivial)⟩))
  rintro c ⟨k, l⟩ S i
  rcases c with p | e | (⟨j, x, rnd⟩ | j) | e
  · exact fun _ => i
  · exact fun _ _ => i
  · simp only [honest, if_true]
    cases f : l.find? (·.1 = (x, rnd)) with
    | some e => exact i
    | none =>
      have old (S' : Set Cell) (r) (h : ∀ c ∈ S', c ∈ S ∨ ∃ a, c = some (k.1.pk, x, rnd, a)) pk x' rnd' a
          (m : some (pk, x', rnd', a) ∈ S') : ∃ e ∈ ((x, rnd), r) :: l, e.1 = (x', rnd') := by
        rcases h _ m with h | ⟨b, h⟩
        · obtain ⟨e, he, h⟩ := i _ _ _ _ h
          exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨_, List.mem_cons_self, by rw [h.2.1, h.2.2.1]⟩
      refine Once.map fun σ => ?_
      simp only [Prog.bind_ret_left]
      have n := List.nodup_range (n := 4096)
      generalize List.range 4096 = t at n ⊢
      split
      · exact old _ _ fun _ => .inl
      · refine Once.bind ((once_untilBody rule _ rnd _ n S fun a _ m => ?_).mono fun _ S' h => old S' _ h)
        obtain ⟨e, he, h⟩ := i _ _ _ _ m
        simpa [h] using List.find?_eq_none.1 f e he
  · exact i
  · exact e.elim

/-- The game with fresh coins, from given secrets and repeats. -/
def freshFrom (D : Player P Prop) (u : Secrets P × List Bool) : Hashing P Prop :=
  (honest (P := P) call (fun r _ _ => do tryOn call rule r (← sample (unif P.Stream))) true (keyFrom P u.1 u.2)).run D ()
theorem honest_seq {α : Type} (H : Bytes → Prog G RG P.Stream) (att) (m) (p : Prog G RG α) (f) (D : Player P Prop) :
    (honest H att m (p >>= f)).run D () = p >>= fun a => (honest H att m (f a)).run D () := by
  simp only [Code.run, honest, Prog.bind_eq, Prog.map_eq, Prog.bind_assoc]
theorem cell_eq (D : Player P Prop) : cellGame P rule D =
    (rom P).Pr (sample (unif P.Stream) >>= fun s => freshFrom rule D (.draw P s, Secrets.repeats P s)) := by
  have memo := Core.Proof.pr_eq (Core.Proof.whole_tabled (Core.Proof.whole_beside (Core.Proof.whole_random fun _ : Bytes => unif P.Stream)
    (Core.Proof.whole_random fun _ : Cell => unif P.Stream)) _) fun g => congrArg (· True) (fixed_memo g (H := plain) (att := celled rule)
      (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (call (R := Celled P) (.inr none) >>= fun s => left (keyFrom P (.draw P s) (Secrets.repeats P s))) D)
  have side (p : Prog _ (Celled P) Prop) : (rom P).Pr (aside (fun _ => unif P.Stream) p) = Env.Pr (beside _ _) p :=
    congrArg (fun l : PMF Prop => (l True).toReal) (Core.Proof.law_aside ..)
  refine ((side _).trans (memo.trans (side _).symm)).trans (((once_run rule _ D).aside _).pr (rom P) |>.trans (congrArg _ ?_))
  rw [honest_via, via_bind, honest_seq]
  refine congrArg _ (funext fun s => ?_)
  rw [left, via_via]
  exact congrArg (fun f => (honest _ _ true f).run D ()) (via_self _)

theorem fresh : Fresh := fun P _ rule D _ _ _ _ ok _ => by
  have e : freshGame P rule D = (rom P).Pr (sample (Vrf.Streams.both (idealSecrets P) (repeatsLaw P)) >>= freshFrom rule D) := by
    rw [freshGame, idealKey, honest_seq]
    simp only [honest_seq]
    exact (Prog.Same.sample_pair _ _ fun S r => freshFrom rule D (S, r)).pr _
  show |_| ≤ _
  rw [cell_eq, e, ← (Prog.Same.sample_map _ (fun s => (Secrets.draw P s, Secrets.repeats P s)) (freshFrom rule D)).pr,
    Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq]
  exact (abs_apply_sub_le ..).trans ((statDist_bind_left ..).trans (Streams.Main.key P ok.long))
end Vrf.Lattice.Secrecy
