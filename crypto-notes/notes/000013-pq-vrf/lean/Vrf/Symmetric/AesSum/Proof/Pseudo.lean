import Vrf.Symmetric.AesSum.Proof.Tell
import Vrf.Symmetric.AesSum.Proof.Select
import Vrf.Symmetric.AesSum.Proof.Numbers
import Vrf.Qrom.Played
/-! # The quantum bound -/
noncomputable section
namespace Vrf.Symmetric.AesSum
open Classical Common Vrf.Core Function Vrf.Qrom
open scoped ENNReal
theorem run_blind {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) (p : Prog Q R α) (l) :
    (Tape.run (fun _ => g) p l).map Prod.fst = fixed g p := by
  induction p generalizing l with
  | ret a => exact PMF.pure_map _ _
  | draw d k ih => exact (PMF.map_bind ..).trans (congrArg d.bind (funext fun b => ih b l))
  | ask x k ih => rw [Tape.run_ask]; exact ih _ _
theorem keeps_some {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) {z T v} (h : T z = some v) :
    keeps (V := V) ν (.inr z) T = pure (v, T) := by simp [keeps, h]
theorem keeps_none {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) {z T} (h : T z = none) :
    keeps (V := V) ν (.inr z) T = (fun v => (v, update T z (some v))) <$> sample (ν z) := by simp [keeps, h]
namespace Setting
variable {C : Setting} {G : (x : C.Call) → C.Ans x} {α : Type}

theorem fixed_teller (A : C.values.Player Prop) (f : C.X → C.X) :
    fixed (both G f : (x : C.Call ⊕ C.X) → C.Boxed x) (C.teller.run A ()) = (unif C.Seed).bind fun s =>
      fixed (gives G (s, C.keyOf G s f) f) ((A (s, C.keyOf G s f)).via (strip G)) := by
  refine (fixed_code C.teller _ (fun s => (s, C.keyOf G s f)) (fun s _ => (s, C.keyOf G s f))
    (fun s _ => gives G (s, C.keyOf G s f) f) (fun _ => Prod.fst) ?_ (fun _ _ _ => rfl) (fun s => ?_) (fun _ _ _ => rfl) A).trans
    (congrArg _ (funext fun s => run_blind _ _ _))
  · simp only [teller, fixed_sample, Hop.fixed_bind, fixed_pair fixed_up fixed_box, PMF.pure_bind, Hop.fixed_pure]; rfl
  · rintro (x | a | p) l
    exacts [fixed_map_pure (fixed_value fixed_up fixed_box _ _) _, a.elim, p.elim]
theorem fixed_bare (A : C.values.Player Prop) : fixed G (C.values.bare.run A ()) = fixed G (real (C.teller.run A ())) := by
  have hu (x) : fixed G (call x) = .pure (G x) := rfl
  refine (fixed_code C.values.bare (unif (C.K × C.Seed)) (fun z : C.K × C.Seed => (z.2, C.keyOf G z.2 (C.cipher G z.1)))
    (fun z _ => ((z.2, C.keyOf G z.2 (C.cipher G z.1)), z.1))
    (fun z _ => gives G (z.2, C.keyOf G z.2 (C.cipher G z.1)) (C.cipher G z.1)) (fun _ => Prod.fst) ?_ (fun _ _ _ => rfl)
    (fun s => ?_) (fun _ _ _ => rfl) A).trans ?_
  · refine (Hop.fixed_map _ _ _).trans ?_
    simp only [fixed_sample, Hop.fixed_bind, fixed_pair hu (C.fixed_aes G _), PMF.pure_bind, Hop.fixed_pure, unif_prod]
    refine ext_mean fun φ => (mean_map _ _ _).trans ?_
    simp only [mean_map, mean_bind, mean_pure]; rfl
  · rintro (x | a | p) l
    exacts [fixed_map_pure (fixed_map_pure (fixed_value hu (C.fixed_aes G _) _ _) _) _, a.elim, p.elim]
  · simp only [run_blind, fixed_real, fixed_teller, unif_prod, PMF.bind_bind, PMF.bind_map]; rfl
/-- A host that passes oracle calls on and reads values from a private table answers as memo does. -/
theorem aside_memo {Q σ : Type} {R : Q → Type} (G : (x : Q) → R x) (ν) (hν : ∀ x, ν (.inr x) = unif C.X)
    (H : (c : Q ⊕ C.values.Ask) → σ → Prog _ (Two R (Two (fun _ : Empty => Unit) fun _ : C.In => C.X)) (Two R C.values.Reply c × σ))
    (s : σ) (h₁ : ∀ z, H (.inl z) s = .ask (.inl z) fun r => .ret (r, s))
    (h₂ : ∀ x, H (.inr (.output x)) s = .ask (.inr (.inr x)) fun r => .ret (some r, s))
    (p : Prog (Q ⊕ C.values.Ask) (Two R C.values.Reply) Prop) :
    fixed G (aside ν (p.serve H s >>= fun r => pure r.1)) = (lawWith memo (p.via (strip G)) []).map Prod.fst := by
  let T (l : C.Seen) : (z : Empty ⊕ C.In) → Option (Two (fun _ => Unit) (fun _ => C.X) z)
    | .inl e => e.elim
    | .inr x => look l x
  have one (l : C.Seen) : fixed G (Prod.fst <$> (p.serve H s >>= fun r => pure r.1).serve (keeps ν) (T l)) =
      (lawWith memo (p.via (strip G)) l).map Prod.fst := by
    induction p generalizing l with
    | ret a => exact (PMF.pure_map Prod.fst (a, l)).symm
    | draw d k ih => exact (congrArg d.bind (funext fun b => ih b l)).trans (PMF.map_bind ..).symm
    | ask c k ih =>
      rcases c with z | x | a | p
      · rw [Prog.serve, h₁]; exact ih _ l
      swap; · exact a.elim
      swap; · exact p.elim
      rw [Prog.serve, h₂]
      show fixed G (Prod.fst <$> (keeps ν (.inr (.inr x)) (T l) >>= fun r =>
        ((k (some r.1)).serve H s >>= fun r => pure r.1).serve (keeps ν) r.2)) =
        ((memo (.output x) l).bind fun r => lawWith memo ((k r.1).via (strip G)) r.2).map Prod.fst
      have e : T l (.inr x) = look l x := rfl
      rw [memo]
      cases h : look l x with
      | some v =>
        refine (congrArg (fun u => fixed G (Prod.fst <$> (u >>= _))) (keeps_some _ (e.trans h))).trans ?_
        exact (ih _ l).trans (congrArg _ (PMF.pure_bind (some v, l) fun r => lawWith memo ((k r.1).via (strip G)) r.2).symm)
      | none =>
        refine (congrArg (fun u => fixed G (Prod.fst <$> (u >>= _))) (keeps_none _ (e.trans h))).trans ?_
        rw [Option.elim_none, PMF.bind_map, PMF.map_bind, hν]
        refine congrArg (unif C.X).bind (funext fun v => Eq.trans ?_ (ih (some v) ((x, v) :: l)))
        have : @update _ _ (fun a b => propDecidable (a = b)) (T l) (.inr x) (some v) = T ((x, v) :: l) := by
          funext z
          rcases z with e | y
          · exact e.elim
          by_cases k : y = x
          · subst k; simp [T, look]
          · refine (@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ (by simpa using k) _ _).trans ?_
            simp [T, look, Ne.symm k]
        rw [← this]; rfl
  have : T [] = fun _ => none := funext fun z => by rcases z with e | y; exacts [e.elim, rfl]
  rw [← one, this]; rfl
theorem fixed_sim (A : C.values.Player Prop) : fixed G ((C.sim.game fun _ => unif C.X).run A ()) =
    (unif C.PK).bind fun pk => (lawWith memo ((A pk).via (strip G)) []).map Prod.fst :=
  congrArg (unif C.PK).bind (funext fun pk => aside_memo G (C.sim.game fun _ => unif C.X).ν (fun _ => rfl)
    (C.sim.game fun _ => unif C.X).host ((), []) (fun _ => rfl) (fun _ => rfl) (A pk))

/-- The ideal game, which at the end hashes the first n requested inputs. -/
def seek : (x : C.Call ⊕ C.values.Ask) → C.Seen → Prog C.Call C.Ans (Two C.Ans C.values.Reply x × C.Seen)
  | .inl z, l => (·, l) <$> call z
  | .inr c, l => sample (memo c l)
def hashAll (pk : C.PK) : C.Seen → Prog C.Call C.Ans (List ((C.PK × C.In) × C.X × C.X))
  | [] => .ret []
  | r :: l => .ask (.inr (pk, r.1)) fun e => (((pk, r.1), e) :: ·) <$> hashAll pk l
def finder (n : ℕ) (pk : C.PK) : Quantum.Code Unit (Two C.Ans C.values.Reply) Prop Unit C.Ans (List ((C.PK × C.In) × C.X × C.X)) :=
  ⟨C.Seen, fun _ => pure ((), []), seek, fun _ l => hashAll pk (l.take n)⟩
theorem fixed_hashAll (pk : C.PK) (l : C.Seen) : fixed G (hashAll pk l) = .pure (points G pk l) := by
  induction l with
  | nil => rfl
  | cons r l ih => exact fixed_map_pure ih _
theorem calls_hashAll (pk : C.PK) (l : C.Seen) : Law.Calls Sum.isRight (hashAll pk l) l.length := by
  induction l with
  | nil => trivial
  | cons r l ih => exact ⟨Nat.le_add_left _ _, fun _ => calls_map ih _⟩
theorem fixed_finder (n pk) (p : Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop) :
    fixed G ((finder n pk).run (fun _ => p) ()) = (lawWith memo (p.via (strip G)) []).map fun u => points G pk (u.2.take n) := by
  have one (l) : fixed G (p.serve seek l) = lawWith memo (p.via (strip G)) l := by
    induction p generalizing l with
    | ret a => rfl
    | draw d k ih => exact congrArg d.bind (funext fun b => ih b l)
    | ask c k ih =>
      cases c with
      | inl z => exact ih _ l
      | inr c => exact congrArg (memo c l).bind (funext fun r => ih r.1 r.2)
  show fixed G (p.serve seek [] >>= fun r => hashAll pk (r.2.take n)) = _
  simp only [Hop.fixed_bind, one, fixed_hashAll]; rfl
theorem finder_counted {q d h} (n pk) {p : Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop}
    (hp : Counted C.values.mark C.hashes 1 q d h p) : Counted all Sum.isRight 1 q d (h + n) ((finder n pk).run (fun _ => p) ()) := by
  have : ∀ x, Nonempty (Two C.Ans C.values.Reply x) := by
    rintro ((x | z) | x | a | p)
    exacts [⟨C.tab C.τ.support_nonempty.some x⟩, ⟨(0, 0)⟩, ⟨none⟩, a.elim, p.elim]
  have own (p : Prog (C.Call ⊕ C.values.Ask) (Two C.Ans C.values.Reply) Prop) (l) :
      Law.Own C.values.mark Sum.isRight seek p l 0 := by
    induction p generalizing l with
    | ret a => trivial
    | draw d k ih => exact fun b _ => ih b l
    | ask c k ih =>
      rcases c with z | x | a | p
      exacts [fun r => ih r l, fun r _ => ih r.1 r.2, a.elim, p.elim]
  have := playing.2.1 _ _ _ _ _ _ _ _ (fun _ : Unit => p) (finder n pk) C.values.mark C.hashes all Sum.isRight 1 q d h 1 0 0 n
    ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.1 p hp) (by
      rintro ((x | z) | x | a | p) s m
      exacts [⟨call (R := C.Ans) (Sum.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, ⟨call (R := C.Ans) (Sum.inr z), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩,
        (nomatch m), a.elim,
        p.elim]) (fun _ => own p []) fun _ l => calls_mono (calls_hashAll pk _) (List.length_take_le _ _)
  simpa [add_comm] using ((playing.1 _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
end Setting
end Vrf.Symmetric.AesSum
