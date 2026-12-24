import OneWayHelp.Generator.Learning
import OneWayHelp.Machines.Tactic
import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Training takes polynomial time

A lesson records the simulated bits themselves, and not the forecaster that they came from. So a forecast takes two
calls of the test for each lesson, and there is no recursion.
-/

noncomputable section
namespace OneWayHelp.Generator
open Complexity Cryptography Finset

variable {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A}

section Rules
variable {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- A loop along a list, with a state that stays small. -/
theorem oTime_foldl {f : ∀ a, Y a → X a → Y a} {l : ∀ a, List (X a)} {y : ∀ a, Y a} {b : α → ℕ} (hl : PTime e l)
    (hy : PTime e y) (hf : OTime (ext e fun a => Y a × X a) (fun p => f p.1 p.2.1 p.2.2) fun p => O p.1)
    (hb : PBound e b) (small : ∀ a i, (enc (((l a).take i).foldl (f a) (y a))).size ≤ b a) :
    OTime e (fun a => (l a).foldl (f a) (y a)) O := by
  refine (OTime.recurrence_of_small (σ := fun a i => ((l a).take i).foldl (f a) (y a))
    (fun a i z => (l a)[i]?.elim z fun x => f a z x) (fun a i hi => ?_) hl.length hy ?_ hb fun a i _ => small a i).congr
    fun a => by simp
  · simp only [List.take_succ_eq_append_getElem hi, List.foldl_append, List.getElem?_eq_getElem hi]
    rfl
  · oracletime

/-- A number below a power of two is drawn from fair coins. -/
theorem psample_two_pow {μ : α → ℕ} (hμ : PTime e μ) (small : PTime e fun a => 2 ^ μ a) :
    PSample e fun a => unif (Fin (2 ^ μ a)) := by
  obtain ⟨φ, hφ⟩ := (Listed.words (I := F2) hμ small.pbound).exists_equiv (Listed.fin small) fun a => by
    simp [Nat.card_eq_fintype_card]
  exact ⟨μ, fun a x => φ a x, hμ, hφ.unlam, fun a => (law_bijective (φ a).bijective).symm⟩

@[ptime] theorem ptime_toInt {b : α → Bool} (h : PTime e b) : PTime e fun a => (b a).toInt := by
  unfold Bool.toInt; ptime

@[ptime] theorem ptime_sign {b : α → F2} (h : PTime e b) : PTime e fun a => sign (b a) := by unfold sign; ptime

@[ptime] theorem ptime_guess {k : α → ℤ} (h : PTime e k) : PTime e fun a => guess (k a) := by unfold guess; ptime

@[ptime] theorem ptime_clip {M : α → ℕ} {k : α → ℤ} (hM : PTime e M) (h : PTime e k) :
    PTime e fun a => clip (M a) (k a) := by
  unfold clip; ptime

end Rules

variable {I W V Ω : α → Type} [∀ a, Coded (I a)] [∀ a, Coded (W a)] [∀ a, Coded (V a)] [∀ a, Coded (Ω a)]
  [∀ a, Fintype (I a)] [∀ a, Finite (W a)] [∀ a, Nonempty (W a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] {t M : α → ℕ}

/-- A machine with the oracle `O` can sample the column and run its test. -/
structure Column.IsEfficient (e : α → Tree) (C : ∀ a, Column (I a) (W a) (V a) (Ω a) (t a)) (O : α → Q → A) : Prop where
  places : Listed e I
  short : Bounded e fun a => Lesson (I a) (V a) (Ω a)
  sample : PSample e fun a => unif (W a)
  coins : PSample e fun a => unif (Ω a)
  view : OTime (ext e fun a => I a × W a) (fun p => (C p.1).view p.2.1 p.2.2) fun p => O p.1
  test : OTime (ext e fun a => Ω a × (I a → V a × F2)) (fun p => (C p.1).test p.2.1 p.2.2) fun p => O p.1
  rank : PTime (ext e I) fun p => (C p.1).rank p.2
  needed : PTime e fun a => (C a).needed

namespace Column.IsEfficient
variable [∀ a, DecidableEq (I a)] {C : ∀ a, Column (I a) (W a) (V a) (Ω a) (t a)}

theorem forecast (h : IsEfficient e C O) (hM : PTime e M) :
    OTime (ext e fun a => List (Lesson (I a) (V a) (Ω a)) × I a × V a)
      (fun p => (C p.1).forecast (M p.1) p.2.1 p.2.2.1 p.2.2.2) fun p => O p.1 := by
  have places := h.places
  have test := h.test
  have rank := h.rank
  refine oTime_foldl (b := fun p => 2 * M p.1 + 3) PTime.var.fst (.const 0) ?_ (PTime.pbound (by ptime)) fun p i => ?_
  · unfold nudge probe splice
    oracletime
  · have size (k : ℤ) : (enc k).size = (enc k.toNat).size + (enc (-k).toNat).size + 1 := rfl
    have := (C p.1).natAbs_forecast_le (M := M p.1) (p.2.1.take i) p.2.2.1 p.2.2.2
    rw [size, size_enc_nat, size_enc_nat]
    unfold Column.forecast at this
    omega

theorem lesson (h : IsEfficient e C O) (hM : PTime e M) :
    OTime (ext e fun a => List (Lesson (I a) (V a) (Ω a)) × Ω a × (I a → (W a × Fin (M a)) × F2))
      (fun p => (C p.1).lesson (M p.1) ((C p.1).forecast (M p.1) p.2.1) p.2.2) fun p => O p.1 := by
  have places := h.places
  have view := h.view
  have needed := h.needed
  have forecast := h.forecast hM
  -- First the true column is drawn and its forecasts are made. The rest needs no oracle.
  have table : OTime (ext e fun a => List (Lesson (I a) (V a) (Ω a)) × Ω a × (I a → (W a × Fin (M a)) × F2))
      (fun p (i : I p.1) => ((C p.1).view i (p.2.2.2 i).1.1,
        (C p.1).forecast (M p.1) p.2.1 i ((C p.1).view i (p.2.2.2 i).1.1).1)) fun p => O p.1 := by
    oracletime
  refine table.apply
    (fun p T => (p.2.2.1, fun i => (T i).1, fun i => ((T i).1.1, simulate (T i).2 (p.2.2.2 i).1.2 (p.2.2.2 i).2),
      decide (#{i | (T i).2.natAbs ≤ (p.2.2.2 i).1.2.val} < (C p.1).needed))) ?_
  unfold simulate
  polytime

theorem train [∀ a, NeZero (M a)] (h : IsEfficient e C O) (hM : PTime e M) (level : PSample e fun a => unif (Fin (M a)))
    {k : α → ℕ} (hk : PTime e k) : OPPT e (fun a => (C a).train (M a) (k a)) O := by
  have unrolled (a : α) (k : ℕ) : (C a).train (M a) k = ((unif _).iid (Fin k)).map fun cs =>
      (List.ofFn cs).foldl (fun ls c => ls ++ [(C a).lesson (M a) ((C a).forecast (M a) ls) c]) [] := by
    induction k with
    | zero => simp [Column.train, Law.map_const]
    | succ k ih =>
      rw [Column.train, ih, Law.iid, Law.iid, Law.pi_finSnoc, Law.map_bind, Law.bind_map]
      refine Law.bind_congr _ fun cs => (Law.map_congr _ fun c => ?_).trans (Law.map_map ..).symm
      simp only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, List.foldl_append]
      rfl
  have coins : PSample e fun a => unif (Ω a × (I a → (W a × Fin (M a)) × F2)) :=
    (h.coins.prod (((h.sample.prod level).prod (ν := fun _ => unif F2) (by ptime)).iid h.places)).congr fun a => by
      simp only [unif_prod_unif, ← unif_fun]
  obtain ⟨b, hb, short⟩ := h.short
  have lesson := h.lesson hM
  have run : OTime (ext e fun a => List (Ω a × (I a → (W a × Fin (M a)) × F2)))
      (fun p => p.2.foldl (fun ls c => ls ++ [(C p.1).lesson (M p.1) ((C p.1).forecast (M p.1) ls) c]) [])
      fun p => O p.1 := by
    refine oTime_foldl (b := fun p => p.2.length * (b p.1 + 1) + 1) PTime.var PTime.nil ?_
      ((PTime.var.length.pbound.mul ((hb.pull _ ptree_ext).add (.const 1))).add (.const 1)) fun p i => ?_
    · oracletime
    · refine (size_enc_list_le fun l _ => short p.1 l).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ ?_))
      have length {S L : Type} (g : List L → S → L) (cs : List S) (ls : List L) :
          (cs.foldl (fun ls c => ls ++ [g ls c]) ls).length = ls.length + cs.length := by
        induction cs generalizing ls with
        | nil => rfl
        | cons c cs ih => rw [List.foldl_cons, ih, List.length_append, Nat.add_right_comm]; rfl
      rw [length]
      simp
  have all := (coins.iid (Listed.fin hk)).map (f := fun _ cs => List.ofFn cs) (by ptime)
  exact (OPPT.of_psample
    (f := fun a => List.foldl (fun ls c => ls ++ [(C a).lesson (M a) ((C a).forecast (M a) ls) c]) []) all run).congr
    fun a => unrolled a (k a)

end Column.IsEfficient
end OneWayHelp.Generator
