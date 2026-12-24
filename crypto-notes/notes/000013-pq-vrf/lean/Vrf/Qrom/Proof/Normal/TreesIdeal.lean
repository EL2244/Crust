import Vrf.Qrom.Proof.Normal.TreesKit
import Vrf.Qrom.Proof.Normal.OuterTop
/-! # The reduction keeps superposition, and the simulator's ideal game is the ideal game on values -/
noncomputable section
namespace Vrf.Qrom.Normal.Trees
open Classical Vrf.Core Function Fintype
open Quantum (Tabled Code)
open Common hiding right map_bind
open Vole (Shape Rel Bits Ops Faker Proof Whole Pt Probe Brief val)
open scoped ENNReal
variable {Q Z G α β σ : Type} {R : Q → Type} {V : Z → Type} {RG : G → Type} {S : System Q R} {Sh : Shape}
  {Rl : Rel Sh.K Sh.Wit Sh.Pad} {X : Subject S Rl} {Γ : Prover Rl V} {t n : ℕ} (fair : X.Fair t) (good : Γ.Good n)

theorem reads_self {a : G → Bool} {p : Prog G RG α} {k} (h : Reads a a p k) : Law.Plain a p k := by
  induction p generalizing k with
  | ret => trivial
  | draw => exact h
  | ask x f ih => obtain ⟨u, v, w⟩ := h; rw [u] at v w; exact ⟨u, v, fun r => ih r (w r)⟩
theorem plain_map {a : G → Bool} (f : α → β) (p : Prog G RG α) (k) : Law.Plain a (f <$> p) k ↔ Law.Plain a p k := by
  induction p generalizing k with
  | ret => rfl
  | draw => rfl
  | ask x c ih => exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun r => ih r _
theorem replies [∀ x, Nonempty (R x)] (X : Subject S Rl) (Γ : Prover Rl V) (c) : Nonempty (Two (Two R V) (proved X Γ).Reply c) := by
  let g (x : Q) : R x := Classical.arbitrary _
  let y := val g S.start
  rcases c with (x | z) | e | a | p | c
  exacts [⟨g x⟩, ⟨(Γ.ν z).support_nonempty.some⟩, ⟨none⟩, ⟨(val g (S.act y.1 a y.2)).1⟩, ⟨val g (S.peek y.1 p y.2)⟩, ⟨none⟩]
include fair good
theorem reads_nearby (o : Z ⊕ X.C → Bool) (k) (hk : ∀ z, (o z).toNat ≤ k) (c s) (m : open' c) :
    ∃ f, Reads (Sum.elim open' all) (Sum.elim open' o) f (2 * t + 1 + (n + 2) * k) ∧ (nearby X Γ).host c s = (·, s) <$> f := by
  have run (c) := (reads_answers (a := Sum.elim open' all) (o := Sum.elim open' o) (i := 1) (k := k) fair good
    (f := fun | .inl (.inl x) => left (left (call x)) | .inl (.inr p) => left (right (call (R := S.Reply) (.peek p))) | .inr z => right (call z))
    (by rintro (x | p) <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩) (fun z => ⟨rfl, hk z, fun _ => trivial⟩) s c).mono
    (show _ ≤ 2 * t + 1 + (n + 2) * k by omega)
  have one : 1 ≤ 2 * t + 1 + (n + 2) * k := by omega
  rcases c with (x | z) | e | a | p | c
  all_goals first | exact (Bool.false_ne_true m).elim | refine ⟨_, ?_, rfl⟩
  exacts [⟨rfl, one, fun _ => trivial⟩, run _, ⟨rfl, one, fun _ => trivial⟩, ⟨rfl, one, fun _ => trivial⟩, run _]
theorem pointwise_nearby : Law.Pointwise open' (Sum.elim open' all) (2 * t + 1 + (n + 2)) (nearby X Γ).host := fun c s m => by
  obtain ⟨f, u, e⟩ := reads_nearby fair good all 1 (fun _ => le_rfl) c s m
  refine ⟨f, ?_, e⟩
  rw [mul_one] at u
  exact reads_self u
theorem played_nearby [∀ x, Nonempty (R x)] [Finite Z] {A j q d h} (u : Played open' open' j q d h A) :
    Played open' open' (j * (2 * t + 1)) q d ((2 * t + 1) * h) ((nearby X Γ).run A) := by
  have := replies X Γ
  have := layered _ _ _ _ _ _ _ _ A (nearby X Γ) _ _ open' open' j q d h (2 * t + 1) 0 0 0 u (.inl (inferInstanceAs (Finite (Z ⊕ X.C))))
    (fun c s m => by rw [if_pos m]; exact reads_nearby fair good (fun _ => false) 0 (fun _ => le_rfl) c s m)
    (fun i => own_zero (by rintro ((x | z) | e | a | p | c) s m <;> first | exact (m rfl).elim | exact ⟨le_rfl, fun _ => trivial⟩) ..)
    fun _ _ => trivial
  simpa only [zero_add] using this
theorem counted_nearby [∀ x, Nonempty (R x)] [Finite Z] {A : (proved X Γ).Player Prop} {j q d h} (k) (u : Counted open' open' j q d h (A k)) :
    Counted open' open' (j * (2 * t + 1)) q d ((2 * t + 1) * h) ((nearby X Γ).run A k) :=
  ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.2 _ (played_nearby fair good ((plays _ _ _ _ _ _ _ _ _ _).2.2.2.1 _ u))).1 k

omit fair good
variable (X Γ) (M : S.Sim) (η : S.Entry → PMF S.Out)
/-- The tables below the simulator. -/
abbrev Under := Two (Two R V) (Two (Two M.V fun _ : X.C => Γ.Cell) fun _ : S.Entry => S.Out)
def up (p : S.Reads M.V β) : (proved X Γ).Reads (Two M.V fun _ : X.C => Γ.Cell) β := p.via fun
  | .inl (.inl x) => left (left (left (call x))) | .inl (.inr z) => left (right (left (call z)))
  | .inr e => right (call (R := fun _ => Option S.Out) e)
def inner : (c : Q ⊕ M.Z ⊕ S.Entry) → Prog _ (Under X Γ M) (Two R (Two M.V fun _ => S.Out) c)
  | .inl x => call (Sum.inl (Sum.inl x)) | .inr (.inl z) => call (Sum.inr (Sum.inl (Sum.inl z))) | .inr (.inr e) => call (Sum.inr (Sum.inr e))
theorem up_eq (l) (p : S.Reads M.V α) : (simulator X Γ M).under l (up X Γ M p) = (M.under l p).via (inner X Γ M) := by
  refine (via_via ..).trans (.trans (congrArg (Prog.via · p) (funext ?_)) (via_via ..).symm)
  rintro ((x | z) | e)
  · rfl
  · rfl
  · refine (congrArg _ (via_call ..)).trans ((via_call ..).trans ?_)
    by_cases u : System.Opened l e
    · exact (if_pos u).trans (Eq.symm ((congrArg (Prog.via (inner X Γ M)) (if_pos u)).trans rfl))
    · exact (if_neg u).trans (Eq.symm ((congrArg (Prog.via (inner X Γ M)) (if_neg u)).trans rfl))
variable {M η} {k : ℕ} (still : M.Still η k)
include still
theorem plain_oracle (x s l) : Law.Plain all (M.under l (M.oracle x s)) k := by
  obtain ⟨f, u, e⟩ := still (.inl x) (s, l) rfl
  exact (plain_map ..).1 (e ▸ (plain_map ..).2 u :)
theorem plain_peek (p s l) : Law.Plain all (M.under l (M.peek p s)) k := by
  obtain ⟨f, u, e⟩ := still (.inr (.peek p)) (s, l) rfl
  exact (plain_map ..).1 (e ▸ (plain_map ..).2 u :)
theorem fixed_step (g c s) (m : S.mark c) : fixed g (step M η c s) = .pure ((val g (step M η c s)).1, s) := by
  obtain ⟨f, u, e⟩ := still c s m
  have : step M η c s = (·, s) <$> (show M.Below _ from f) := e
  rw [this, Vole.val_map, Math.fixed_map]
  exact (congrArg _ (Vole.fixed_eq_val g (Vole.noDraw_of_plain u))).trans (PMF.pure_map ..)
include fair good
variable {X Γ}
theorem still_simulator : (simulator X Γ M).Still η ((2 * t + 1) * k + (n + 2)) := by
  have one : ∀ c, Law.Plain all (inner X Γ M c) 1 := by rintro (a | a | a) <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  have low {β} {p : S.Reads M.V β} {l} (u : Law.Plain all (M.under l p) k) :
      Law.Plain all ((simulator X Γ M).under l (up X Γ M p)) k := by rw [up_eq]; exact plain_calls one u
  have run (s : S.Pub × M.τ) (l c) : Law.Plain all ((simulator X Γ M).under l ((answers X Γ s.1 c).via fun
      | .inl (.inl x) => Prod.fst <$> up X Γ M (M.oracle x s.2) | .inl (.inr p) => up X Γ M (M.peek p s.2)
      | .inr (.inl z) => left (left (right (call z))) | .inr (.inr c) => left (right (right (call (R := fun _ => Γ.Cell) c)))))
      ((2 * t + 1) * k + (n + 2)) := by
    refine (congrArg (Law.Plain all · _) (via_via ..)).mpr ((reads_plain (reads_answers (i := k) (k := 1) fair good ?_ ?_ ..)).mono (by ring_nf; omega))
    · rintro (x | p)
      · exact Reads.of_plain ((congrArg (Law.Plain all · _) (via_map ..)).mpr ((plain_map ..).2 (low (plain_oracle still ..)))) fun _ u => u
      · exact Reads.of_plain (low (plain_peek still ..)) fun _ u => u
    · rintro (z | c) <;> exact ⟨rfl, le_rfl, fun _ => trivial⟩
  have le : k ≤ (2 * t + 1) * k + (n + 2) := by ring_nf; omega
  rintro ((x | z) | e | c | p | c) ⟨⟨i, s⟩, l⟩ m
  · obtain ⟨f, u, e⟩ := still (.inl x) (s, l) rfl
    refine ⟨f.via (inner X Γ M), (plain_calls one u).mono le, ?_⟩
    refine (congrArg _ ((under_map ..).trans (congrArg _ (up_eq ..)))).trans ((Functor.map_map ..).trans ?_)
    have := congrArg (fun p => (fun r => (r.1, (i, r.2.1), l)) <$> Prog.via (inner X Γ M) p) e
    exact ((congrArg _ (via_map ..)).trans (Functor.map_map ..)).symm.trans (this.trans ((congrArg _ (via_map ..)).trans (Functor.map_map ..)))
  · exact ⟨_, run (i, s) l (.inl z), (congrArg _ (under_map ..)).trans (Functor.map_map ..)⟩
  · cases m
  · cases m
  · exact ⟨_, (low (plain_peek still ..)).mono le, rfl⟩
  · exact ⟨_, run (i, s) l (.inr c), rfl⟩
end Vrf.Qrom.Normal.Trees
