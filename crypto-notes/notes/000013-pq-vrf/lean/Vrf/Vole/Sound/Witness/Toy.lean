import Vrf.Vole.Sound.Lawful
import Vrf.Vole.Sound.Proof.Flat
/-! # A small instance, and one cheat against its broken variants

There are 32 groups of two leaves, K has 2^32 elements, and the masks carry nothing. Every statement is false: it lists
constants, not all zero, as its constraints. The number of lines, the salt and the commitments are parameters. -/
noncomputable section
namespace Vrf.Vole.Toy
open Classical Common Gadget Shape Fintype

abbrev K := GaloisField 2 32
instance : Fintype K := .ofFinite _
theorem card_K : card K = 2 ^ 32 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 32 (by norm_num)]
abbrev Ch := Bits {_p : Σ _ : Fin 32, Fin (0 + 1) // True}
theorem card_Ch : card Ch = 2 ^ 32 := by simp [ZMod.card]
def iso : Ch ≃ₗ[F2] K := .ofFinrankEq _ _ (by simp [GaloisField.finrank])
@[reducible] def G : Gadget :=
  { K, E := Empty, Spare := Empty, τ := 32, n := fun _ => 0, lead := fun _ => True, lift := iso.toLinearMap, free := 0,
    f := nofun, g := nofun, weight := nofun, res := 0, treeWeight := 0 }
abbrev St := {s : K × (Fin 2 → K) // s ≠ 0}
@[reducible] def R : Rel K (Fin 128 ⊕ Empty) Empty := plain (St := St) (NQ := Unit) (fun s _ _ => s.1.1) fun s k _ => s.1.2 k
abbrev Long := Bits (Fin 256)
variable (ln : ℕ) (Salt Com : Type) [Fintype Salt] [Nonempty Salt] [Fintype Com] [Inhabited Com]
@[reducible] def z : Sizes := ⟨Salt, Unit, Long, Unit, 1, 1, 1, false, false⟩
@[reducible] def F : LeanForm :=
  { G, Tail := Empty, Pad := Empty, Com, dm := 0, ln, z := z Salt, co := .derived (), t := 1, Head := Fin 128, R, sa := .hashed }
def say : R.Say := ((), fun _ _ => ())
abbrev system := (F ln Salt Com).system (Outer.fixed (S := (F ln Salt Com).S) R say)
abbrev X := leanSpace G (Fin 128) Empty Empty Com 0 ln (z Salt)
abbrev S := (F ln Salt Com).S
variable {ln Salt Com}
/-- The proof for the challenge c, with the seeds o. All else that is sent is zero. -/
def proof (c : Ch) (o : G.Pos → Bits (Fin 128)) (hid : Fin 32 → Com) : Proof (F ln Salt Com).ops :=
  ⟨(), 0, 0, o, hid, (), 0, (), nofun, 0, c, (0 : Fin 1)⟩
/-- The seeds whose tags are q. -/
def seeds (q : Fin 128 → K) : G.Pos → Bits (Fin 128) := fun p k => iso.symm (q k) ⟨p, trivial⟩
/-- The cheat commits to zero seeds and sends zeros under the salt of s₀. Then it picks the statement from χ, and tags
from the matrix and the challenge. -/
def cheat (s₀ : St) (pick : (Fin 2 → K) → St) (tag : Rel.Mat (S := S ln Salt Com) R → K → Fin 128 → K) :
    Run (X ln Salt Com) R (St × Proof (F ln Salt Com).ops) := do
  let σ ← at' (X := X ln Salt Com) (.salt s₀ ())
  let t ← all fun x : Fin 32 × Idx 0 => Prod.fst <$> at' (R := R) (X := X ln Salt Com) (.leaf σ x.1 x.2 0)
  let h ← at' (X := X ln Salt Com) (.first none σ (fun i j => t (i, j), 0, 0) ())
  let M ← at' (X := X ln Salt Com) (.one h)
  let h ← at' (X := X ln Salt Com) (.second h 0 0 ())
  let χ ← at' (X := X ln Salt Com) (.chi h)
  let h ← at' (X := X ln Salt Com) (.third h 0 0)
  let c ← at' (X := X ln Salt Com) (.delta h (0 : Fin 1))
  pure (pick χ, proof c (seeds (tag M.1 (iso c))) fun i => t (i, part (S := G) c i))
theorem brief_cheat (s₀ pick tag) : Brief (cheat (ln := ln) (Salt := Salt) (Com := Com) s₀ pick tag) 71 :=
  (brief_at _).bind_le (fun _ => (Brief.all fun _ => (brief_at _).map _).bind fun _ => (brief_at _).bind fun _ =>
    (brief_at _).bind fun _ => (brief_at _).bind fun _ => (brief_at _).bind fun _ => (brief_at _).bind fun _ =>
    (brief_at _).bind fun _ => .pure _ 0) (by simp [ZMod.card])

theorem all_false (s : St) : ¬ ∃ w, R.Holds (s, say) w := fun ⟨_, h⟩ =>
  s.2 (Prod.ext ((h nofun).1 ()) (funext ((h nofun).2 [()] rfl)))
theorem graded : R.Graded 1 := ⟨fun s _ _ _ _ => ⟨.C s.1.1, by simp, fun _ => by simp; rfl⟩,
  fun s _ _ k _ _ => ⟨.C (s.1.2 k), by simp, fun _ => by simp; rfl⟩⟩
theorem boolean : R.Boolean := fun s _ _ _ a b => (s.2 (Prod.ext (a ()) (funext b))).elim
theorem nv_eq : nv (S ln Salt Com) R = 272 := by simp [nv, plain]

variable (g : (u : Pt R (X ln Salt Com)) → u.Ans)
theorem other (c : Ch) (s t) (p : G.Pos) :
    rows (S := S ln Salt Com) s t c p = Shape.share s t p.1 fun _ => spot (S := G) c p + 1 := by
  have e : ∀ a b : F2, a ≠ b ↔ a = b + 1 := by decide
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (e ..).2 rfl⟩) fun j h n => (n ?_).elim
  exact funext fun x => Subsingleton.elim (α := Fin 1) x p.2 ▸ (e ..).1 (Finset.mem_filter.1 h).2
theorem recover_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g σ) (π : Proof O) {s}
    (h : val g (O.T.regrow σ π.later.c π.opening) = some s) :
    let t : S.Tapes := fun i j => if j = part π.later.c i then (π.hidden i, 0, 0) else val g (O.leaf σ i j (s i j))
    let r := corrected (rows s t π.later.c) π.fix π.later.c
    val g (O.recover σ π) = some ((fun i j => (t i j).1, π.fix, π.garbled),
      tags r fun e => val g (O.hash σ (fun i j => (t i j).1) e (label r e)) + form e π.later.c • π.garbled e) := by
  simp only [Ops.recover, val_bind, h, val_allD, val_all, val_pure, val_ite]
/-- The verifier finds the tags q. -/
theorem recover (σ : Salt) (c q hid) : val g ((F ln Salt Com).ops.recover σ (proof c (seeds q) hid)) =
    some ((fun i j => if j = part (S := G) c i then hid i else (g (.leaf σ i j (seeds q ⟨i, 0⟩))).1, 0, 0),
      (Sum.elim (Sum.elim q nofun) nofun, 0)) := by
  have h : val g ((F ln Salt Com).ops.T.regrow σ c (seeds q)) =
      some fun i j => if j = part (S := G) c i then 0 else seeds q ⟨i, 0⟩ := (val_map ..).trans (congrArg some (val_allD ..))
  refine (recover_of (F ln Salt Com).ops g σ (proof c (seeds q) hid) h).trans (congrArg some ?_)
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · funext i j
    by_cases e : j = part (S := G) c i
    · simp only [proof, if_pos e]
    · simp only [proof, if_neg e]; rfl
  · funext k
    rcases k with (k | k) | k
    · refine Eq.trans (congrArg iso (funext fun p => ?_)) (iso.apply_symm_apply (q k))
      have ne : (fun _ => spot (S := G) c p.1 + 1 : Idx 0) ≠ part (S := G) c p.1.1 := fun h => by
        have := congrFun h p.1.2
        simp [part, cutAt] at this
      obtain ⟨⟨i, t⟩, _⟩ := p
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) ..
      simp only [corrected, dite_true, proof, other]
      simp [Shape.share, ne, seeds]
    all_goals exact k.elim
  · funext m; simp [tags]
end Vrf.Vole.Toy
