import Vrf.Vole.Proof.Quantum.CipherClass
import Vrf.Vole.Proof.Quantum.Ends
import Vrf.Vole.Proof.Quantum.CipherLate
import Vrf.Core.Proof.Tables
import Vrf.Vole.Proof.Quantum.Lifts
/-! # The world of the cipher as tables, and the player's calls -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Function Plant Qrom Late Nizk
open scoped ENNReal
namespace CipherTree
variable (F : CipherTree) {G α : Type} {RG : G → Type}
abbrev Salts := F.z.Salt → F.A × F.B
def extra (D : F.Salts) (E : F.Cip) : Table F.MoreAns := Math.join D fun x => Core.both (E x.1) x.2
def sh (D : F.Salts) (σ : F.z.Salt) : F.A × F.B :=
  F.sent.elim (D σ) fun ι => if h : ∃ x, F.name x = σ then ι h.choose.2 else Classical.arbitrary _
theorem fixed_route (side : Table RG) (D E) (g : Tab (S := F.S) F.X F.R) (q : F.Below RG α) :
    fixed (Math.join (Math.join side (F.extra D E)) g) (q.via F.route) =
      fixed (Math.join (Math.join side (F.extra D E)) (F.merge (F.sh D) E g)) q := by
  set t := Math.join (Math.join side (F.extra D E)) g
  have a (σ) : NoDraw (F.short (RG := RG) σ) ∧ val t (F.short σ) = F.sh D σ := by
    unfold short sh; cases F.sent
    exacts [⟨noDraw_call _, rfl⟩, ⟨trivial, rfl⟩]
  have b (σ s x) : NoDraw (F.enc (RG := RG) σ s x) ∧ val t (F.enc σ s x) = F.out E (F.sh D σ) s x :=
    ⟨noDraw_bind (a σ).1 fun _ => noDraw_call _, by rw [enc, val_bind, (a σ).2]; rfl⟩
  refine Math.fixed_via _ _ _ (fun c => ?_) q
  rcases c with c | z
  · rfl
  · cases z with
    | node σ p s =>
      refine (fixed_eq_val _ (noDraw_bind (b ..).1 fun _ => noDraw_bind (b ..).1 fun _ => noDraw_pure _)).trans (congrArg _ ?_)
      simp only [val_bind, val_pure, fun σ s x => (b σ s x).2]; rfl
    | leaf σ i j s =>
      refine (fixed_eq_val _ (noDraw_map _ (noDraw_all fun _ => (b ..).1))).trans (congrArg _ ?_)
      simp only [val_map, val_all, fun σ s x => (b σ s x).2]; rfl
    | _ => rfl
/-- The world with the side world run by the program below. -/
def inside (q : F.Below RG α) : Prog G RG α := Core.Proof.inline (Core.beside (.random fun _ : F.z.Salt => unif (F.A × F.B))
  (Core.idealCipher (F.Seed × F.A) F.Seed)) (aside Pt.law q)
theorem world_pr (E : Env G RG) (q : F.Below RG Prop) : (F.world E).Pr q = E.Pr (F.inside q) := by
  rw [world, rom_pr, Env.Pr, Env.Pr, inside, Core.Proof.law_inline]
theorem inside_pr [Fintype F.Pts] (side : Table RG) (q : F.Below RG Prop) : (Env.fixed side).Pr (F.inside q) =
    (mean (unif F.Salts) fun D => mean (unif F.Cip) fun E => mean (pi Pt.law) fun g =>
      mean (fixed (Math.join (Math.join side (F.extra D E)) g) q) ind).toReal := by
  rw [Env.Pr, inside, Core.Proof.law_inline, Core.Proof.law_swap, ← mean_ind_true]
  erw [Qrom.law_beside _ (.pure ()) fun _ => side, PMF.pure_bind, Qrom.law_beside]
  rw [mean_bind, mean_comm]
  refine congrArg _ ?_
  convert rfl using 3 with E
  rw [Env.law_random, Tape.lazy_eq_pi, pi_unifs, mean_bind]
  convert rfl using 3 with D
  rw [Qrom.fixed_fixSide, Qrom.fixed_fixSide, Math.fixed_via _ _ (Math.join side (F.extra D E)) (fun c => by
    rcases c with c | c | c <;> rfl), Math.fixed_aside, Env.law_random, Tape.lazy_eq_pi, mean_bind]
  simp only [Math.fixed_fill]
def isTree : F.Pts → Bool := (· matches .node .. | .leaf ..)
/-- What the player is told at its points. -/
def look (D : F.Salts) (E : F.Cip) (g : Tab (S := F.S) F.X F.R) : Table (Two F.Ans F.MoreAns)
  | .inl z => if F.isTree z then Classical.arbitrary _ else g z
  | .inr c => F.extra D E c
variable {F}
theorem desk_split {P K : Type} (side : Table RG) (D E) (g : Tab (S := F.S) F.X F.R) (sv : F.R.St → PMF (Out F.Ans P K))
    (p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit P α) :
    lawWith (desk (Math.join side (F.extra D E)) True (F.merge (F.sh D) E g) sv) (p.via F.split) [] =
      lawWith (counter side True (·.reply) (fun l => F.look D E (view l g)) fun s _ => sv s) p [] := by
  rw [lawWith_via, desk_eq]
  congr 1; funext c l
  rcases c with c | (z | c) | s
  · exact lawWith_call ..
  · cases z <;> first | rfl | exact lawWith_call ..
  · exact lawWith_call ..
  · exact lawWith_call ..
theorem plays_split {P : Type} (side : Table RG) {p : Asker RG (Two F.Ans F.MoreAns) F.R.St Unit P α} {j q d h n}
    (hp : Vole.Plays j q d h n p) : Late.Plays j q d h (p.via F.split) ∧
    Law.Calls (fun c => match c with | .prove .. => true | _ => false) (p.via F.split) n := by
  refine ⟨?_, calls_via_one (fun c => ?_) (plays hp).2⟩
  · have ne : ∀ c : Ask G (F.Pts ⊕ F.More) F.R.St Unit, Nonempty (c.Reply RG (Two F.Ans F.MoreAns) P) := fun c => by
      rcases c with c | (z | c | c) | s
      · exact ⟨side c⟩
      all_goals infer_instance
    have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
    have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p (plays hp).1.counted
    have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨Unit, fun _ => pure ((), ()), fun c u => (·, u) <$> F.split (RG := RG) c, fun a _ => pure a⟩
      _ _ oracles hashes j q d h 1 0 (0 * n) 0 played (fun
        | .other g, s, _ => ⟨F.split (.other g), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
        | .hash (.inr c), s, _ => ⟨F.split (.hash (.inr c)), ⟨rfl, Nat.zero_le _, fun _ => trivial⟩, rfl⟩
        | .hash (.inl z), s, _ => ⟨F.split (.hash (.inl z)), by cases z <;> first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩)
      (fun _ => Quantum.Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
        | .prove s _, l, _ => ⟨le_rfl, fun _ => trivial⟩
        | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) (plays hp).2 _) fun _ _ => trivial
    have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
    rw [mul_one, show 0 + 0 * n + 0 + 1 * h = h by ring] at this
    unfold Late.Plays
    convert this using 1
    · funext c; cases c <;> rfl
    · funext c; cases c <;> rfl
    · show _ = p.serve (fun c (u : Unit) => (·, u) <$> F.split c) () >>= fun r => pure r.1
      rw [serve_still]; simp only [bind_map_left]; exact (bind_pure _).symm
  · rcases c with c | (z | c) | s
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases z <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
end CipherTree
end Vrf.Vole
