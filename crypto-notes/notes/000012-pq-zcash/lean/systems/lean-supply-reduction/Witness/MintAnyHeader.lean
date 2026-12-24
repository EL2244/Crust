import Validator.Planted.PricedRuns
import Validator.Planted.Facts
/-! The two hypotheses of Level for attackers that fix the parsed chain only. Headers hold values of G, so they must be free. -/
open Classical
namespace ByteValidator.Witness
open PlantedCases Formless Kernel
theorem parsed_zero {c fl ch cl} {A : Coin → Adv} (a : ∀ r l, parse c ((A r).blocks l) = some ch ∧ (A r).claims l = cl) (f : ch.forms = [])
    (np : ¬ Pair nmf (ch.Pub c cl)) (T N : ℕ) : short theV c fl A T N = 0 ∧ wide theV c fl A T N = 0 := by
  have e : ∀ r (ω : Tape T), ∀ R ∈ Game.report (V := theV) ⟨c, fl, r, A r⟩ ω, R = ⟨[], []⟩ := fun r ω R m =>
    theV_bare (fun _ h => Option.mem_unique h (a r (.ofFn ω)).1 ▸ f) r _ R m
  have p : ∀ r (ω : Tape T) s, Game.Known (V := theV) ⟨c, fl, r, A r⟩ ω s → ch.Pub c cl s := fun r ω s ⟨R, m, x⟩ => by
    rcases x with ⟨ch', u, x⟩ | x
    · cases Option.mem_unique u (a r (.ofFn ω)).1
      exact (a r (.ofFn ω)).2 ▸ x
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨z, i, -⟩ := x a i
      rw [e _ _ R m] at i; cases i
  have g : ∀ r (ω : Tape T) o, ¬ Game.Good (V := theV) ⟨c, fl, r, A r⟩ ω o := fun r ω o ⟨⟨R, m, i⟩, _⟩ => by rw [e _ _ R m] at i; cases i
  have w : ∀ r (ω : Tape T) (τ : Fin N → Tape T) s, (∃ ω', Game.Seen (V := theV) ⟨c, fl, r, A r⟩ ω τ ω' ∧ Game.Known ⟨c, fl, r, A r⟩ ω' s) ∨
      Spelled 0 (Game.Row ⟨c, fl, r, A r⟩ ω τ) s → ch.Pub c cl s := by
    rintro r ω τ s (⟨ω', -, x⟩ | x)
    · exact p r ω' s x
    · obtain ⟨a, i⟩ := sponge_ne s
      obtain ⟨o, _, _, _, _, _, x, _⟩ := x a i
      exact (g r ω o x).elim
  exact ⟨chance_zero _ _ _ _ _ _ fun r ω _ ⟨s, t, a, b, n, e⟩ => np ⟨s, t, p r ω s a, p r ω t b, n, e⟩,
    chance_zero _ _ _ _ _ _ fun r ω τ ⟨s, t, a, b, n, e⟩ => np ⟨s, t, w r ω τ s a, w r ω τ t b, n, nmf_cut e⟩⟩
def chM : Chain := ⟨1, [m0], []⟩
fast chM
theorem cleanM : Clean (pubs c0 chM [o0]) := clean (by fast_decide)
/-- The header is not parsed: any 196 bytes before the columns of the example block give the chain of one mint. -/
theorem any_header (h : Str) (l : h.length = 196) : parse c0 [h ++ b0.drop 196] = some chM := by
  have a : cols (h ++ b0.drop 196) = cols b0 := by unfold cols; rw [List.drop_left' l]
  have b : (h ++ b0.drop 196).length = b0.length := by
    have : 196 ≤ b0.length := by unfold b0 blk; simp only [List.length_append, zero, List.length_replicate]; omega
    rw [List.length_append, List.length_drop, l]; omega
  have c : parse c0 [b0] = some chM := by fast_decide
  simpa only [parse, List.foldlM_cons, List.foldlM_nil, Chain.add, a, b] using c
/-- Both collision terms are zero for every attacker that outputs the mint under a header of its choice, and reveals the note. -/
theorem mint_any {fl} {A : Coin → Adv} (a : ∀ r l, (∃ h : Str, h.length = 196 ∧ (A r).blocks l = [h ++ b0.drop 196]) ∧ (A r).claims l = [o0]) (T N : ℕ) :
    short theV c0 fl A T N = 0 ∧ wide theV c0 fl A T N = 0 :=
  parsed_zero (fun r l => ⟨let ⟨h, x, y⟩ := (a r l).1; y ▸ any_header h x, (a r l).2⟩) rfl (no_pair (by decide +kernel) cleanM) T N
/-! A test, by compiled evaluation: with the right header the validator's code takes the block, once its test of files passes (here a module whose test always does). -/
def g1 : Log := fun p => some fun _ => ⟨(H p ++ zero 64).take 64, by simp [zero]⟩
def M1 : Mods Unit := ⟨fun _ _ _ => true, fun _ _ => 0, fun _ _ => .fail, fun _ _ _ => false, fun _ _ _ _ _ _ => false⟩
def f1 : Files Unit := ⟨⟨[]⟩, ⟨(Array.replicate 38 0).set! 7 3 |>.set! 9 2000⟩, [], [], ⟨0, 0, 0, 0, 0, 0, 0, #[], #[], #[], #[], #[], #[], #[], #[]⟩, ()⟩
def head1 : Option Str := do
  let (s, k) ← (← LS.init c0 g1).step c0 f1.net g1 b0
  let an ← s.anc.back?; let F ← s.files[0]?
  return le 4 1 ++ zero 32 ++ an.1 ++ F.nr.1 ++ (← zid g1 1 an.2 F.fw) ++ hc 12 (k.cols.zipIdx.flatMap fun z => hc z.2 z.1)
#guard head1.any fun h => h.length = 196 && ((mkV M1).run c0 f1 (fun _ => 0) g1 [h ++ b0.drop 196]).isSome
#guard ((mkV M1).run c0 f1 (fun _ => 0) g1 [b0]).isNone
end ByteValidator.Witness
#print axioms ByteValidator.Witness.mint_any
