import ClearCoins.GrabStatement
import Planted.Base
/-! Owned bites on a V that asks no evidence. -/
open Finset Classical
set_option linter.deprecated false
namespace ByteValidator.PlantedCases
def kO : Note := nt (zero 64) (zero 32) 0 0
def nO : Claims := ⟨[kO], [], [], [acct .pad], []⟩
def xO (used : Bool) : Str := if used then ringc c0 (zero 32) (H (acct .pad).po) else tqc 5 (zero 32)
def yO (used : Bool) : Str := if used then sigc kO.nk kO.ak else tqc 5 kO.nk
def cO (l : Bool × Bool) : Str := le 8 5 ++ zero 12 ++ h32 (tqc 2 (h32 (xO l.1) ++ h32 (yO l.2)))
/-- A coin of 5 on the address (ring half unused, or on pads; key half unused, or on a key); a deposit takes it on zero evidence. -/
def bO (l : Bool × Bool) : List Str := [blkOf [1 :: cO l ++ [0]], blkOf [[0, 0], le 9 (1 + 2 ^ 15 + 2 ^ 69 + 2 ^ 70) ++ le 7 (2 ^ 56 - 5) ++ [105, 0, 0], le 32 1,
  (out (le 32 1) 0 4).cm c0 ++ (out (le 32 1) 1 0).cm c0, dum 1 ++ dum 2, [], [], [0, 1] ++ h32 (tqc 3 (cO l)) ++ zero 71]]
def clr (l : Bool × Bool) : List Str := ((evs c0 (bO l)).getD []).flatMap (fun z => (List.range 256).flatMap (evc c0 z.1 z.2)) ++
  [xO true, xO false].flatMap fun x => [sigc kO.nk kO.ak, tqc 5 kO.nk].flatMap fun y => [x, y, lsc kO.ak, tqc 2 (h32 x ++ h32 y)]
def FO (l : Bool × Bool) : Prop := ∃ ch ∈ parse c0 (bO l), Small c0 ch ∧ ch.purse = some 0 ∧ ch.pool c0 = 4 ∧ (∀ b ∈ bO l, (cols b).all (·.getD 11 [] = [])) ∧
  Clean (clr l ++ npubs c0 ch nO) ∧ ∃ u ∈ ch.moves, ∃ k ∈ (u.2.coins u.1).zip u.2.out, k.2 = cO l ∧ ∃ v ∈ ch.moves, k.1.1 ∈ v.2.ids ∧
    ¬ RefusalTests.slh (kO.ak.take 32) (ascii "pq clear") (h32 (v.2.calls.headD []) ++ h32 (lsc kO.ak)) []
attribute [local irreducible] H press parse frame two RefusalTests.slh evs cols h32
theorem grabs {W : Warden} (l fl) (f : FO l) (mu : Mute W.1) (v : ∀ r g, W.run c0 fl r g (bO l) ≠ none) : ¬ Owned W := fun h => by
  let X : World W 0 := ⟨.out ⟨_, fun _ => .out (c0, ⟨fl, rfl⟩, fun _ => .out (bO l, nO))⟩, 1, 2 ^ 20⟩
  have a := h.2 0 X 0 (Nat.two_pow_pos 20) trivial
  obtain ⟨ch, p, sm, -, -, cs, cl, u, u1, k, k1, k2, w, w1, w2, w3⟩ := f
  have d : ∀ n r k σ (ω : Tape 1), ((pl X n r k σ).t.go (.ofFn ω) fun _ => none) = .done ⟨c0, fl, bO l, nO⟩ := fun _ _ _ _ ω => by rw [List.ofFn_succ]; rfl
  have m : ∀ n r k σ (ω : Tape 1) x, ¬ (pl X n r k σ).Marks ω x := fun _ _ _ _ ω _ ⟨j, b, e⟩ => by interval_cases j; cases e
  have g : ∀ n, X.pr n Play.Grab = 1 := fun n => pr_one X n fun r k' σ ω => by
    obtain ⟨R, e⟩ := Option.ne_none_iff_exists'.mp (v r ((pl X n r k' σ).G ω 1))
    refine ⟨_, R, ⟨d .., e⟩, ⟨List.forall_mem_singleton.mpr (by decide), nofun, nofun, List.forall_mem_singleton.mpr ⟨by decide, rfl, rfl, fun p _ => ?_⟩⟩, fun _ i => ?_⟩
    · simp [Acct.node, acct, Place.leaf]
    cases Option.mem_unique p i
    refine ⟨acct .pad, kO, xO l.1, yO l.2, ⟨.head _, by cases l.1; exacts [.tail _ (.head _), .head _], by cases l.2; exacts [.tail _ (.head _), .head _]⟩, u, u1, k, k1, by rw [k2]; rfl, w, w1, w2, .inr fun b x s y i => ?_,
      .inr ⟨[], Nat.one_pos, fun p _ => .inr (.inl (ite_self _))⟩⟩
    have := cs b x
    rw [y, Option.all_some, decide_eq_true_eq] at this
    rwa [this, List.drop_nil, List.take_nil]
  have s : X.pr 3 Play.Shade = 0 := pr_zero X 3 fun r k σ ω ⟨_, _, x, _⟩ => m _ _ _ _ _ _ x
  have q : (X.avg 6 fun P ω τ => if P.Pairs ω τ then 1 else 0) = 0 := avg_eq X 6 fun r k σ ω τ => if_neg fun ⟨o, R, e, x⟩ => by
    cases (d ..).symm.trans e.1
    have kn : ∀ s, nO.Clear c0 (bO l) s ∨ (∃ ω' : Tape 1, (pl X 6 r k σ).Known ω' s) → s ∈ clr l ++ npubs c0 ch nO := by
      rintro s ((⟨e, i, z, j, n, a, b⟩ | ⟨_, _, x, x', ⟨i, j, j'⟩, y⟩) | ⟨ω', o', R', e', y⟩)
      · exact List.mem_append_left _ (List.mem_append_left _ (by rw [i]; exact List.mem_flatMap.mpr ⟨z, j, List.mem_flatMap.mpr ⟨n, List.mem_range.mpr a, b⟩⟩))
      · cases List.mem_singleton.mp i; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, by rw [xO, xO, if_pos rfl, if_neg nofun]; exact j, List.mem_flatMap.mpr ⟨x', j', y⟩⟩))
      cases (d ..).symm.trans e'.1
      rcases y with ⟨_, i, y⟩ | ⟨n, i, -⟩ | y
      · cases Option.mem_unique p i
        refine List.mem_append_right _ ?_
        rw [npubs, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
        cases y with
        | chain p => exact p.imp (pub_mem sm) fun y => .inr (.inr (.inr y))
        | signed m i => exact .inr (.inl (List.mem_flatMap.mpr ⟨_, m, i⟩))
        | plan m i => cases m
        | acct m p d i => exact .inr (.inr (.inr (.inl <| List.mem_flatMap.mpr ⟨_, m, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr p, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr d, i⟩⟩⟩)))
      · exact (m _ _ _ _ _ _ i).elim
      · obtain ⟨a, i⟩ := sponge_ne s
        obtain ⟨z, i, -⟩ := y a i
        rw [mu _ _ _ _ _ R' e'.2] at i; cases i
    have np : ∀ s t, _ → _ → nmf (H s) = nmf (H t) → s = t := fun s t a b e =>
      List.inj_on_of_nodup_map cl (List.mem_eraseDups.mpr (kn s a)) (List.mem_eraseDups.mpr (kn t b)) (congrArg val e)
    have z : ∀ s, ¬ Spelled 0 ((pl X 6 r k σ).Row ω τ) s := fun s y =>
      let ⟨a, i⟩ := sponge_ne s; let ⟨_, _, o, _, _, _, _, _, _, u, _⟩ := y a i; no_good mu _ _ _ o u
    rcases x with ⟨s, t, a, b, n, e⟩ | ⟨s, t, a, b, n, e⟩
    · exact n (np s t (a.imp_right (⟨_, ·⟩)) (b.imp_right (⟨_, ·⟩)) e)
    · exact n (np s t (a.imp_right fun y => (y.resolve_right (z _)).imp fun _ => (·.2)) (b.imp_right fun y => (y.resolve_right (z _)).imp fun _ => (·.2)) (nmf_cut e))
  simp only [g, s, q] at a
  norm_num [X] at a
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.grabs
