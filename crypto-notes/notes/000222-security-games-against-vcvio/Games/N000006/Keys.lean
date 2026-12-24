import Potluck.Static.Main
import Games.N000006.Assumptions
import Games.N000008.Keys
/-! Note 000006: in the game against static corruptions, the advantage against the PRF is a sum of advantages under one key. -/
open Sylvanite Faest Faest.Static Games.N000008
namespace Games.N000006
variable {G : Group} {α τ : Type} (h : Query → τ → PMF (G.C.Ans × τ)) (t : τ) (f : Static.Prf G)

def coinsEquiv : G.Ticket × Vector G.K 9 × G.K × G.Nodes ≃ Group.Coins G :=
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun c => (c.s, c.δ, c.β, c.pad), fun _ => rfl, fun _ => rfl⟩
instance : Fintype (Group.Coins G) := Fintype.ofEquiv _ coinsEquiv
instance : Nonempty (Group.Coins G) := coinsEquiv.symm.nonempty

/-- A distinguisher of the note that runs the oracle `h` for the hash function itself, from the state `t`. -/
noncomputable def kinds (D : Prog (PrfSig G) α) :
    Comp (KeyName G × CoinsInput G ⊕ KeyName G × MaskInput G) (SumR (fun _ => Group.Coins G) fun _ => G.Word) α := ((dice D).sim (fun
  | .ro q, t => .sample (h q t) .pure
  | .coins n x, t => .query (.inl (n, x)) fun a => .pure (a, t)
  | .mask n x, t => .query (.inr (n, x)) fun a => .pure (a, t)) t).bind fun o => .pure o.1

theorem withPrf_eq (D : Prog (PrfSig G) α) :
    ((dice (withPrf f D)).run h t).map Prod.fst = bothReal (PMF.uniformOfFintype _) f.coins f.mask (kinds h t D) := by
  let F : Query → G.C.Ans := fun _ => 0
  simp only [withPrf, bothReal, kinds, rom, run_subst, bind, pure, dice_bind, dice_sim, dice, run_fst, run_sim, PMF.map_comp]
  rw [show ((t, []) : τ × Log _ _) = (fun u => (u.2, table u.1)) ([], t) from rfl,
    ← run_map (fun u => (u.2, table u.1)) fun q u => ((dice (realPrf f q u.1)).run h u.2).map fun o => (o.1.1, o.1.2, o.2), PMF.map_comp]
  · rfl
  · rintro (q | ⟨n, x⟩ | ⟨n, x⟩) ⟨l, t⟩
    · simp only [realPrf, dice, Comp.run, pure, PMF.map_bind, PMF.pure_map]; rfl
    all_goals
      simp only [realPrf, bind, pure, dice_bind, run_bind, run_silent (T := G.C.O) F h ((Only.bits _).lazily _ _), dice, Comp.run, PMF.map_bind, PMF.pure_map,
        PMF.bind_bind, PMF.pure_bind, ← eval_lazily (T := G.C.O) F (eval_bits (T := G.C.O) F _), PMF.bind_map, Function.comp_def]
      rfl

theorem withRandom_eq (D : Prog (PrfSig G) α) : ((dice (withRandom D)).run h t).map Prod.fst = prfIdeal (secondKind (kinds h t D)) := by
  let F : Query → G.C.Ans := fun _ => 0
  have coins : (dice (G.randomCoins : Prog G.C.O _)).eval F = PMF.uniformOfFintype _ := by
    simp only [Group.randomCoins, bind, pure, dice_bind, eval_bind]; simp only [eval_word (T := G.C.O) F, eval_random (T := G.C.O) F]; exact unif_four coinsEquiv
  have silent : Only (T := G.C.O) (fun _ => False) G.randomCoins :=
    .bind (.vec (.random _) _) fun _ => .bind (.vec (.random _) _) fun _ => .bind (.random _) fun _ => .bind (.vec (.random _) _) fun _ => trivial
  simp only [withRandom, prfIdeal, secondKind, kinds, rom, bind, pure, dice_bind, dice_sim, dice, run_first, run_sim, PMF.map_comp]
  rw [show ((t, [], []) : τ × Log _ _ × Log _ _) = (fun u : Outputs G × τ => (u.2, table u.1.1, table u.1.2)) (([], []), t) from rfl,
    ← run_map (fun u : Outputs G × τ => (u.2, table u.1.1, table u.1.2))
      fun q u => ((dice (idealPrf q u.1)).run h u.2).map fun o => (o.1.1, o.1.2, o.2), PMF.map_comp]
  · rfl
  rintro (q | ⟨n, x⟩ | ⟨n, x⟩) ⟨l, t⟩
  · simp only [idealPrf, dice, Comp.run, pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl
  all_goals
    simp only [idealPrf, bind, pure, dice_bind, run_bind, run_silent (T := G.C.O) F h (silent.lazily _ _), run_silent (T := G.C.O) F h (((Only.random _).vec _).lazily _ _),
      dice, Comp.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, unif, ← eval_lazily (T := G.C.O) F coins,
      ← eval_lazily (T := G.C.O) F (eval_word (T := G.C.O) F _ _), PMF.bind_map, Function.comp_def]
    rfl

variable (E : Setup G) (strong : Bool) (A : Static.Forger G)

/-- A seed has one holder, and a key for masks has two. -/
def byHolders : PrfQ G → Prop | .ro _ => True | .coins n _ => n.2.length = 1 | .mask n _ => n.2.length ≠ 1

theorem experiment_only : Only (T := PrfSig G) byHolders (experiment E strong A) := by
  have call {α} (p : Prog G.C.O α) : Only (T := PrfSig G) byHolders (hashing p) := .lift (fun q => .ask (T := PrfSig G) (q := .ro q) trivial) p
  have expand (lbl sid l v) : Only (T := PrfSig G) byHolders (expandAll E lbl sid l v) := by
    induction l generalizing v with
    | nil => trivial
    | cons i l ih => exact ⟨rfl, fun _ => ih _⟩
  have masked {m} (sid) (x : Vector G.K m) (pad) : Only (T := PrfSig G) byHolders (maskedShares sid x pad) :=
    .bind (.vec (.vec (.random _) _) _) fun _ => trivial
  refine .bind (.bind (fun _ _ _ => trivial) fun k => .bind (call _) fun _ => .bind (.bind (.random _) fun _ => .bind (.vec (.vec (.random _) _) _) fun _ => trivial)
    fun _ => .bind (.simulate (fun q s => ?_) _ _) fun _ => trivial) fun _ => .bind (call _) fun _ => trivial
  cases q <;> simp only [oracles, bind, pure]
  · exact ⟨trivial, fun _ => trivial⟩
  all_goals repeat' first
    | exact .pure _ | exact call _ | exact expand .. | exact masked .. | exact .random _ | exact .bits _ | exact .vec (.random _) _
    | (refine Only.mapList (fun _ => ?_) _; exact And.intro (by decide : 2 ≠ 1) fun _ => trivial)
    | (with_reducible refine .bind ?_ fun _ => ?_) | split

/-- The distinguishers for one key: number `j` among the seeds, and among the keys of pairs. -/
noncomputable def seedSolver (j : ℕ) :=
  hybrid (PMF.uniformOfFintype _) f.coins j (firstKind (PMF.uniformOfFintype _) f.mask (kinds h t (experiment E strong A)))
noncomputable def pairSolver (j : ℕ) := hybrid (PMF.uniformOfFintype _) f.mask j (secondKind (kinds h t (experiment E strong A)))

/-- The term for the PRF in the note's bound is a sum of `n q_p` and `n q₁` advantages in the standard game. -/
theorem experiment_prf {q} (hh : ∀ q t, Rolled (h q t)) (hA : Bounded A q) :
    (((dice (withPrf f (experiment E strong A))).run h t).map Prod.fst true).toReal - (((dice (withRandom (experiment E strong A))).run h t).map Prod.fst true).toReal =
      ∑ j ∈ Finset.range (G.n * q.presign), prfGap (PMF.uniformOfFintype _) f.coins (seedSolver h t f E strong A j) +
      ∑ j ∈ Finset.range (G.n * q.round1), prfGap (PMF.uniformOfFintype _) f.mask (pairSolver h t f E strong A j) ∧
    ∀ j, (seedSolver h t f E strong A j).QBound (G.n * q.presign) ∧ (pairSolver h t f E strong A j).QBound (G.n * q.round1) ∧
      Rolls (seedSolver h t f E strong A j) ∧ Rolls (pairSolver h t f E strong A j) := by
  obtain ⟨hc, hm⟩ := Cnt.experiment_bounded E hA strong
  have c : (firstKind (PMF.uniformOfFintype _) f.mask (kinds h t (experiment E strong A))).QBound (G.n * q.presign) := by
    refine firstKind_cost _ _ _ ((cost_map ..).2 (cost_sim' ?_ ((dice_cost ..).1 hc) _))
    rintro (_ | _ | _) _
    exacts [.sample _ _ _ fun _ => .pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]
  have m : (secondKind (kinds h t (experiment E strong A))).QBound (G.n * q.round1) := by
    refine secondKind_cost _ ((cost_map ..).2 (cost_sim' ?_ ((dice_cost ..).1 hm) _))
    rintro (_ | _ | _) _
    exacts [.sample _ _ _ fun _ => .pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]
  have rolls : Rolls (kinds h t (experiment E strong A)) := by
    refine (Rolls.sim ⟨_, .refl _⟩ ?_ _).bind fun _ => .pure _
    rintro (_ | _ | _) _
    exacts [.sample (hh _ _) .pure, .query _ fun _ => .pure _, .query _ fun _ => .pure _]
  refine ⟨?_, fun j => ⟨hybrid_cost _ _ c j, hybrid_cost _ _ m j, hybrid_rolls _ _ (.unif _) (firstKind_rolls _ _ (.unif _) rolls) j,
    hybrid_rolls _ _ (.unif _) (secondKind_rolls rolls) j⟩⟩
  rw [withPrf_eq, withRandom_eq]
  refine kinds_eq _ _ _ _ (·.2.length = 1) (.first (.sim (experiment_only E strong A) ?_ _)) (names_of_cost c) (names_of_cost m)
  rintro (_ | _ | _) _ h
  exacts [fun _ => trivial, ⟨h, fun _ => trivial⟩, ⟨h, fun _ => trivial⟩]

end Games.N000006
