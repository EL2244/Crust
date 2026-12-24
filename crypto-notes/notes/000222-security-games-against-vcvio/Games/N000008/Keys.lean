import Selection.Proof.Threshold.Count
import Games.N000008.Prf
import Games.Layer.Kinds
/-! Note 000008: the advantage against the PRF under many keys is a sum of advantages under one key. -/
open Sylvanite Faest Selection Games.N000006
namespace Games.N000008
variable {T T' : Faest.Sig} {α β σ : Type}

theorem eval_lazily [BEq α] [LawfulBEq α] [DecidableEq α] (F : ∀ q, T.R q) {draw : Prog T β} {p} (h : (dice draw).eval F = p) (x : α) (l) :
    ((dice (Faest.Group.lazily draw x l)).eval F).map (Prod.map id table) = ro (fun _ => p) x (table l) := by
  have : (table l).get x = l.lookup x := by
    induction l with
    | nil => rfl
    | cons e l ih => rw [List.lookup, ← ih]; refine (get_head ..).trans ?_; by_cases c : x = e.1 <;> simp [c, table, beq_eq_decide]
  rw [Faest.Group.lazily, ro, this]
  cases l.lookup x with
  | some a => simp [pure, dice, Comp.eval, PMF.pure_map]
  | none => simp only [bind, pure, dice_bind, eval_bind, h, dice, Comp.eval, PMF.map_bind, PMF.pure_map]; rfl

theorem eval_random (F : ∀ q, T.R q) (m) : (dice (S := T) (GF.random (m := m))).eval F = PMF.uniformOfFintype _ := by
  rw [GF.random, dice_bind, eval_bind, eval_bits]; exact uniform_map GF.mk ⟨fun _ _ => congrArg GF.val, fun x => ⟨x.val, rfl⟩⟩

theorem unif_four {A B C D E : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
    [Fintype E] [Nonempty E] (e : A × B × C × D ≃ E) :
    ((PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).bind fun b => (PMF.uniformOfFintype C).bind fun c =>
      (PMF.uniformOfFintype D).bind fun d => PMF.pure (e (a, b, c, d))) = PMF.uniformOfFintype E := by
  rw [← uniform_map e e.bijective, PMF.map, unif_prod]; simp only [unif_prod]; rfl

/-- All queries of a program of the note meet `P`. -/
def Only (P : T.Q → Prop) (p : Prog T α) : Prop := Asks P (dice p)

namespace Only
variable {P : T.Q → Prop}
theorem pure (a : α) : Only P (.pure a) := trivial
theorem bind {p : Prog T α} {f : α → Prog T β} (h : Only P p) (hf : ∀ a, Only P (f a)) : Only P (p.bind f) :=
  by rw [Only, dice_bind]; exact Asks.bind h hf
theorem lift {g : ∀ q : T'.Q, Prog T (T'.R q)} (h : ∀ q, Only P (g q)) (p : Prog T' α) : Only P (p.lift g) :=
  by rw [Only, dice_lift]; exact (asks_true _).subst fun q _ => h q
theorem simulate {g : ∀ q : T'.Q, σ → Prog T (T'.R q × σ)} (h : ∀ q s, Only P (g q s)) (p : Prog T' α) (s) : Only P (p.simulate g s) :=
  by rw [Only, dice_sim]; exact (asks_true _).sim (fun q s _ => h q s) s
theorem ask {q : T.Q} (h : P q) : Only P (Prog.ask q) := And.intro h fun _ => trivial
theorem bits (n) : Only P (Prog.bits n) := fun _ => trivial
theorem random (m) : Only P (GF.random (m := m)) := (bits _).bind fun _ => trivial
theorem vec {p : Prog T α} (h : Only P p) : ∀ n, Only P (p.vec n)
  | 0 => trivial
  | n + 1 => (vec h n).bind fun _ => h.bind fun _ => trivial
theorem mapList {f : α → Prog T β} (h : ∀ a, Only P (f a)) : ∀ l, Only P (Prog.mapList f l)
  | [] => trivial
  | a :: l => (h a).bind fun _ => (mapList h l).bind fun _ => trivial
theorem of_atMost {w : T.Q → Bool} {p : Prog T α} (h : p.AtMost w 0) : Only (w · = false) p := by
  induction p with
  | pure => trivial
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => cases e : w q <;> simp only [Prog.AtMost, e] at h; exacts [⟨e, fun r => ih r (h r)⟩, absurd h.1 (by decide)]
end Only

theorem run_silent (F : ∀ q, T.R q) (h : ∀ q, σ → PMF (T.R q × σ)) {p : Prog T α} (hp : Only (fun _ => False) p) (s) :
    (dice p).run h s = ((dice p).eval F).map (·, s) := by
  induction p with
  | pure a => simp only [dice, Comp.run, Comp.eval, PMF.pure_map]
  | unif n k ih => simp only [dice, Comp.run, Comp.eval, PMF.map_bind]; exact congrArg _ (funext fun i => ih i (hp i))
  | query q k ih => exact hp.1.elim

theorem run_first {Q} {R : Q → Type} (h : ∀ q, σ → PMF (R q × σ)) (c : Comp Q R (α × β)) (s) :
    (c.bind fun o => .pure o.1).run h s = (c.run h s).map fun o => (o.1.1, o.2) := by rw [run_bind]; rfl

theorem Only.lazily [BEq α] {P} {draw : Prog T β} (h : Only P draw) (x : α) (l) : Only P (Faest.Group.lazily draw x l) := by
  unfold Faest.Group.lazily; split
  exacts [trivial, h.bind fun _ => trivial]

variable (G : Protocol) {τ : Type} (h : ∀ q, τ → PMF (G.S.All.R q × τ)) (t : τ) (f : Protocol.Prf G)

def coinsEquiv : G.Ticket × Vector G.K (G.S.k + 2) × G.K × G.S.Table ≃ Protocol.Coins G :=
  ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun c => (c.s, c.δ, c.β, c.p), fun _ => rfl, fun _ => rfl⟩
instance : Fintype (Protocol.Coins G) := Fintype.ofEquiv _ (coinsEquiv G)
instance : Nonempty (Protocol.Coins G) := (coinsEquiv G).symm.nonempty

/-- A distinguisher of the note that runs the oracle `h` for the other functions itself, from the state `t`. -/
noncomputable def kinds (D : Prog G.PrfSig α) : Comp (Protocol.KeyName G × G.CoinsInput ⊕ Protocol.KeyName G × G.MaskInput)
    (SumR (fun _ => Protocol.Coins G) fun _ => G.Word) α := ((dice D).sim (fun
  | .fn q, t => .sample (h q t) .pure
  | .coins n x, t => .query (.inl (n, x)) fun a => .pure (a, t)
  | .mask n x, t => .query (.inr (n, x)) fun a => .pure (a, t)) t).bind fun o => .pure o.1

theorem withPrf_eq (F : G.S.Functions) (D : Prog G.PrfSig α) :
    ((dice (G.withPrf f D)).run h t).map Prod.fst = bothReal (PMF.uniformOfFintype _) f.coins f.mask (kinds G h t D) := by
  simp only [Protocol.withPrf, bothReal, kinds, rom, run_subst, bind, pure, dice_bind, dice_sim, dice, run_fst, run_sim, PMF.map_comp]
  rw [show ((t, []) : τ × Log _ _) = (fun u => (u.2, table u.1)) ([], t) from rfl,
    ← run_map (fun u => (u.2, table u.1)) fun q u => ((dice (G.realPrf f q u.1)).run h u.2).map fun o => (o.1.1, o.1.2, o.2), PMF.map_comp]
  · rfl
  · rintro (q | ⟨n, x⟩ | ⟨n, x⟩) ⟨l, t⟩
    · simp only [Protocol.realPrf, dice, Comp.run, pure, PMF.map_bind, PMF.pure_map]; rfl
    all_goals
      simp only [Protocol.realPrf, bind, pure, dice_bind, run_bind, run_silent F h ((Only.bits _).lazily _ _), dice, Comp.run, PMF.map_bind, PMF.pure_map,
        PMF.bind_bind, PMF.pure_bind, ← eval_lazily F (eval_bits F _), PMF.bind_map, Function.comp_def]
      rfl

theorem withRandom_eq (F : G.S.Functions) (D : Prog G.PrfSig α) : ((dice (G.withRandom D)).run h t).map Prod.fst = prfIdeal (secondKind (kinds G h t D)) := by
  have coins : (dice (G.randomCoins : Prog G.S.All _)).eval F = PMF.uniformOfFintype _ := by
    simp only [Protocol.randomCoins, bind, pure, dice_bind, eval_bind]; simp only [eval_word (T := G.S.All) F, eval_random (T := G.S.All) F]; exact unif_four (coinsEquiv G)
  have silent : Only (T := G.S.All) (fun _ => False) G.randomCoins :=
    .bind (.vec (.random _) _) fun _ => .bind (.vec (.random _) _) fun _ => .bind (.random _) fun _ => .bind (.vec (.random _) _) fun _ => trivial
  simp only [Protocol.withRandom, prfIdeal, secondKind, kinds, rom, bind, pure, dice_bind, dice_sim, dice, run_first, run_sim, PMF.map_comp]
  rw [show ((t, [], []) : τ × Log _ _ × Log _ _) = (fun u : G.Outputs × τ => (u.2, table u.1.1, table u.1.2)) (([], []), t) from rfl,
    ← run_map (fun u : G.Outputs × τ => (u.2, table u.1.1, table u.1.2))
      fun q u => ((dice (G.idealPrf q u.1)).run h u.2).map fun o => (o.1.1, o.1.2, o.2), PMF.map_comp]
  · rfl
  rintro (q | ⟨n, x⟩ | ⟨n, x⟩) ⟨l, t⟩
  · simp only [Protocol.idealPrf, dice, Comp.run, pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl
  all_goals
    simp only [Protocol.idealPrf, bind, pure, dice_bind, run_bind, run_silent F h (silent.lazily _ _), run_silent F h (((Only.random _).vec _).lazily _ _),
      dice, Comp.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, unif, ← eval_lazily F coins,
      ← eval_lazily F (eval_word F _ _), PMF.bind_map, Function.comp_def]
    rfl

def bySeed : Protocol.PrfQ G → Prop | .coins (.pair _) _ => False | _ => True

theorem experiment_only (A : G.Forger) : Only (T := G.PrfSig) (bySeed G) (G.experiment A) := by
  have call {α} (p : Prog G.S.All α) : Only (T := G.PrfSig) (bySeed G) (G.call p) := .lift (fun q => .ask (T := G.PrfSig) (q := .fn q) trivial) p
  have expand (pk sid l v) : Only (T := G.PrfSig) (bySeed G) (G.expandAll pk sid l v) := by
    induction l generalizing v with
    | nil => trivial
    | cons i l ih => exact ⟨trivial, fun _ => ih _⟩
  have masked {m} (sid) (x : Vector G.K m) (pad) : Only (T := G.PrfSig) (bySeed G) (G.maskedShares sid x pad) :=
    .bind (.bind (.vec (.vec (.random _) _) _) fun _ => trivial) fun _ => trivial
  refine .bind (.bind (call _) fun k => .bind (.simulate (fun q s => ?_) _ _) fun _ => trivial) fun _ => call _
  cases q <;> simp only [Protocol.oracles, bind, pure]
  · exact ⟨trivial, fun _ => trivial⟩
  all_goals repeat' first
    | exact .pure _ | exact call _ | exact expand .. | exact masked .. | (refine Only.mapList (fun _ => ?_) _; exact And.intro trivial fun _ => trivial)
    | (with_reducible refine .bind ?_ fun _ => ?_) | split

/-- The distinguishers for one key: number `j` among the seeds, and among the keys of pairs. -/
noncomputable def seedSolver (A : G.Forger) (j : ℕ) :=
  hybrid (PMF.uniformOfFintype _) f.coins j (firstKind (PMF.uniformOfFintype _) f.mask (kinds G h t (G.experiment A)))
noncomputable def pairSolver (A : G.Forger) (j : ℕ) := hybrid (PMF.uniformOfFintype _) f.mask j (secondKind (kinds G h t (G.experiment A)))

/-- The term for the PRF in the note's bound is a sum over `n q_p` seeds and `n (n - 1) / 2` pairs of advantages in the standard game. -/
theorem experiment_prf {p} {A : G.Forger} {q} (F : G.S.Functions) (hh : ∀ q t, Rolled (h q t)) (hA : Protocol.Bounded p A q) :
    (((dice (G.withPrf f (G.experiment A))).run h t).map Prod.fst true).toReal - (((dice (G.withRandom (G.experiment A))).run h t).map Prod.fst true).toReal =
      ∑ j ∈ Finset.range (G.n * q.presign), prfGap (PMF.uniformOfFintype _) f.coins (seedSolver G h t f A j) +
      ∑ j ∈ Finset.range (G.n.choose 2), prfGap (PMF.uniformOfFintype _) f.mask (pairSolver G h t f A j) ∧
    ∀ j, (seedSolver G h t f A j).QBound (G.n * q.presign) ∧ (pairSolver G h t f A j).QBound (G.n * q.round1) ∧
      Rolls (seedSolver G h t f A j) ∧ Rolls (pairSolver G h t f A j) := by
  obtain ⟨-, -, -, hc, hm, odd⟩ := Protocol.reductionCalls G _ A _ _ (Thr.Bounded.none hA) Thr.hold_none
  have c : (firstKind (PMF.uniformOfFintype _) f.mask (kinds G h t (G.experiment A))).QBound (G.n * q.presign) := by
    refine firstKind_cost _ _ _ ((cost_map ..).2 (cost_sim' ?_ ((dice_cost ..).1 hc) _))
    rintro (_ | _ | _) _
    exacts [.sample _ _ _ fun _ => .pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]
  have m : (secondKind (kinds G h t (G.experiment A))).QBound (G.n * q.round1) := by
    refine secondKind_cost _ ((cost_map ..).2 (cost_sim' ?_ ((dice_cost ..).1 hm) _))
    rintro (_ | _ | _) _
    exacts [.sample _ _ _ fun _ => .pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]
  have rolls : Rolls (kinds G h t (G.experiment A)) := by
    refine (Rolls.sim ⟨_, .refl _⟩ ?_ _).bind fun _ => .pure _
    rintro (_ | _ | _) _
    exacts [.sample (hh _ _) .pure, .query _ fun _ => .pure _, .query _ fun _ => .pure _]
  have both {P P' : G.PrfSig.Q → Prop} {D : Prog G.PrfSig Bool} (h : Only P D) (h' : Only P' D) : Only (fun x => P x ∧ P' x) D := by
    induction D with
    | pure => trivial
    | unif n k ih => exact fun i => ih i (h i) (h' i)
    | query x k ih => exact ⟨⟨h.1, h'.1⟩, fun r => ih r (h.2 r) (h'.2 r)⟩
  refine ⟨?_, fun j => ⟨hybrid_cost _ _ c j, hybrid_cost _ _ m j, hybrid_rolls _ _ (.unif _) (firstKind_rolls _ _ (.unif _) rolls) j,
    hybrid_rolls _ _ (.unif _) (secondKind_rolls rolls) j⟩⟩
  rw [withPrf_eq G h t f F, withRandom_eq G h t F]
  refine kinds_eq _ _ _ _ (fun n : Protocol.KeyName G => n matches .seed ..) (.first (.sim (both (experiment_only G A) (.of_atMost odd)) ?_ _)) (names_of_cost c) ?_
  · rintro (_ | ⟨_ | _, _⟩ | ⟨_ | _, _⟩) _ ⟨h, h'⟩ <;> first | exact fun _ => trivial | exact h.elim | cases h' <;> done | exact ⟨by simp, fun _ => trivial⟩
  · have := names_of_set (((Finset.univ ×ˢ Finset.univ).filter fun x : G.Party × G.Party => x.1 < x.2).image Protocol.KeyName.pair)
      (secondKind_asks (B := kinds G h t (G.experiment A)) (.first (.sim (Only.of_atMost odd) ?_ _)))
    · rwa [Finset.card_image_of_injective _ fun _ _ => Protocol.KeyName.pair.inj, Finset.card_product_filter_lt, Finset.card_fin] at this
    · rintro (_ | _ | ⟨_ | ⟨i, j⟩, _⟩) _ h <;> first | exact fun _ => trivial | exact ⟨trivial, fun _ => trivial⟩ | cases h | skip
      exact ⟨by simpa [Protocol.PrfQ.isOddMask] using h, fun _ => trivial⟩

end Games.N000008
