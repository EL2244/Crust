import Vrf.Vole.AesHide.Proof.Quantum.PaddedCounts
import Vrf.Vole.AesHide.Proof.Quantum.Top
/-! # Pads move into the simulator's blocks -/
noncomputable section
namespace Vrf.Vole.Cipher.Padded
open Classical Common Nizk Gadget Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} {G α β γ : Type} {RG : G → Type} {wit : Wits (S := P.S) P.R RG} {a : P.St → Pads P}

def embed (b : Pads P) : Rest P := (0, fun p => b (.inl p.1), fun e => b (.inr e.1))
theorem squeeze_embed (b : Pads P) : squeeze P (embed b) = 0 := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun e => funext fun m => ?_))
  · simp only [squeeze, tape, embed, blk_add_self, Pi.zero_apply, dite_eq_ite, ite_self]; rfl
  · simp only [squeeze, embed, blk_add_self, Pi.zero_apply, dite_eq_ite, ite_self]; rfl
def shift (b : Pads P) (t : Lot P) : Lot P := { t with r := t.r + embed b }
def pad (b : Pads P) (y : Kept P) : Kept P := ⟨shift b y.toLot, y.m, y.log⟩
theorem blocks_pad (b) (y : Kept P) (w) : (pad b y).blocks w = embed b + y.blocks w := by
  simp only [Kept.blocks, pad, shift, Kept.told, fill, squeeze_add, squeeze_embed, add_zero]; abel
theorem ans_pad (b) (y : Kept P) (w j) : (pad b y).ans w j = ans y (w, b) j := by
  rcases j with p | p | e
  · rfl
  all_goals simp only [Kept.ans, ans, blocks_pad]; rfl
theorem coins_pad (b) (y : Kept P) (w K) : (pad b y).coins w K = y.coins w K := by
  have : ((pad b y).told w).coin ((pad b y).blocks w) = (y.told w).coin (y.blocks w) := funext fun j => by
    rw [blocks_pad]; cases j; exacts [rfl, zero_add _]
  simp only [Kept.coins, this]; rfl
variable (a) in
def padAll (l : Shelf P) : Shelf P := l.map fun e => (e.1, e.2.1, e.2.2.map fun y => pad (a y.m.s) y)
theorem via_trying {t : Trial P} {t' : Cipher.Trial P} {yes no yes' no'} (st : t'.st = t.st) (h : ∀ w, t.Passes (w, a t.st) ↔ t'.Passes w)
    (hy : ∀ w, (yes (w, a t.st) : Sim P RG β).via (replies wit a) = (yes' w).via (Cipher.replies wit))
    (hn : no.via (replies wit a) = no'.via (Cipher.replies wit)) :
    (trying t yes no).via (replies wit a) = (Cipher.trying t' yes' no').via (Cipher.replies wit) := by
  have e : (Cipher.trying t' yes' no').via (Cipher.replies wit) = Core.left (wit t'.st) >>= fun r =>
      ((r.bind fun x => if t'.Passes x.1 then some x.1 else none).elim no' yes').via (Cipher.replies wit) := by
    rcases t' with g | g <;> rw [Cipher.trying, via_bind, via_call] <;>
      simp only [Cipher.replies, Wits.answer, bind_map_left] <;> congr!
  rw [e, st, trying, via_bind, via_call, replies, bind_map_left]
  refine bind_congr fun r => ?_
  rcases r with _ | x
  · exact hn
  · by_cases p : t'.Passes x.1
    · simp only [Option.bind_some, if_pos p, if_pos ((h _).2 p)]; exact hy _
    · simp only [Option.bind_some, if_neg p, if_neg (mt (h _).1 p)]; exact hn
theorem passes_ans (y : Kept P) (j x w) : (isAns y j x).Passes (w, a (isAns y j x).st) ↔ ((pad (a y.m.s) y).isAns j x).Passes w := by
  rcases j with p | p | e
  · rfl
  · exact Iff.of_eq (congrArg (· = x) (ans_pad (a y.m.s) y w (.inr (.inl p))).symm)
  · exact Iff.of_eq (congrArg (· = x) (ans_pad (a y.m.s) y w (.inr (.inr e))).symm)
theorem st_ans (y : Kept P) (j x) : (isAns y j x).st = y.m.s := by rcases j with p | p | e <;> rfl
theorem via_answer (l : Shelf P) : ∀ ν z, (answer (RG := RG) ν l z).via (replies wit a) =
    (Cipher.answer ν (padAll a l) z).via (Cipher.replies wit) := by
  induction l with
  | nil => exact fun ν z => by rw [answer_nil, padAll, List.map_nil, Cipher.answer_nil]; rfl
  | cons e l ih =>
    obtain ⟨s, σ, _ | y⟩ := e
    · intro ν z
      rw [show padAll a ((s, σ, none) :: l) = (s, σ, none) :: padAll a l from rfl]
      by_cases h : ∃ s', z = .inl (.salt s')
      · obtain ⟨s', rfl⟩ := h
        rw [answer_salt, Cipher.answer_salt]; split; exacts [rfl, ih ..]
      · rw [answer_none _ _ _ _ _ fun s' e => h ⟨s', e⟩, Cipher.answer_none _ _ _ _ _ fun s' e => h ⟨s', e⟩, ih]
    set y' := pad (a y.m.s) y
    have rest (ν z) : (below (RG := RG) ν l y z).via (replies wit a) = (Cipher.below ν (padAll a l) y' z).via (Cipher.replies wit) := by
      unfold below Cipher.below
      rw [show y'.shown z = y.shown z from rfl]
      cases y.shown z; exacts [ih .., rfl]
    rw [show padAll a ((s, σ, some y) :: l) = (s, σ, some y') :: padAll a l from rfl]
    rintro ν (z | ⟨k, f, x⟩ | ⟨K, x⟩)
    · by_cases h : ∃ σ' δ, z = .coins σ' δ
      · obtain ⟨σ', δ, rfl⟩ := h
        rw [answer_coins, Cipher.answer_coins, show y'.D = y.D from rfl]
        split
        · exact via_trying rfl (fun _ => .rfl) (fun _ => rfl) (rest ..)
        · exact rest ..
      · rw [answer_hash _ _ _ _ _ _ fun a b e => h ⟨a, b, e⟩, Cipher.answer_hash _ _ _ _ _ _ fun a b e => h ⟨a, b, e⟩, rest]
    · by_cases h : ∃ j, y.m.key j = k
      · rcases ν with _ | ν
        · rw [answer_lo_zero _ _ _ _ _ _ _ h, Cipher.answer_lo_zero _ _ _ y' _ _ _ h]; rfl
        have sa (j x) : (y'.isAns j x).st = (isAns y j x).st := by rcases j with p | p | e <;> rfl
        cases f
        · rw [answer_inv _ _ _ _ _ _ _ h, Cipher.answer_inv _ _ _ _ y' _ _ h]
          refine via_trying (sa ..) (passes_ans y _ _) (fun _ => rfl) ?_
          rw [via_bind, via_bind, ih]
          exact bind_congr fun v => via_trying rfl (fun _ => .rfl) (fun w => by rw [ans_pad]; exact ih ..) rfl
        · rw [answer_fwd _ _ _ _ _ _ _ h, Cipher.answer_fwd _ _ _ _ y' _ _ h]
          refine via_trying rfl (fun _ => .rfl) (fun w => by rw [ans_pad]; rfl) ?_
          rw [via_bind, via_bind, ih]
          exact bind_congr fun v => via_trying (sa ..) (passes_ans y _ _) (fun w => ih ..) rfl
      · rw [answer_lo _ _ _ _ _ _ _ _ h, Cipher.answer_lo _ _ _ _ y' _ _ _ h, ih]
    · by_cases h : ∃ δ, K = y.κ δ
      · rcases ν with _ | ν
        · rw [answer_hi_zero _ _ _ _ _ _ h, Cipher.answer_hi_zero _ _ _ y' _ _ h]; rfl
        · rw [answer_hi_succ _ _ _ _ _ _ _ h, Cipher.answer_hi_succ _ _ _ _ y' _ _ h]
          exact via_trying rfl (fun _ => .rfl) (fun w => by rw [coins_pad]; rfl) (rest ..)
      · rw [answer_hi _ _ _ _ _ _ _ h, Cipher.answer_hi _ _ _ _ y' _ _ h, rest]
theorem map_leaves {Q : Type} {R : Q → Type} {T : α → Prop} {p : Prog Q R α} (h : Leaves T p) {f g : α → β} (e : ∀ x, T x → f x = g x) :
    f <$> p = g <$> p := by
  induction p with
  | ret x => exact congrArg Prog.ret (e x h)
  | draw ω k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg _ (funext fun r => ih r (h r))
theorem leaves_record {Z : Type} {V : Z → Type} {T : α → Prop} {p : Prog Z V α} (h : Leaves T p) (L) : Leaves (T ·.1) (record p L) := by
  induction p generalizing L with
  | ret x => exact h
  | draw ω k ih => exact fun b => ih b (h b) L
  | ask x k ih => rw [record_ask]; exact fun r => ih r (h r) _
theorem leaves_through {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {T : α → Prop} {p : Prog Q R α} (h : Leaves T p)
    (f : (x : Q) → Prog Q' R' (R x)) : Leaves T (p.via f) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r (h r)
theorem leaves_rest (s : P.St) (w x i c) : Leaves (·.s = s) (rest s w x i c) :=
  Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
    Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => rfl
variable [Fintype (Pt P)] {ν : ℕ}
theorem lots_shift (b : Pads P) (σ) : (lots σ).map (shift b) = lots σ := ext_mean fun φ => by
  simp only [lots, mean_map, mean_bind]
  exact mean_congr _ fun D _ => mean_congr _ fun B _ =>
    mean_unif_equiv (Equiv.addRight (embed b)) fun r => mean (unif (Blk × Blk)) fun x => φ ⟨(σ, D), B, r, x.1, x.2⟩
theorem same_keep (l : Shelf P) (s σ) : (Option.map (fun y => pad (a y.m.s) y) <$> (keep (RG := RG) ν l s σ).via (replies wit a)).Same
    ((Cipher.keep ν (padAll a l) s σ).via (Cipher.replies wit)) := by
  simp only [keep, Cipher.keep, via_bind, via_sample, _root_.map_bind]
  conv_rhs => rw [← lots_shift (a s) σ]
  refine .trans (.right _ fun t => .right _ fun x => .of_eq ?_) (Prog.Same.symm (Prog.Same.sample_map _ _ _))
  rw [show (shift (a s) t).plan = t.plan from rfl]
  generalize t.plan = π
  generalize (faker P).found π = f
  rcases f with _ | y
  · rfl
  simp only [Option.elim_some]
  have lv := leaves_rest s 0 (π, x) y.1 y.2
  generalize rest s 0 (π, x) y.1 y.2 = p at lv
  rw [via_map, via_map, via_via, via_via, Functor.map_map]
  refine (map_leaves (leaves_through (leaves_record lv []) _) fun r hr => ?_).trans (congrArg _ (congrArg (Prog.via · _) (funext fun z => ?_)))
  · simp only [Option.map_some, pad, hr]
  · show (Option.elim (Option.or _ _) _ _ : Sim P RG _).via _ = (Option.elim ((t.D.at z).or (if t.D.Starts z then some (tab t.B z) else none)) _ _ : Cipher.Sim P RG _).via _
    rcases Option.or _ _ with _ | v; exacts [via_answer .., rfl]
theorem same_host (c : Ask G (Z P) P.St Unit) (l : Shelf P) : (Prod.map id (padAll a) <$> (host ν c l).via (replies wit a)).Same
    ((simHost ν c (padAll a l)).via (Cipher.replies wit)) := by
  cases c with
  | other g => exact .refl _
  | hash z => simp only [host, simHost, via_map, Functor.map_map, via_answer]; exact .refl _
  | prove s _ =>
    simp only [host, simHost, padAll, List.find?_map, comp_def]
    rcases l.find? _ with _ | ⟨s', σ, _ | y⟩
    swap; · exact .refl _
    swap; · exact .refl _
    simp only [Option.map_none, via_bind, via_sample, said, via_call, replies, Cipher.replies, Wits.answer, _root_.map_bind,
      bind_map_left]
    refine .right _ fun σ => ?_
    rw [LawfulMonad.bind_assoc]
    refine .right _ fun r => ?_
    cases r with
    | none => exact .refl _
    | some x =>
      refine .trans (.of_eq ?_) (Prog.Same.left (same_keep (wit := wit) (a := a) l s σ) _)
      rw [bind_map_left]
      exact bind_congr fun y => by cases y <;> rfl
omit [Fintype (Pt P)] in
theorem same_served {Q : Type} {R : Q → Type} {h : (x : Q) → Shelf P → Sim P RG (R x × Shelf P)}
    {h' : (x : Q) → Shelf P → Cipher.Sim P RG (R x × Shelf P)}
    (e : ∀ x l, (Prod.map id (padAll a) <$> (h x l).via (replies wit a)).Same ((h' x (padAll a l)).via (Cipher.replies wit)))
    (p : Prog Q R α) : ((Prod.fst <$> p.serve h []).via (replies wit a)).Same ((Prod.fst <$> p.serve h' []).via (Cipher.replies wit)) := by
  rw [via_map, via_map, Common.via_serve, Common.via_serve]
  refine Math.serve_same (fun l l' => l' = padAll a l) (fun _ _ _ _ => .refl _) ?_ p rfl
  rintro x l _ rfl F F' hF
  refine .trans ?_ (Prog.Same.left (e x l) _)
  rw [bind_map_left]
  exact .right _ fun r => hF _ _ _ rfl
theorem alike : Alike := fun P _ ν G α RG wit a _ =>
  ⟨same_served same_host, same_served fun
    | .inl c, l => same_host c l
    | .inr s, l => .of_eq (by
      simp only [said, via_map, via_call, replies, Cipher.replies, Wits.answer, Functor.map_map, Option.isSome_map]; rfl)⟩
theorem hides : Hides := fun P _ _ ν G RG _ E wit p j q d h n ok ex gr hν hE hw off hp => by
  intro 𝓔
  rw [((Prog.Same.right _ fun a => (alike P ν G _ RG wit a ok).1 p).trans (Prog.Same.sample_const _ _)).pr]
  exact quantumHides P ν G RG E wit p j q d h n ok ex gr hν hE hw off hp
theorem share : Share := fun P s g f y w => by
  have e : mean (unif (Pads P)) (fun a => ind (a g = y + f w)) = 1 / 2 ^ 128 := by
    rw [← Math.mean_unif_update g]
    simp only [update_self, mean_const]
    rw [← card_blk, mean, tsum_eq_single (y + f w) fun b hb => by rw [ind_neg hb, mul_zero]]
    simp [unif, PMF.uniformOfFintype_apply]
  have : Core.mass (unif (Pads P)) {a | Trial.Passes (w, a) (.inr (s, g, f, y))} =
      (mean (unif (Pads P)) fun a => ind (a g = y + f w)).toReal := by
    rw [Core.mass, PMF.toOuterMeasure_apply, mean]
    refine congrArg _ (tsum_congr fun a => ?_)
    have i : Trial.Passes (w, a) (.inr (s, g, f, y)) ↔ a g = y + f w := by
      show a g + f w = y ↔ _
      rw [moved, add_comm, eq_comm]
    by_cases h : a g = y + f w <;> simp [Set.indicator, i, h]
  rw [this, e]; simp
end Vrf.Vole.Cipher.Padded
