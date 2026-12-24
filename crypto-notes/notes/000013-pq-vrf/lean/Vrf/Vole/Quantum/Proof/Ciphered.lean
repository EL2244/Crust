import Vrf.Vole.Quantum.Proof.EndBoth
import Vrf.Vole.Statement.EndingsIdeal
import Vrf.Vole.Quantum.Proof.Ideal
import Vrf.Symmetric.Keys.Main
/-! # Leaves from an ideal cipher -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Symmetric.Keys Function Fintype Gadget
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Z' Salt F β : Type} {V : Z → Type} {V' : Z' → Type}

namespace Chain
variable (C : Chain R V Salt F) (f : (z : Z) → Prog Z' V' (V z))
def unvia (π : (C.via f).Later) : C.Later := ⟨π.m0, π.α, π.m1, π.msgs, π.a, π.c, π.ctr⟩
theorem rounds_via (k a h l) : (C.via f).rounds k a h l = (C.rounds k a h l).via f := by
  induction k generalizing h l with
  | zero => rfl
  | succ k ih => simp only [rounds, via_bind, ih]
theorem accepts_via (s σ x q π) : (C.via f).accepts s σ x q π = (C.accepts s σ x q (C.unvia f π)).via f := by
  simp only [accepts, replay, via_bind, rounds_via, via_pure]; rfl
theorem replay_via (s σ x q π) : (C.via f).replay s σ x q π = (C.replay s σ x q (C.unvia f π)).via f := by
  simp only [replay, via_bind, rounds_via]; rfl
theorem h₃_via (g s σ x q π) : (C.via f).h₃ g s σ x q π = C.h₃ (fun z => val g (f z)) s σ x q (C.unvia f π) := by
  rw [← val_replay, replay_via, val_via, val_replay]
end Chain
theorem seen_right {G U : Table (Two V' V)} {p : Prog Z V β} (h : Seen G U (p.via fun z => call (R := Two V' V) (.inr z))) :
    Seen (fun z => G (.inr z)) (fun z => U (.inr z)) p := by
  induction p with
  | ret a => exact seen_pure a
  | draw p k ih => exact ih _ h
  | ask z k ih => obtain ⟨a, b⟩ := seen_ask.1 h; exact seen_ask.2 ⟨a, ih _ b⟩

/-- A lucky last call of the transcript on the table t. -/
def View.pick {X : Space (S := S)} (μ : Ending X) {ε} (D : R.Doom ε) (PS : Tab R X → X.Salt → S.First → Set (Point S)) (n : ℝ) (t : Tab R X) (v : View R X) : Pt R X :=
  if h : ∃ k ∈ v.names, μ.Hits D PS n t v k then h.choose else .one (v.nm 0)
theorem View.pick_hits {X : Space (S := S)} {μ : Ending X} {ε} {D : R.Doom ε} {PS n} {g t : Tab R X} {v : View R X} (eP : PS t = PS g)
    (eT : ∀ y, y.cell ∈ v.names → μ.reads y → t y = g y) (h : ∃ k ∈ v.names, μ.Hits D PS n g v k) : μ.Hits D PS n g v (v.pick μ D PS n t) := by
  obtain ⟨k, hk, w⟩ := h
  have ex : ∃ k ∈ v.names, μ.Hits D PS n t v k := ⟨k, hk, w.1, eP ▸ w.2.1, eP ▸ w.2.2.table hk eT⟩
  obtain ⟨hk', w'⟩ := ex.choose_spec
  rw [View.pick, dif_pos ex]
  exact ⟨w'.1, eP ▸ w'.2.1, Ending.Wins.table hk' (fun y hy rd => (eT y hy rd).symm) (eP ▸ w'.2.2)⟩

variable {z : Sizes} {N NO Tops A κ B : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops] [Nonempty B]
  {T : Trees S (fun _ : κ × Bool × B => B) z.Salt} {e : Tops ≃ T.Tops} {sa : Salting R.St z.Sent z.Salt} {co : Coins z.Key z.Sent}
  {leaf : z.Salt → (i : Fin S.τ) → Idx (S.n i) → S.Seed → Prog (κ × Bool × B) (fun _ => B) (S.Tape i)}
  {μ : Ending (z.space S N NO Tops)} {C : (z.space S N NO Tops).Chain R} {d : C.D → z.D} (H : μ.Named d)
local notation "O" => ciphered (X := z.space S N NO Tops) T e leaf C sa co
local notation "Tb" => Table (Two (fun _ : κ × Bool × B => B) (Pt.Ans (R := R) (X := z.space S N NO Tops)))
instance (c : (κ × Bool × B) ⊕ Pt R (z.space S N NO Tops)) : Nonempty (Two (fun _ => B) Pt.Ans c) := by cases c <;> infer_instance
def Ending.Named.seen' (G : Tb) (x : R.St × Proof O) : View R (z.space S N NO Tops) :=
  H.view (fun y => G (.inr y)) x.1 x.2.sent (Ops.saltOf G O x) (Ops.firstOf G O x).1 (Ops.firstOf G O x).2 (C.unvia _ x.2.later)
variable (T e leaf sa co C) in
/-- One point for each challenge. -/
def onePS (u : κ → Equiv.Perm B) (g : Tab R (z.space S N NO Tops)) (σ : z.Salt) (F : S.First) : Set (Point S) :=
  Set.range fun c => (c, tagsOf O (tabs cipher id (u, g)) σ F c (chosen O (tabs cipher id (u, g)) σ F))
theorem leaf_val (u g σ i j s) : val (tabs cipher id (u, g)) (Ops.leaf O σ i j s) = val (cipher u) (leaf σ i j s) :=
  val_via _ _ (leaf σ i j s)
theorem onePS_near (u) {g g' : Tab R (z.space S N NO Tops)} (k : ∀ y, isLabel y → g' y = g y) : onePS T e sa co leaf C u g' = onePS T e sa co leaf C u g := by
  have a : ∀ σ i j s, val (tabs cipher id (u, g')) (Ops.leaf O σ i j s) = val (tabs cipher id (u, g)) (Ops.leaf O σ i j s) :=
    fun _ _ _ _ => by rw [leaf_val, leaf_val]
  have b : ∀ σ c x l, val (tabs cipher id (u, g')) (Ops.hash O σ c x l) = val (tabs cipher id (u, g)) (Ops.hash O σ c x l) :=
    fun _ _ _ _ => k _ rfl
  have c : chosen O (tabs cipher id (u, g')) = chosen O (tabs cipher id (u, g)) := by
    have : com O (tabs cipher id (u, g')) = com O (tabs cipher id (u, g)) := by funext σ i j s; exact congrArg Prod.fst (a σ i j s)
    funext σ F i j; simp only [chosen, this]
  have t : tagsOf O (tabs cipher id (u, g')) = tagsOf O (tabs cipher id (u, g)) := by funext σ F c s; simp only [tagsOf, a, b]
  funext σ F
  rw [onePS, c, t]; rfl
theorem label_free {y : Pt R (z.space S N NO Tops)} (h : isLabel y) : y.free := by cases y <;> first | rfl | cases h
variable (key : A × S.Seed ↪ κ) (pt : z.Salt × (Σ i, Idx (S.n i)) → A) (b b' : z.Salt × (Σ i, Idx (S.n i)) → B) (cut : S.Com ↪ B × B)
def twin (E : κ → Equiv.Perm B) (c : (z.Salt × Σ i, Idx (S.n i)) × B × B) : Prop :=
  Twice fun k => E (key (pt c.1, k)) (b c.1) = c.2.1 ∧ E (key (pt c.1, k)) (b' c.1) = c.2.2
def shownComs (y : (R.St × Proof O) × Tb) : Finset ((z.Salt × Σ i, Idx (S.n i)) × B × B) :=
  Finset.univ.image fun x : Σ i, Idx (S.n i) => ((Ops.saltOf y.2 O y.1, x), cut ((Ops.firstOf y.2 O y.1).1.1 x.1 x.2))
variable {key pt b b' cut} (hl : ∀ E σ i j s, cut (val (cipher E) (leaf σ i j s)).1 = (E (key (pt (σ, ⟨i, j⟩), s)) (b (σ, ⟨i, j⟩)),
  E (key (pt (σ, ⟨i, j⟩), s)) (b' (σ, ⟨i, j⟩))))
include hl in
theorem cipher_forces {ε} (D : R.Doom ε) (ok : μ.Ok R) (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) {u g x}
    (acc : val (tabs cipher id (u, g)) (μ.verify O x.1 x.2) = true) (no : D.False x.1 x.2.later.m0 x.2.later.m1) {U}
    (s : Seen (tabs cipher id (u, g)) U (μ.verify O x.1 x.2)) : let v := H.seen' (tabs cipher id (u, g)) x
    H.seen' U x = v ∧ (∀ y, Pt.cell y ∈ v.names → μ.reads y → U (.inr y) = g y) ∧
    ((∃ c ∈ shownComs cut (x, U), twin key pt b b' u c) ∨ ∃ k ∈ v.names, μ.Hits D (onePS T e sa co leaf C u) (card S.Chal) g v k) := by
  obtain ⟨a1, t, a2, a3⟩ := μ.accepted O _ x acc
  obtain ⟨c1, -, c3, c4, c5⟩ := a3 U s
  erw [Chain.h₃_via] at a2 c5
  erw [Chain.replay_via] at c4
  replace a2 := (val_via ..).symm.trans a2
  have w := Chain.saw_replay (seen_right c4) (seen_right c5)
  refine ⟨by rw [Ending.Named.seen', c1, c3]; exact H.same _ w, H.reads _ w a2, ?_⟩
  rcases onePoint _ _ S R O _ _ x.2 _ _ a1 with ⟨s, hs, i, j, hj, s', ne, eq⟩ | k
  · obtain ⟨s₀, e₀, hc, -⟩ := recover_some O _ _ (F := (Ops.firstOf _ O x).1) (q := (Ops.firstOf _ O x).2) a1
    obtain rfl := Option.some.inj (hs.symm.trans e₀)
    have cm (t) : cut (com O (tabs cipher id (u, g)) (Ops.saltOf (tabs cipher id (u, g)) O x) i j t) = _ :=
      (congrArg (fun y : S.Tape i => cut y.1) (leaf_val u g _ i j t)).trans (hl u _ i j t)
    refine .inl ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, j⟩), s', s i j, ne, ?_, ?_⟩ <;> dsimp only <;> rw [c1, c3, ← hc i j hj]
    · rw [← eq, cm]; exact ⟨rfl, rfl⟩
    · rw [cm]; exact ⟨rfl, rfl⟩
  · obtain ⟨k, hk, w⟩ := H.found x.2.sent (g := g) (D := D) (P := onePS T e sa co leaf C u g (Ops.saltOf (tabs cipher id (u, g)) O x)
      (Ops.firstOf (tabs cipher id (u, g)) O x).1) ok inj gr ⟨x.2.later.c, congrArg _ k.symm⟩ t a2 no
    refine .inr ⟨k, hk, H.names_at _ hk, Nat.cast_le.2 ?_, w⟩
    rw [onePS, ← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le
theorem coin_ok' {ε} (D : R.Doom ε) {n} (h : ∀ s π, NoDraw (μ.verify O s π) ∧ Law.Calls Qrom.all (μ.verify O s π) n) (o) :
    (μ.coin O D).Ok o n := by
  refine ⟨fun _ => (h ..).1, fun x => ?_, fun _ _ _ _ s => congrArg _ s.cutTo⟩
  have := (h x.1 x.2).2
  change Law.Calls o (μ.verify O x.1 x.2) n
  generalize μ.verify O x.1 x.2 = p at this
  clear h
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (this b hb)
  | ask y k ih => exact ⟨(Bool.toNat_le _).trans this.1, fun v => lawCalls_mono (ih v (this.2 v)) (Nat.sub_le_sub_left (Bool.toNat_le _) _)⟩

theorem brief_via {Z Z' α} {V : Z → Type} {V' : Z' → Type} {p : Prog Z V α} {n} (h : Brief p n) {f : (z : Z) → Prog Z' V' (V z)}
    (hf : ∀ z, Brief (f z) 1) : Brief (p.via f) n := by
  induction p generalizing n with
  | ret a => exact .pure _ _
  | draw p k ih => exact h.1.elim
  | ask z k ih => exact (hf z).bind_le (fun v => ih v ⟨h.1 v, h.2.2 v⟩) (by have := h.2.1; simp at this ⊢; omega)
theorem brief_recover {a b} (hT : ∀ σ c o, Brief (T.regrow σ c o) a) (hl : ∀ σ i j s, Brief (leaf σ i j s) b) (σ π) :
    Brief (Ops.recover O σ π) (a + (S.width * b + card S.E)) := by
  refine Brief.bind (brief_via (hT ..) fun _ => .call _) fun o => ?_
  rcases o with _ | o
  · exact .pure _ _
  refine Brief.bind (Brief.mono (Brief.allD (a := b) fun x => ?_) (by rw [card_leaves]; rfl)) fun _ => ?_
  · exact .ite (.pure _ _) (brief_via (hl ..) fun _ => .call _)
  refine Brief.bind (b := 0) (Brief.mono (Brief.all (a := 1) fun _ => ?_) (mul_one _).le) fun _ => .pure _ _
  exact .call (Sum.inr (Pt.label ..))
/-- The verifier's calls. -/
theorem brief_ciphered {a b c} (hT : ∀ σ c o, Brief (T.regrow σ c o) a) (hl : ∀ σ i j s, Brief (leaf σ i j s) b) (s)
    (acc : ∀ σ f q π, Brief (C.accepts s σ f q π) c) (π) : Brief (Ops.verify O s π) (1 + (a + (S.width * b + card S.E) + c)) := by
  refine Brief.bind (brief_via (by cases sa; exacts [brief_at _, .pure _ _, .pure _ _]) fun _ => .call _) fun σ =>
    Brief.bind (brief_recover hT hl σ π) fun y => ?_
  rcases y with _ | ⟨f, q⟩
  · exact .pure _ _
  · exact (congrArg (Brief · c) (C.accepts_via _ s σ f q π.later)).mpr (brief_via (acc ..) fun _ => .call _)
theorem brief_cipheredAt {a b c} (hT : ∀ σ c o, Brief (T.regrow σ c o) a) (hl : ∀ σ i j s, Brief (leaf σ i j s) b) (s)
    (rep : ∀ σ f q π, Brief (C.replay s σ f q π) c) (la : ∀ h i, Brief (C.last h i) 2) (π) :
    Brief (μ.verify O s π) (1 + (a + (S.width * b + card S.E) + (c + 2))) := by
  rw [μ.verify_eq]
  refine Brief.bind (brief_via (by cases sa; exacts [brief_at _, .pure _ _, .pure _ _]) fun _ => .call _) fun σ =>
    Brief.bind (brief_recover hT hl σ π) fun y => ?_
  rcases y with _ | ⟨f, q⟩
  · exact .pure _ _
  · exact ((congrArg (Brief · c) (C.replay_via _ s σ f q π.later)).mpr (brief_via (rep ..) fun _ => .call _)).bind fun h =>
      Brief.map _ (brief_via (f := fun z => call (R := Two _ Pt.Ans) (.inr z)) (la h π.later.ctr) fun _ => .call _)

theorem cipherEndLeaves_of (ch : ChainedIdeal) : CipherEndLeaves := by
  intro S R z N NO Tops A κ B _ _ _ _ _ _ _ T e leaf sa co μ ε D key pt b b' cut r n ok inj gr h1 h2 h3 h4 h5 hl O' E₀ W brief
  have hard (Ω τ) := rowA Ω _ A κ B _ τ key pt b b' r h1 h2 h3 h4 h5
  have r0 : (0 : ℝ) ≤ r / card B := by positivity
  have nv' := le_nv S R
  have few {C} (y) : (shownComs (N := N) (NO := NO) (T := T) (e := e) (leaf := leaf) (sa := sa) (co := co) (C := C) cut y).card ≤ S.width :=
    Finset.card_image_le.trans (card_leaves ..).le
  have fr {C} (u) : Free (onePS (N := N) (NO := NO) T e sa co leaf C u) := fun g g' k => onePS_near u fun y hy => k y (label_free hy)
  refine ⟨fun c G RG E a p q d h t pl => ?_, fun M hM room hD G RG E a p q d h t pl => ?_⟩
  · refine (runningIdeal _ _ _ G _ _ _ _ _ _ RG _ cipher _ E a (μ.coin _ D) Pt.cell
      (fun u g k => (μ.runChain D (onePS T e sa co leaf (μ.running R c) u) (card S.Chal) c).lucky g Fin.elim0 k) (fun k => !k.free) (twin key pt b b')
      (shownComs cut) (fun y => ((μ.named_running c).seen' y.2 y.1).names) p q d h n (R.more + 3) 3 S.width _ _ (roundErr_nonneg ..) r0 t
      (fun u => let k := Ending.runChain_ok (μ := μ) D (card S.Chal) (fr (C := μ.running R c) u) c
        ⟨fun _ => nofun, nofun, fun _ _ _ _ _ => id, fun g m y l => ⟨(k.last g m y l).1, nofun⟩, k.rare⟩) hard few (fun _ => View.names_card _) (player_mark (fun _ _ => rfl) pl)
      (coin_ok' D (fun s π => brief _ s π (.inr ⟨c, rfl⟩)) _) fun u g x _ acc no => ?_).trans
      (mul_le_mul_of_nonneg_right (work_le _ _ (by norm_cast; omega)) (le_max_of_le_right r0))
    obtain ⟨a, -, b⟩ := cipher_forces (μ.named_running c) hl D ok inj gr acc no seen_cutTo
    exact b.imp_right fun ⟨k, hk, w⟩ => ⟨k, a ▸ hk, _, μ.running_script c _ _ _ _ _ _ _, w⟩
  have main (use : Prop) (D₀ : Type) [Fintype D₀] [Nonempty D₀] (κ₀ : z.Salt → D₀) (hκ : use → (unif z.Salt).map κ₀ = unif D₀)
      (bind : z.binds ∨ use ∨ ∃ e, sa = .direct e) (h₀ : M ≤ card D₀) (hs : use → sa = .hashed) : (μ.coin (O' (μ.chain R)) D).cheatsIdeal (unif _) cipher Pt.law E p ≤
      Core.work q d (h + n + (3 : ℕ) * S.width) * (r / card B) + chainBound (Core.work q d (h + n + 1)) (roundErr S z (card S.Chal) ε) M (R.more + 4) := by
    let PS := onePS T e sa co leaf (μ.chain R)
    let _ : ∀ u k, Fintype ((μ.digChain D (PS u) (card S.Chal) use κ₀ sa).Cell k) := fun _ k => inferInstanceAs (Fintype (Fib Pt.cell k))
    rw [← if_pos (c := ∀ u, (μ.digChain D (PS u) (card S.Chal) use κ₀ sa).Apart) (t := chainBound) (e := sharedBound) fun u => digChain_apart D (PS u) (card S.Chal) use κ₀ sa]
    let mix (g : Tab R (z.space S N NO Tops)) (U : Table (Two (fun _ : κ × Bool × B => B) Pt.Ans)) : Tab R _ :=
      fun y => if isLabel y then g y else U (.inr y)
    refine ch _ _ _ G _ _ _ _ _ _ RG _ cipher _ E a (μ.coin _ D) _ _ (fun u => μ.digChain D (PS u) (card S.Chal) use κ₀ sa) (fun k => !k.free)
      (fun y => !y.cell.free)
      isLabel (twin key pt b b') (shownComs cut)
      (fun u g y => (fun i => (μ.named_chain.seen' y.2 y.1).link i, (μ.named_chain.seen' y.2 y.1).pick μ D (PS u) (card S.Chal) (mix g y.2))) p q d h n 3 S.width _ _ M
      (roundErr_nonneg ..) r0 hM (Fin.cases h₀ fun _ => hD) t (fun u => ⟨Ending.digChain_ok D _ (fr u) hκ bind, rfl⟩) finite_label
      (fun y hy => by cases y <;> first | (cases hy; done) | exact Bool.false_ne_true) (fun u g g' y k => ?_) hard few
      (player_mark (fun _ _ => rfl) pl) (coin_ok' D (fun s π => brief _ s π (.inl rfl)) _) fun u g x _ acc no => ?_
    · rw [show mix g' y.2 = mix g y.2 from funext fun y => if_ctx_congr .rfl (k y) fun _ => rfl]
    · obtain ⟨a, r, b⟩ := cipher_forces μ.named_chain hl D ok inj gr acc no seen_cutTo
      refine b.imp_right fun w => ?_
      simp only [Ending.coin, a]
      generalize cutTo (tabs cipher id (u, g)) _ = U at r
      refine μ.digChain_hit D (PS u) _ κ₀ sa ?_ (fun u => ?_) (fun i hi => μ.chain_out _ _ _ _ _ _ _ hi)
        (View.pick_hits (onePS_near u fun y hy => if_pos hy) (fun y hy rd => by simp only [mix, r y hy rd, ite_self]) w)
      · cases sa <;> trivial
      · obtain rfl := hs u; rfl
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (work_le _ _ (c := h + n + (3 : ℕ) * S.width) (by norm_cast; omega)) r0)
    (chainBound_mono (work_nonneg ..) (work_le _ _ (c := h + n + 1) (by norm_cast; omega)) hM _))
  by_cases b : z.binds
  · exact main False z.D (fun _ => Classical.arbitrary _) nofun (.inl b) hD nofun
  · have room := room.resolve_left b
    cases sa with
    | hashed => exact main True z.Salt id (fun _ => PMF.map_id _) (.inr (.inl trivial)) room fun _ => rfl
    | direct c => exact main False z.D (fun _ => Classical.arbitrary _) nofun (.inr (.inr ⟨c, rfl⟩)) hD nofun
    | bare c => exact room.elim
end Vrf.Vole
