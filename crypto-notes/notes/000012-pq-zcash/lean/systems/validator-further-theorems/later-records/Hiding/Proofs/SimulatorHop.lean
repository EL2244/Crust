import Hiding.Proofs.WithheldRelease
/-! The prover rarely aborts, and the step to the simulator is exact outside a rare set of challenges. -/
open Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 300
namespace ByteValidator.WithheldRelease
open TapeTheorems _root_.ByteValidator.Core MarkedBlocks
variable {α β S : Type} [Fintype S] [Nonempty S]
/-! One request. -/
variable {W : Warden} {B : Prover W.Files} {n : ℕ}
theorem bd {γ : Type} (f : β → Q γ) {n} (p) (k : Ans → Q β) (k') (h : ∀ y, (k y).bind f = k' y) : (Q.ask p n k).bind f = .ask p n k' := congrArg _ (funext h)
theorem rel_bind (c fl L J) (e : List Str → Q α) : release B n c fl L J e = (release B n c fl L J .done).bind e := by
  rw [release_eq, release_eq]
  symm
  exact rounds_rel (R := fun t t' => t.bind e = t') (e := .done) (e' := e) (fun _ _ _ _ _ _ _ _ h => chain_rel (R := fun t t' => t.bind e = t') (bd e) (fun p => bd e p _ _ fun _ => h _ fun _ => rfl) ..) (fun _ => rfl) ..
theorem app_bind (h q z pc L) (e : List Str → Q α) : approval (W := W) n h q z pc L e = (approval (W := W) n h q z pc L .done).bind e := by
  unfold approval; split <;> exact (press_bind e _ _ _ _ _ _ _ _ .done).symm
theorem al {P} (p) (k : Ans → Q α) (_ : Ans → Q α) (h : ∀ y, All P (k y)) : All P (.ask p none k) := ⟨nofun, h⟩
variable (B n)
noncomputable def svc (Z : Hg W.Files (List Str)) (o : Option (Lot × Luck)) : Q (List Str) := Z.play B n (fun _ => o) (fun y _ => .done y) 0
inductive Rq : Hg W.Files (List Str) → Prop | prove (c fl J) : Rq (.prove c fl J .out) | approve (fl q z pc) : Rq (.approve fl q z pc .out)
def Odd (Z : Hg W.Files (List Str)) (L : Lot × Luck) : Prop := ∃ c fl J, Z = .prove c fl J .out ∧ Formed B c fl J ∧ ¬ L.1.Plain B fl (hdX J)
variable {B n}
theorem odd_le (r : RareZ B) (Z) : (U (Lot × Luck)).P (Odd B Z) ≤ 1 / 2 ^ 201 := by
  by_cases x : ∃ L, Odd B Z L
  · obtain ⟨-, c, fl, J, rfl, f, -⟩ := x
    refine le_trans ?_ (r c fl J f)
    rw [Law.P, E_pair]
    exact Law.E_mono _ fun L => Law.E_le _ fun _ => ind_mono (by rintro ⟨_, _, _, ⟨⟩, -, h⟩; exact h)
  · exact Law.E_le _ fun L => (ind_neg fun h => x ⟨L, h⟩).trans_le (by positivity)
attribute [local irreducible] release approval in
theorem svc_le (p : Pass B n) (n0 : 0 < n) {Z} (q : Rq Z) (o g) : Bg (svc B n Z o) g (o.elim 0 fun L => ind (Odd B Z L) + 1 / 2 ^ 201) := by
  have c0 : 0 ≤ o.elim 0 fun L => ind (Odd B Z L) + 1 / 2 ^ 201 := by cases o; exacts [le_rfl, add_nonneg (ind_nonneg _) (by positivity)]
  have k : ∀ {P : Prop} {_ : Decidable P} {f : _ → Q (List Str)} {g}, (∀ L, o = some L → P → Bg (f L) g (ind (Odd B Z L) + 1 / 2 ^ 201)) →
      Bg ((o.filter fun _ => P).elim (.done []) f) g (o.elim 0 fun L => ind (Odd B Z L) + 1 / 2 ^ 201) := fun {P _ f g} h => by
    cases e : o.filter fun _ => P with
    | none => exact fun T ms => (Bg.done ..).trans c0
    | some L => obtain ⟨rfl, v⟩ := Option.filter_eq_some_iff.1 e; exact h L rfl (of_decide_eq_true v)
  cases q with
  | prove c fl J =>
    refine Bg.chain c0 _ _ _ _ _ _ _ [] g fun h z _ u => .ask c0 nofun fun a h' l v => k fun L _ ⟨x, f⟩ T ms => ?_
    by_cases o : Odd B (.prove c fl J .out) L
    · exact (pf01 ..).2.trans (by rw [ind_pos o]; norm_num)
    rw [rel_bind]
    refine (pf_ran (f' := fun y => if y = [] then flag 3 (.done []) else .done y) _ T _ _ ?_ fun y g l' r T ms => ?_).trans ?_
    · rw [release_eq]
      exact rounds_rel (R := fun t (_ : Q (List Str)) => All (·.u < 2) t) (tag' := default) (put' := default) (fun _ _ _ _ _ _ _ _ h => .chain (fun | _, rfl => one_lt_two) (fun _ => h _ fun _ => rfl) ..) (e := .done) (e' := .done) (fun _ => trivial) ..
    · split_ifs with e
      · subst e; rfl
      refine (Bg.all _ g (fun t m g' l2 => ?_) T ms).trans (pf01 ..).1
      refine p.1 c fl J L.1 g' y f ⟨z.1 :: z.2, ?_⟩ (ran_mono l2 r) e t m
      have := (Sq.gb' 1 rNx (hdX J).pre).mono (l.trans (l'.trans l2)) u
      dsimp only
      rw [dig, this, Option.bind_some, l2 _ _ (l' _ _ v), ← x]
      simp [Ans.out]
    · rw [← rel_bind, release_eq, ind_neg o, relT]
      simp only [if_neg (show ¬ n < 1 by omega)]
      exact (Bg.rounds (y := fun i k => rdz (L.1.ans i k)) (p := B.plain fl (hdX J)) (fun _ _ _ g T ms => by rw [if_neg nofun]; exact Bg.done ..) (List.finRange 7) _ _ _ _ [] _
        (by_contra fun w => o ⟨c, fl, J, rfl, f.1, w⟩) T ms).trans (by norm_num)
  | approve fl q z pc =>
    refine k fun L _ ⟨x, f⟩ T ms => ?_
    have a : All (·.u < 2) (approval (W := W) n (W.hm fl) q z pc L.2 .done) := by
      rw [approval_eq]
      exact idle_rel (R := fun t (_ : Q (List Str)) => All (·.u < 2) t) (t' := .done []) al (three_rel (R := fun t (_ : Q (List Str)) => All (·.u < 2) t) (tag' := default) (put' := default)
        (fun _ _ _ _ _ _ _ _ _ _ h => .chain (fun | _, rfl => two_pos) (fun _ => h _ rfl) ..) (e := .done) (e' := .done) fun _ => trivial)
    have z0 : ∀ (t : Q (List Str)) g, All (·.u < 2) t → Bg t g 0 := fun t => by
      induction t with
      | done => exact fun g _ T ms => Bg.done ..
      | ask _ _ _ ih => exact fun g h => .ask le_rfl (fun m e => by have := h.1 m e; omega) fun a _ _ _ => ih a _ (h.2 a)
    refine le_trans (le_of_eq_of_le (congrArg (pf T ⟨·, g, ms⟩) (Eq.trans (by unfold approval; rfl) (app_bind (W := W) (n := n) _ q z pc L.2 _)))
      ((pf_ran (f' := .done) _ T _ _ a fun y g _ r T ms => (Bg.all _ g (fun t m g' l => p.2 fl q z pc L.2 g' y x f (ran_mono l r) t m) T ms).trans (pf01 ..).1).trans ?_))
      (add_nonneg (ind_nonneg _) (by positivity))
    rw [Q.Goes.bind_done]; exact z0 _ _ a ..
theorem no_lot {P P'} {f f' : Lot × Luck → Q (List Str)} : (Option.filter P none).elim (.done []) f = (Option.filter P' none).elim (.done []) f' := rfl
attribute [local irreducible] release approval press callQ allQ lk vk in
theorem svc_eq (s : Same23 B) {Z} (q : Rq Z) : svc B 2 Z none = svc B 3 Z none ∧ ∃ e : Lot × Luck ≃ Lot × Luck, ∀ L, ¬ Odd B Z L → svc B 2 Z (some L) = svc B 3 Z (some (e L)) := by
  have k : ∀ {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {f f' : Lot × Luck → Q (List Str)} {L L'}, (P ↔ P') → (P → f L = f' L') →
      ((some L).filter fun _ => P).elim (.done []) f = ((some L').filter fun _ => P').elim (.done []) f' := fun {P _ _ _ _ _ _ _} i h => by
    by_cases x : P <;> simp [Option.filter_some, ← i, x, h]
  have t : ∀ {P : Prop}, (2 < 4 → P) ↔ (3 < 4 → P) := by simp
  cases q with
  | prove c fl J =>
    obtain ⟨e, h⟩ : ∃ e : Lot ≃ Lot, Guard B 2 c fl J → _ := (Classical.em _).elim (fun x => (s.1 c fl J x).imp fun _ h _ => h) fun x => ⟨.refl _, (absurd · x)⟩
    simp only [svc, Hg.play]
    exact ⟨congrArg _ (funext fun a => no_lot), e.prodCongr (.refl _), fun L o => congrArg _ (funext fun a => k (by rw [t]) fun x => (rel_bind ..).trans
      ((congrArg (Q.bind · _) (h x.2 L.1 (by_contra fun w => o ⟨c, fl, J, rfl, x.2.1, w⟩))).trans (rel_bind c fl (e L.1) J _).symm))⟩
  | approve fl q y pc =>
    obtain ⟨e, h⟩ : ∃ e : Luck ≃ Luck, B.ok fl [] ∧ (2 < 4 → pc = lk (W.hm fl) q.k (vk y)) → _ :=
      (Classical.em _).elim (fun x => (s.2 fl q y pc x.1 (x.2 (by decide))).imp fun _ h _ => h) fun x => ⟨.refl _, (absurd · x)⟩
    have := fun x L (f : _ → Q (List Str)) => (app_bind ..).trans ((congrArg (Q.bind · f) (h x L)).trans (app_bind ..).symm)
    simp only [svc, Hg.play, approval] at this ⊢
    exact ⟨no_lot, (Equiv.refl _).prodCongr e, fun L _ => k (by rw [t]) fun x => this x L.2 _⟩
/-! All requests. -/
def bind {Fl : Type} (f : α → Hg Fl β) : Hg Fl α → Hg Fl β
  | .out o => f o
  | .ask p k => .ask p fun a => bind f (k a)
  | .prove c fl J k => .prove c fl J fun y => bind f (k y)
  | .approve fl q z pc k => .approve fl q z pc fun y => bind f (k y)
  | .plant d k => .plant d (bind f k)
theorem play_two {γ : Type} (σ) (f : α → Hg W.Files β) (e : β → ℕ → Q γ) (Z) : (bind f Z).play B n σ e = Z.play B n σ fun y => (f y).play B n σ e := by
  induction Z <;> funext j <;> simp only [bind, Hg.play, *]
theorem play_loc {σ σ'} (e : α → ℕ → Q β) (Z : Hg W.Files α) : ∀ j, (∀ i, j ≤ i → σ i = σ' i) → Z.play B n σ e j = Z.play B n σ' e j := by
  induction Z with
  | out => exact fun _ _ => rfl
  | ask _ _ ih => exact fun j h => by simp only [Hg.play, fun a => ih a j h]
  | plant _ _ ih => exact fun j h => by simp only [Hg.play, ih j h]
  | prove _ _ _ _ ih | approve _ _ _ _ _ ih => exact fun j h => by simp only [Hg.play, h j le_rfl, fun y => ih y (j + 1) fun i l => h i (by omega)]
variable {R : ℕ}
abbrev cn (σ : Fin R → Lot × Luck) : ℕ → Option (Lot × Luck) := ((List.ofFn σ)[·]?)
/-- The coins of request j are fresh. -/
theorem split (v : Q β → ℝ) (Z) (k : List Str → Hg W.Files α) (e) (j) : let F := fun o => (U (Fin R → Lot × Luck)).E fun σ => v ((svc B n Z o).bind fun y => (k y).play B n (cn σ) e (j + 1))
    ((U (Fin R → Lot × Luck)).E fun σ => v ((svc B n Z (cn σ j)).bind fun y => (k y).play B n (cn σ) e (j + 1))) = if j < R then (U _).E fun L => F (some L) else F none := by
  intro F
  split_ifs with l
  · rw [resample ⟨j, l⟩, Law.E_comm]
    refine Law.E_congr _ fun L => Law.E_congr _ fun σ => congrArg v (congrArg₂ _ (by simp [cn, l]) (funext fun y => play_loc _ _ _ fun i u => ?_))
    simp only [cn, List.getElem?_ofFn]
    split
    exacts [congrArg _ (Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) ..), rfl]
  · exact Law.E_congr _ fun σ => by rw [show cn σ j = none by simp [cn, l]]
theorem ind_rq {P : (ℕ → (ℕ → Option (Lot × Luck)) → Q β) → ℕ → Prop} {e : α → β} (o : ∀ a j, P (fun _ _ => .done a) j)
    (a : ∀ (t : Q Ans) (f : Ans → ℕ → (ℕ → Option (Lot × Luck)) → Q β) j, (∀ g, Bg t g 0) → (∀ y, P (f y) j) → P (fun n σ => t.bind fun y => f y n σ) j)
    (r : ∀ Z (k : List Str → Hg W.Files α) j, Rq Z → (∀ y, P (fun n σ => (k y).play B n σ (fun y _ => .done (e y)) (j + 1)) (j + 1)) →
      P (fun n σ => (svc B n Z (σ j)).bind fun y => (k y).play B n σ (fun y _ => .done (e y)) (j + 1)) j) (Z : Hg W.Files α) :
    ∀ j, P (fun n σ => Z.play B n σ (fun y _ => .done (e y)) j) j := by
  have z : ∀ p m, (∀ x ∈ m, x.u ≠ 3) → ∀ g, Bg (Q.ask p m .done) g 0 := fun p m h g => .ask le_rfl h fun _ _ _ _ T ms => Bg.done ..
  induction Z with
  | out => exact o _
  | ask p _ ih => exact fun j => a _ _ j (z p none nofun) (ih · j)
  | plant _ _ ih => exact fun j => a _ _ j (z _ (some ⟨2, _, _, _, _, _⟩) fun | _, rfl => nofun) fun _ => ih j
  | prove c fl J k ih => exact fun j => (congrArg (P · j) (funext₂ fun n σ => play_bind ..)).mp (r _ k j (.prove c fl J) (ih · _))
  | approve fl q z pc k ih => exact fun j => (congrArg (P · j) (funext₂ fun n σ => play_bind ..)).mp (r _ k j (.approve fl q z pc) (ih · _))
theorem top_eq (Z r) : ∃ (Y : Hg W.Files (Out B.V)), ∀ n σ, Hg.top B Z n σ r = Y.play B n σ (fun y _ => .done y) 0 :=
  ⟨.ask [] fun _ => bind (fun y => bind (fun o => .out ⟨y.1, y.2.1, o.1, ⟨[], [], [], [], []⟩⟩) (y.2.2 r)) Z, fun n σ => by simp only [Hg.play, play_two]; rfl⟩
theorem cast_sub {j} (l : j < R) : ((R - j : ℕ) : ℝ) = (R - (j + 1) : ℕ) + 1 := by exact_mod_cast (by omega : R - j = R - (j + 1) + 1)
theorem _root_.ByteValidator.failsLe (n0 : 0 < n) (r : RareZ B) (p : Pass B n) : FailsLe B n := fun Z T R => Law.E_le _ fun x => by
  obtain ⟨Y, h⟩ := top_eq (B := B) Z x
  simp only [h]
  refine (Law.E_mono _ fun σ => pf_ge T _ fun _ m => (List.not_mem_nil m).elim).trans (ind_rq (e := id) (P := fun f j => ∀ T g ms, ((U (Fin R → Lot × Luck)).E fun σ => pf T ⟨f n (cn σ), g, ms⟩) ≤ (R - j : ℕ) / 2 ^ 200)
    (fun _ _ _ _ _ => Law.E_le _ fun _ => (Bg.done ..).trans (by positivity)) (fun t f j u v T g ms => (pf_bind (by positivity) v t T g ms).trans (add_le_of_nonpos_left (u g T ms)))
    (fun Z k j q v T g ms => ?_) Y 0 T _ _)
  have b := fun o => (pf_bind (by positivity) v (svc B n Z o) T g ms).trans (add_le_add (svc_le p n0 q o g T ms) le_rfl)
  rw [split (pf T ⟨·, g, ms⟩)]
  split_ifs with l
  · refine (Law.E_mono _ fun L => b (some L)).trans ?_
    have := odd_le r Z
    simp only [Option.elim_some, Law.E_add, Law.E_const, cast_sub l, Law.P] at this ⊢
    linarith
  · exact (b none).trans_eq (by rw [show R - (j + 1) = R - j by omega]; exact zero_add _)
theorem go_ask (p n) (k : Ans → Q α) (g ms a) : goZ ⟨.ask p n k, g, ms⟩ a = let y := (g p).getD (mix (n.bind fun m => if cZ p m a then m.put else none) a)
    ⟨k y, fun x => if x = p then some y else g x, ms ++ (n.map (p, ·)).toList⟩ := rfl
theorem mix_le {O : S → Prop} {u v : S → ℝ} {δ ε} (e : S ≃ S) (h : ∀ L, ¬ O L → u L ≤ v (e L) + δ) (b : ∀ L, u L ≤ 1 ∧ 0 ≤ v L + δ) (o : (U S).P O ≤ ε) : (U S).E u ≤ (U S).E v + δ + ε := by
  refine le_trans ?_ (add_le_add le_rfl o)
  rw [← E_equiv e v, ← Law.E_const (U S) δ, Law.P, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun L => (Classical.em (O L)).elim (fun x => ?_) fun x => (h L x).trans (le_add_of_nonneg_right (ind_nonneg _))
  rw [ind_pos x]; linarith [(b L).1, (b (e L)).2]
theorem out_bind {F : Option α → Prop} {f f' : S → β → Q α} {δ} (d : 0 ≤ δ) : let v := fun (t : S → Q α) (l : List Ans) g ms => (U S).E fun σ => ind (F (l.foldl goZ ⟨t σ, g, ms⟩).t.out)
    (∀ y l g ms, v (f · y) l g ms ≤ v (f' · y) l g ms + δ) → ∀ (t : Q β) l g ms, v (fun σ => t.bind (f σ)) l g ms ≤ v (fun σ => t.bind (f' σ)) l g ms + δ := by
  intro v h t
  induction t with
  | done => exact h _
  | ask _ _ _ ih =>
    rintro (_ | ⟨a, l⟩) g ms
    exacts [le_add_of_nonneg_right d, by simp only [v, Q.bind, List.foldl_cons, go_ask]; exact ih _ l _ _]
attribute [local irreducible] svc Hg.play Law.E in
theorem _root_.ByteValidator.hopSim (r : RareZ B) (s : Same23 B) : HopSim B := fun Z T R F => by
  simp only [Hg.pr, Law.P]
  rw [← Law.E_const (U Coin) (R / 2 ^ 200), ← Law.E_add]
  refine Law.E_mono _ fun x => ?_
  obtain ⟨Y, h⟩ := top_eq (B := B) Z x
  rw [Law.E_comm, Law.E_comm (U (Fin R → Lot × Luck)), ← Law.E_const (U (Tape T)) (R / 2 ^ 200), ← Law.E_add]
  simp only [h]
  refine Law.E_mono _ fun ω => ind_rq (e := id) (P := fun f j => ∀ (l : List Ans) g ms, let v := fun n => (U (Fin R → Lot × Luck)).E fun σ => ind (F (l.foldl goZ ⟨f n (cn σ), g, ms⟩).t.out)
    v 2 ≤ v 3 + (R - j : ℕ) / 2 ^ 200) (fun _ _ _ _ _ => le_add_of_nonneg_right (by positivity)) (fun t f j _ v => out_bind (by positivity) v t) (fun Z k j q v l g ms => ?_) Y 0 _ _ _
  obtain ⟨e0, e, he⟩ := svc_eq s q
  have b := fun t => out_bind (F := F) (by positivity) v t l g ms
  have sp := fun n => split (B := B) (n := n) (R := R) (fun t => ind (F (l.foldl goZ ⟨t, g, ms⟩).t.out)) Z k (fun y _ => .done (id y)) j
  dsimp only at sp b ⊢
  rw [sp, sp]
  split_ifs with u
  · refine (mix_le (δ := (R - (j + 1) : ℕ) / 2 ^ 200) e (fun L o => (he L o).symm ▸ b (svc B 3 Z (some (e L)))) (fun L => ⟨Law.E_le _ fun _ => ind_le_one _, (Law.E_nonneg _ fun _ => ind_nonneg _).trans (b (svc B 3 Z (some L)))⟩) (odd_le r Z)).trans ?_
    rw [cast_sub u, add_assoc, add_div]
    exact add_le_add le_rfl (add_le_add le_rfl (by norm_num))
  · rw [e0, show R - j = R - (j + 1) by omega]; exact b _
end ByteValidator.WithheldRelease
#print axioms ByteValidator.failsLe
#print axioms ByteValidator.hopSim
