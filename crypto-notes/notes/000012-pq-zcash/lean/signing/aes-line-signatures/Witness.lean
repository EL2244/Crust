import Completeness
import Reads
/-! Evidence that the statements are not empty: an attacker that wins by guessing, a broken verifier that loses,
an honest run, and extraction from an honest signer. -/
open Finset BigOperators Sum Function
namespace AesLineSignature
open Line Line.Par OracleChains
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option exponentiation.threshold 600

section oracle
variable {In Y : Type} [Fintype In] [DecidableEq In] [Fintype Y] [Nonempty Y]
lemma χ_and (p q : Prop) : χ (p ∧ q) = χ p * χ q := by
  by_cases a : p <;> by_cases b : q <;> simp [χ, a, b]
/-- the output at a point z H is fresh for all that does not depend on it -/
lemma fresh (z : (In → Y) → In) (p : (In → Y) → Prop) (q : Y → Prop)
    (e : ∀ H y, z (update H (z H) y) = z H ∧ (p (update H (z H) y) ↔ p H)) :
    𝔼 H : In → Y, χ (p H ∧ q (H (z H))) = (𝔼 H, χ (p H)) * Pr q := by
  have hi : Involutive fun a : (In → Y) × Y => (update a.1 (z a.1) a.2, a.1 (z a.1)) := fun a => by
    simp [(e _ _).1]
  have := Fintype.expect_equiv hi.toPerm (fun a => χ (p a.1) * χ (q a.2)) (fun a => χ (p a.1 ∧ q (a.1 (z a.1))))
    fun a => by simp [χ_and, (e _ _).1, (e _ _).2]
  rw [← univ_product_univ, expect_product, expect_product] at this
  simpa only [Fintype.expect_const, ← mul_expect, ← expect_mul, Pr] using this.symm

open Classical in
/-- the function that a log defines -/
noncomputable def look (D : List (In × Y)) (z : In) : Y := if h : ∃ y, (z, y) ∈ D then h.choose else Classical.arbitrary Y
open Classical in
/-- the attacker that asks for the points of f in order, working out each from its log -/
noncomputable def follow (f : (In → Y) → List In) (z0 : In) (D : List (In × Y)) : In :=
  ((f (look D)).find? fun z => ¬ ∃ y, (z, y) ∈ D).getD z0
lemma follow_run {f : (In → Y) → List In} (hf : ∀ h h', Agree h h' (f h) (f h')) (z0) (H : In → Y) (n D)
    (i : ∀ p ∈ D, H p.1 = p.2 ∧ (p.1 ∈ f H ∨ p.1 = z0)) (c : {z | z ∈ f H ∧ ¬ ∃ y, (z, y) ∈ D}.ncard ≤ n) :
    (∀ p ∈ run (follow f z0) H n D, p.1 ∈ f H ∨ p.1 = z0) ∧ ∀ z ∈ f H, (z, H z) ∈ run (follow f z0) H n D := by
  classical
  induction n generalizing D with
  | zero =>
    refine ⟨fun p q => (i p q).2, fun z q => ?_⟩
    obtain ⟨y, m⟩ := not_not.1 fun k => (Set.eq_empty_iff_forall_notMem.1
      ((Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 c))) z ⟨q, k⟩
    exact (i _ m).1 ▸ m
  | succ n ih =>
    have e : follow f z0 D = ((f H).find? fun z => ¬ ∃ y, (z, y) ∈ D).getD z0 := by
      rw [follow, ← (hf H _).find _ fun z k => ?_]
      have k : ∃ y, (z, y) ∈ D := by simpa using k
      rw [look, dif_pos k]; exact (i _ k.choose_spec).1
    have s : ∀ p ∈ D, p ∈ step (follow f z0) D (H (follow f z0 D)) := fun p q => by
      unfold step; split_ifs <;> simp [q]
    have g : ∃ y, (follow f z0 D, y) ∈ step (follow f z0) D (H (follow f z0 D)) := by
      unfold step; split_ifs with q
      exacts [q, ⟨_, List.mem_cons_self⟩]
    refine ih _ (fun p q => ?_) ?_
    · unfold step at q; split_ifs at q
      · exact i p q
      rcases List.mem_cons.1 q with rfl | q
      · refine ⟨rfl, ?_⟩
        rw [e]; cases k : List.find? _ (f H)
        exacts [.inr rfl, .inl (List.mem_of_find?_eq_some k)]
      · exact i p q
    · cases k : (f H).find? fun z => ¬ ∃ y, (z, y) ∈ D
      · rw [Set.eq_empty_of_forall_notMem (s := {z | _ ∧ _}) fun z q => ?_]
        · simp
        · exact List.find?_eq_none.1 k z q.1 (decide_eq_true fun ⟨y, m⟩ => q.2 ⟨y, s _ m⟩)
      · rw [e, k] at g s ⊢
        refine Nat.le_of_lt_succ (lt_of_lt_of_le (Set.ncard_lt_ncard ?_) c)
        exact ⟨fun z q => ⟨q.1, fun ⟨y, m⟩ => q.2 ⟨y, s _ m⟩⟩, fun q =>
          (q ⟨List.mem_of_find?_eq_some k, by simpa using List.find?_some k⟩).2 g⟩
end oracle

variable {E Wd : Type} [Field E] [Field Wd] [Algebra B E] [CharP E 2] [CharP Wd 2] [Fintype E] [Fintype Wd]
  [DecidableEq Wd]
lemma Op_leaf {Ad Pay Dt Lb Pos Y X : Type} {T : Tr Ad Pay Dt Lb Pos Y} {D : List (((Ad × Pay) ⊕ X) × Y)} {p l s w}
    (o : T.Op D ∅ p l s w) (hl : 0 < l) : ∃ pay y, (inl (T.ad p 0, pay), y) ∈ D := by
  induction o with
  | zero => omega
  | wild _ m => simp at m
  | @step l _ _ _ _ m _ _ ih => exact l.eq_zero_or_pos.elim (fun e => ⟨_, _, e ▸ m⟩) ih
lemma sel_mem {Fs Ad Pay Y Dat : Type} {D : List (((Fs × Ad × Pay) ⊕ (ℕ × Y × Dat)) × Y)} {f z y}
    (m : (inl z, y) ∈ sel f D) : (inl (f, z), y) ∈ D := by
  induction D with
  | nil => simp [sel] at m
  | cons a D ih =>
    obtain ⟨a | a, _⟩ := a <;> rw [sel] at m
    · split_ifs at m with q
      · rcases List.mem_cons.1 m with e | m
        · cases e; subst q; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih m)
      · exact List.mem_cons_of_mem _ (ih m)
    · exact List.mem_cons_of_mem _ (ih m)

namespace Env
variable (η : Env E Wd) (kap : Out Wd → Fin 10 → E) (ak : Out Wd) (m : Fin 4 → Wd) (σ : Sig Wd)
/-- a log with one leaf in each tree has no slope -/
lemma no_slope {D : Log Wd} (q : ∀ p ∈ D, p.1.1.1.2.1 = 15 ∨ ∃ e l, p.1.1 = adr σ.f e (σ.x e) l) (f r U) :
    ¬ Slope ((η.wire kap).pts ((tree192 Wd).Lam (sel f (read D ++ [])) ∅ r)) U := by
  have : ∀ e x v, (e, x, v) ∈ (η.wire kap).pts ((tree192 Wd).Lam (sel f (read D ++ [])) ∅ r) → x = σ.x e := by
    rintro _ _ _ ⟨⟨⟨e, x⟩, w⟩, o, ⟨⟩⟩
    obtain ⟨pay, y, k⟩ := Op_leaf (o.resolve_left (by simp)) (Nat.succ_pos 9)
    obtain ⟨p, k, d⟩ := List.mem_map.1 (List.append_nil (read D) ▸ sel_mem k)
    have a : p.1.1.1 = (0, e.castSucc, x) := by
      refine kind_inj (.trans ?_ (kind_adr 0 (by omega) e x).symm)
      have d := congrArg Prod.fst d
      simp only [Prod.map, dec] at d
      cases c : kind p.1.1.1 <;> simp only [c, Sum.map_inl, Sum.map_inr, inl.injEq, reduceCtorEq, Prod.mk.injEq] at d
      rw [d.2.1]; simp [tree192, tr]
    rcases q p k with b | ⟨e', l, b⟩
    · rw [a] at b; exact absurd b (Fin.castSucc_lt_last e).ne
    · rw [b] at a
      unfold adr at a
      split_ifs at a
      · obtain rfl : e' = e := Fin.castSucc_injective _ (congrArg (·.2.1) a)
        exact (congrArg (·.2.2) a).symm
      · exact absurd (congrArg (·.1) a) (by decide : (15 : Fin 16) ≠ 0)
  rintro ⟨e, x, v, x', v', a, b, c, -⟩
  exact c ((this _ _ _ a).trans (this _ _ _ b).symm)

variable (κ : Fin 10 → E)
/-- the attacker that fixes σ and runs V on it -/
noncomputable def guess : Log Wd → Point Wd := follow (fun h => η.reads h κ ak m σ) (((0, 15, 0), 0), 0)
lemma guess_log (H : Point Wd → Out Wd) : (∀ z ∈ η.reads H κ ak m σ, (z, H z) ∈ run (η.guess ak m σ κ) H 165 []) ∧
    ∀ f r U, ¬ Slope ((η.wire kap).pts ((tree192 Wd).Lam
      (sel f (read (run (η.guess ak m σ κ) H 165 []) ++ [])) ∅ r)) U := by
  classical
  obtain ⟨a, b⟩ := follow_run (fun h h' => η.reads_agree κ ak m σ) (((0, 15, 0), 0), 0) H 165 [] (by simp) (by
    rw [show {z | _ ∧ _} = ↑(η.reads H κ ak m σ).toFinset by ext; simp, Set.ncard_coe_finset]
    exact (List.toFinset_card_le _).trans_eq (List.length_append.trans (η.calls H κ ak m σ _ ⟨0, 0, 0, 0⟩).1))
  refine ⟨b, η.no_slope kap σ fun p q => ?_⟩
  rcases a p q with c | c
  · simp only [reads, chains, List.mem_append] at c
    rcases c with c | (c | c) | c
    · exact .inr (mem_paths σ c)
    all_goals obtain ⟨i, -, e⟩ := mem_cpts c; exact .inl (by rw [e])
  · exact .inl (by rw [c])

/-- for a fixed σ, the challenges ch_2 and ch_3 are independent and uniform -/
lemma two_challenges (p2 p3 : Out Wd → Prop) :
    𝔼 H : Point Wd → Out Wd, χ (p2 (ch2 H ak m σ) ∧ p3 (η.ch3 H ak m σ (η.Zv H κ ak m σ))) = Pr p2 * Pr p3 := by
  classical
  have pa : ∀ {H H' : Point Wd → Out Wd} {τ i}, (∀ p : Point Wd, p.1.1 ≠ (τ, 15, i) → H p = H' p) →
      ∀ p ∈ paths H σ, H p = H' p := fun q p k => q p fun c => by
    obtain ⟨e, l, b⟩ := mem_paths σ k
    rw [b] at c
    unfold adr at c
    split_ifs at c <;> exact (Fin.castSucc_lt_last e).ne (congrArg (·.2.1) c)
  have cp : ∀ {H H' : Point Wd → Out Wd} {a}, (∀ p : Point Wd, p.1.1 ≠ a → H p = H' p) → ∀ {τ f st w n},
      (∀ i < n, (τ, 15, Fin.ofNat _ i) ≠ a) → ∀ p ∈ cpts H τ f st w n, H p = H' p := fun q _ _ _ _ _ r p k =>
    q p (by obtain ⟨i, hi, b⟩ := mem_cpts k; exact b ▸ r i hi)
  have up : ∀ (H : Point Wd → Out Wd) z y (p : Point Wd), p.1.1 ≠ z.1.1 → H p = update H z y p :=
    fun H z y p q => (update_of_ne (by rintro rfl; exact q rfl) ..).symm
  have a := fresh (fun H => cpt 2 0 (w2 σ) (ch1 H ak m σ) 0) (fun _ => True) p2 fun H y =>
    have q : ∀ p : Point Wd, p.1.1 ≠ (2, 15, 0) → _ := up H (cpt 2 0 (w2 σ) (ch1 H ak m σ) 0) y
    ⟨by rw [← ch1_eq ak m σ (pa q) (cp q (by decide))], .rfl⟩
  have b := fresh (fun H => let w := η.w3 H ak m σ (η.Zv H κ ak m σ)
    cpt 3 0 w (top (ch2 H ak m σ) (chain H 3 0 (ch2 H ak m σ) w 6)) 6) (fun H => p2 (ch2 H ak m σ)) p3 fun H y => by
    have q := up H (let w := η.w3 H ak m σ (η.Zv H κ ak m σ)
      cpt 3 0 w (top (ch2 H ak m σ) (chain H 3 0 (ch2 H ak m σ) w 6)) 6) y
    generalize update H _ y = H' at q ⊢
    replace q : ∀ p : Point Wd, p.1.1 ≠ (3, 15, 6) → H p = H' p := q
    have e1 := ch1_eq ak m σ (pa q) (cp q (by decide))
    have e2 := ch2_eq ak m σ e1 (cp q (by decide))
    refine ⟨?_, by rw [e2]⟩
    simp only [← η.w3_eq ak m σ e1 e2, Zv, ψ, ← e2]
    rw [← chain_eq (cp q (by decide))]
  simp only [true_and, χ_pos trivial, Fintype.expect_const, one_mul] at a
  exact b.trans (congrArg (· * _) a)

include η in
lemma Pr_box (a : Set (Wd × Wd)) (b c : Set Wd) :
    Pr (· ∈ a ×ˢ b ×ˢ c) = a.ncard * b.ncard * c.ncard / 2 ^ 256 := by
  rw [Pr_eq, η.hY, Set.setOf_mem_eq, Set.ncard_prod, Set.ncard_prod]; push_cast; ring
lemma good2 : 1 / 2 ^ 7 ≤ Pr fun y : Out Wd => y.2.2 ∈ η.low 6 ∧ η.pr y.1 ≠ 0 := by
  refine le_trans ?_ ((η.Pr_box {0}ᶜ .univ (η.low 6)).ge.trans (Pr_mono fun y q => ⟨q.2.2, by simpa using q.1⟩))
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_prod, η.hW, η.hW', η.hlow 6 (by omega)]; norm_num
lemma good3 (s : Set (Fin 15 → B)) : Pr (fun y : Out Wd => η.raw y.1 ∈ s ×ˢ {0} ∧ y.2.1 ∈ η.low 4) =
    s.ncard / 2 ^ 132 := by
  rw [show (fun y : Out Wd => _) = (· ∈ (η.raw ⁻¹' s ×ˢ {0}) ×ˢ η.low 4 ×ˢ .univ) by ext; simp, η.Pr_box,
    Set.ncard_preimage_of_injective_subset_range η.raw_bij.1 (by simp [η.raw_bij.2.range_eq]), Set.ncard_prod,
    Set.ncard_singleton, η.hW', η.hlow 4 (by omega)]
  push_cast; ring

/-- Under every key and message, the attacker that runs V on a fixed σ with x ≠ 0 leaves, with probability at least
2^-140, a log without Long and Triple that holds an accepted run. -/
lemma guess_accepted (hx : σ.x ≠ 0) : 1 / 2 ^ 140 ≤ 𝔼 H : Point Wd → Out Wd,
    χ (let D := run (η.guess ak m σ (kap ak)) H 165 []
      ((tree192 Wd).Spread (read D) ∧ NoLong (read D)) ∧ η.Logged kap [] D H ak m σ) := by
  have a := (mul_le_mul η.good2 (η.good3 {σ.x}).ge (by positivity) (le_trans (by positivity) η.good2)).trans_eq
    (η.two_challenges ak m σ (kap ak) _ _).symm
  have b := η.triple192 dec dec_inj (η.guess ak m σ (kap ak)) 165
  have c := η.long256 dec dec_inj (η.guess ak m σ (kap ak)) 165
  rw [Set.ncard_singleton] at a
  rw [show Nat.choose 165 3 = 735130 by decide +kernel] at b
  rw [show Nat.choose 165 2 = 13530 by decide +kernel] at c
  refine le_of_add_le_add_right (a := 735130 / 2 ^ 384 + 13530 / 2 ^ 256) (le_trans (by norm_num)
    (a.trans (le_trans ?_ (add_le_add_right (by exact_mod_cast add_le_add b c) _))))
  rw [prob, prob, ← expect_add_distrib, ← expect_add_distrib]
  refine expect_le_expect fun H _ => (χ_or (r := ¬ _ ∨ ¬ _) fun q => ?_).trans (add_le_add_right (χ_or id) _)
  have l := (η.guess_log kap ak m σ (kap ak) H).1
  rw [← not_and_or, or_iff_not_imp_right, not_not]
  exact fun s => ⟨s, fun p k => List.mem_append_left _ (l p (List.mem_append_left _ k)),
    .inl ⟨⟨q.1, Prod.ext q.2.1.1 q.2.1.2, q.2.2, hx⟩, fun p k => l p (List.mem_append_right _ k)⟩⟩
/-- the event of `sound_log` happens -/
theorem guess_forged (hx : σ.x ≠ 0) : 1 / 2 ^ 140 ≤ 𝔼 H : Point Wd → Out Wd,
    χ ((tree192 Wd).Spread (read (run (η.guess ak m σ (kap ak)) H 165 [] ++ [])) ∧
      η.Forged kap [] (run (η.guess ak m σ (kap ak)) H 165 [])) :=
  (η.guess_accepted kap ak m σ hx).trans (expect_le_expect fun H _ => χ_mono fun q => ⟨by
    rw [List.append_nil]; exact q.1.1, H, ak, m, σ, q.2, fun ⟨U, s, _⟩ => (η.guess_log kap ak m σ _ H).2 _ _ U s⟩)
/-- the event of `list_binding` happens -/
theorem guess_lost (hx : σ.x ≠ 0) : 1 / 2 ^ 140 ≤ prob dec (η.guess ak m σ (kap ak)) 165 fun D =>
    ((tree192 Wd).Spread (D ++ []) ∧ NoLong D) ∧ ∃ ρ, (η.wire kap).proto.bad [] D ρ ∅ :=
  (η.guess_accepted kap ak m σ hx).trans (expect_le_expect fun H _ => χ_mono fun q =>
    ⟨⟨by rw [List.append_nil]; exact q.1.1, q.1.2⟩, (η.wire kap).win_bad ⟨ak, _, η.logged_accept kap [] _ H ak m σ q.2,
      fun ⟨U, s, _⟩ => (η.guess_log kap ak m σ _ H).2 _ _ U s⟩⟩)
/-- the event of `line_sound` happens -/
theorem guess_missed (key) (hx : σ.x ≠ 0) : 1 / 2 ^ 140 ≤ 𝔼 H : Point Wd → Out Wd,
    χ (η.Missed (run (η.guess ak m σ (η.table key ak)) H 165 []) key) :=
  (η.guess_accepted (η.table key) ak m σ hx).trans (expect_le_expect fun H _ => χ_mono fun q =>
    ⟨H, ak, m, σ, q.2, fun ⟨_, _, ⟨U, s, _⟩, _⟩ => (η.guess_log _ ak m σ _ H).2 _ _ U s⟩)

/-- V without the comparison of x with ch_3 -/
def FreeX (h : Point Wd → Out Wd) : Prop := ((ch2 h ak m σ).2.2 ∈ η.low 6 ∧ η.ψ h ak m σ ≠ 0) ∧
  (η.raw (η.ch3 h ak m σ (η.Zv h κ ak m σ)).1).2 = 0 ∧ (η.ch3 h ak m σ (η.Zv h κ ak m σ)).2.1 ∈ η.low 4 ∧
  σ.x ≠ 0
/-- a broken verifier loses: with probability at least 2^-19 it accepts, from a log of 165 calls that has no slope -/
theorem freeX_loses (hx : σ.x ≠ 0) : 1 / 2 ^ 19 ≤ 𝔼 H : Point Wd → Out Wd, χ (let D := run (η.guess ak m σ κ) H 165 []
    η.FreeX ak m σ κ H ∧ (∀ z ∈ η.reads H κ ak m σ, (z, H z) ∈ D) ∧
      ∀ f r U, ¬ Slope ((η.wire kap).pts ((tree192 Wd).Lam (sel f (read D ++ [])) ∅ r)) U) := by
  have a := (mul_le_mul η.good2 (η.good3 .univ).ge (by positivity) (le_trans (by positivity) η.good2)).trans_eq
    (η.two_challenges ak m σ κ _ _).symm
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, show Fintype.card B = 256 from rfl,
    Fintype.card_fin] at a
  exact le_trans (by norm_num) (a.trans (expect_le_expect fun H _ => χ_mono fun q =>
    ⟨⟨q.1, q.2.1.2, q.2.2, hx⟩, η.guess_log kap ak m σ κ H⟩))

/-- **Extraction from an honest signer**: a log with the paths of two leaves of one tree is Ext -/
theorem honest_ext (h) (c : Coins Wd) (x) (D0 D : Log Wd)
    (hW : Valid (rel _ _ η.G' η.hG' (kap ak) : Rel η.S) (η.cont (pad c.Θ)).1.1) (e) {a b : B} (ab : a ≠ b)
    (q : ∀ y ∈ [a, b], ∀ p ∈ ppts h c.f e y (η.leafV c e y) (η.leafS c e y)
      (sibs h c.f e (η.leafV c e) (η.leafS c e) y), (p, h p) ∈ D ++ D0) :
    (η.wire kap).Ext (read D0) (read D) ak (l1 h ak m (η.opened h (kap ak) ak m c x)) := by
  have o : ∀ y ∈ [a, b], (e, y, η.cont (pad (c.r e)) + y • η.cont (pad c.Θ)) ∈ (η.wire kap).pts ((tree192 Wd).Lam
      (sel c.f (read D ++ read D0)) ∅ ((η.wire kap).root (Wire.ds (l1 h ak m (η.opened h (kap ak) ak m c x))))) :=
    fun y k => by
    refine ⟨((e, y), blocks h c.f e y (η.leafV c e y) (η.leafS c e y)
      (sibs h c.f e (η.leafV c e) (η.leafS c e) y) 10), .inr ?_,
      Prod.ext rfl (Prod.ext rfl ((η.asm_blocks h _ _ _ _ _ _).trans (η.cont_line c e y)))⟩
    rw [read, read, ← List.map_append]
    refine Op_path h _ _ _ _ _ _ (q y k) 9 (by omega) _ ?_
    rw [η.root_l1 kap h ak m _ e _ rfl]
    exact (root_node h c.f e (η.leafV c e) (η.leafS c e) y).trans
      (root_node h c.f e (η.leafV c e) (η.leafS c e) (x e)).symm
  refine ⟨_, ⟨e, a, _, b, _, o a (by simp), o b (by simp), ab, rfl⟩, η.cont (pad c.Θ), hW, congrArg _ ?_⟩
  rw [add_add_add_comm, two B, zero_add, ← add_smul, inv_smul_smul₀ fun z => ab ((ne_add B).1 z)]
end Env

/-- a hash on which every challenge is good, and ch_3 gives x -/
noncomputable def easy (x : Fin 15 → B) (z : Point K) : Out K :=
  (if z.1.1.1 = 3 then (env.raw_bij.2 (x, 0)).choose else (1, 0), 0, 0)
lemma easy_run (ak m) (σ : Sig K) (hx : σ.x ≠ 0) (z) : env.Run (easy σ.x) ak m σ z :=
  ⟨⟨Nat.zero_mod _, one_ne_zero⟩, (env.raw_bij.2 _).choose_spec, Nat.zero_mod _, hx⟩
/-- the hypotheses of completeness hold together, for the key data of a zero-free pair -/
theorem honest_run (ak m) : ∃ h c n4, let κ := env.keyData key0 (aes key0 plain0 + plain0)
    env.V h κ ak m (env.sign h κ ak m c) ∧
      env.V' h κ ak m (env.sign h κ ak m c) (env.hint h κ ak m (env.sign h κ ak m c) n4) := by
  obtain ⟨Θ, v⟩ := env.valid_slope _ _ zero_free
  have x : env.raw (env.raw_bij.2 (1, 0)).choose = (1, 0) := (env.raw_bij.2 _).choose_spec
  have := env.sign_accepted (easy 1) _ ak m ⟨Θ, 0, 0, 0, 0, 0, 0⟩ v ⟨Nat.zero_mod _, one_ne_zero⟩
    ⟨congrArg Prod.snd x, Nat.zero_mod _, (congrArg Prod.fst x).trans_ne one_ne_zero⟩
  exact ⟨_, _, 0, this, env.hint_accepted _ _ _ _ _ _ this (Nat.zero_mod _) (Nat.zero_mod _)⟩
/-- the key data under which s = t = 1 is a valid witness -/
noncomputable def freeData (_ : Fin 10) := pk env.be fun _ => lin Nc (1 + Lb 1)
lemma freeData_ne (pid y) : freeData ≠ env.keyData (ks pid) y := fun e => by
  have k : ∀ r : Fin 10, kOf (ks pid) y r = fun _ => 1 + Lb 1 := fun r => funext fun p => by
    have := (pack_zero env.be env.hbe fun p => lin Nc (kOf (ks pid) y r p) + lin Nc (1 + Lb 1)).1 (by
      simp only [map_add, mul_add, sum_add_distrib]
      exact CharTwo.add_eq_zero.2 (congrFun e r).symm) p
    exact N_bij.1 (CharTwo.add_eq_zero.1 this)
  have r : ∀ r : Fin 10, r ≠ 9 → ks pid (r + 1) = mix MC ((fun _ => 1 + Lb 1) + fun _ => β 0x63) := fun r n => by
    have := k r
    rw [kOf, if_neg n, st_add_iff] at this
    exact (mix_iff _ _).1 this
  have a : Fast.roundKey pid 2 = Fast.roundKey pid 1 := by
    simpa [ks_eq_fast, Fast.ks] using (r 1 (by decide)).trans (r 0 (by decide)).symm
  have b : Fast.roundKey pid 3 = Fast.roundKey pid 2 := by
    simpa [ks_eq_fast, Fast.ks] using (r 2 (by decide)).trans (r 1 (by decide)).symm
  have c := congrFun b 0
  rw [Fast.roundKey, a, ← a] at c
  conv_rhs at c => rw [Fast.roundKey, ← a]
  exact (by decide : β 2 ^ 2 ≠ β 2 ^ 1) (add_left_cancel (add_right_cancel c))
/-- **V does not test that the key data come from an AES key.** There are key data that no AES key and image give, and a slope whose
signatures V accepts under them, for every hash and good counters. Such counters exist for some hash. -/
theorem free_key_data : ∃ κ, (∀ pid y, κ ≠ env.keyData (ks pid) y) ∧ ∃ Θ, ∀ ak m,
    let good h (c : Coins K) := c.Θ = Θ ∧ ((env.sc2 h ak m c).2.2 ∈ env.low 6 ∧ env.pr (env.sc2 h ak m c).1 ≠ 0) ∧
      (env.raw (env.sc3 h κ ak m c).1).2 = 0 ∧ (env.sc3 h κ ak m c).2.1 ∈ env.low 4 ∧
      (env.raw (env.sc3 h κ ak m c).1).1 ≠ 0
    (∀ h c, good h c → env.V h κ ak m (env.sign h κ ak m c)) ∧ ∃ h c, good h c := by
  obtain ⟨Θ, e⟩ := env.cont_bij.2 ((fun _ => 1, 0), 0)
  have v : Valid (rel _ _ env.G' env.hG' freeData : Rel env.S) (env.cont (pad Θ)).1.1 :=
    congrArg (·.1.1) e ▸ (valid_iff _ _ _ _ (fun _ _ => 1 + Lb 1) _).2 fun r p => ⟨one_mul _, by
      rw [lin_add, NL_eq_M, show aB (fun _ => 1) r p = 1 by revert r p; decide +kernel]⟩
  have x : env.raw (env.raw_bij.2 (1, 0)).choose = (1, 0) := (env.raw_bij.2 _).choose_spec
  exact ⟨freeData, freeData_ne, Θ, fun ak m => ⟨fun h c g => env.sign_accepted h _ ak m c (g.1 ▸ v) g.2.1 g.2.2,
    easy 1, ⟨Θ, 0, 0, 0, 0, 0, 0⟩, rfl, ⟨Nat.zero_mod _, one_ne_zero⟩,
    congrArg Prod.snd x, Nat.zero_mod _, (congrArg Prod.fst x).trans_ne one_ne_zero⟩⟩
/-- the game counts runs of V' with any claims o' and o -/
theorem fold_forged (kap ak m) (σ : Sig K) (hx : σ.x ≠ 0) (o' o n4) : ∃ h y,
    env.Forged kap [] ((env.reads' h (kap ak) ak m σ ⟨o', o, y, n4⟩).map fun z => (z, h z)) := by
  let t := (Hs env.be 1 (env.Δ σ) (env.S.mB (env.conts σ)) 1).eval 1
  refine ⟨easy σ.x, fun k => env.unp (fun _ => t) k, easy σ.x, ak, m, σ, ⟨fun p k => List.mem_append_left _
    (List.mem_map_of_mem (List.mem_append_left _ k)), .inr ⟨_, ⟨easy_run ak m σ hx _, Nat.zero_mod _, Nat.zero_mod _, ?_⟩,
      fun p k => List.mem_map_of_mem (List.mem_append_right _ k)⟩⟩, fun ⟨U, s, _⟩ => env.no_slope kap σ ?_ _ _ U s⟩
  · show (Hc 1 1 _ _ _).eval (1 ^ _) = (Hs _ 1 _ _ 1).eval (1 ^ _)
    rw [one_pow, Hc]
    have := fun r => Lagrange.eval_interpolate_at_node (F := E) r (nd_inj (n := 19) (by omega))
      (mem_range.2 (show 1 < 19 by omega))
    rw [show nd 1 = (1 : E) from map_one _] at this
    exact (this _).trans (env.pair_unp (n := 36) (fun _ => t) 0 (by omega))
  · intro p k
    obtain ⟨z, k, e⟩ := List.mem_map.1 k
    rw [← e]
    simp only [Env.reads', Env.chains', Env.chains, List.mem_append] at k
    rcases k with c | (((c | c) | c) | c) | c
    · exact .inr (Env.mem_paths σ c)
    all_goals obtain ⟨i, -, e⟩ := mem_cpts c; exact .inl (by rw [e])
/-- the bound of `line_sound` is below 0.65 at 2^127 queries -/
theorem bound_127 : ((2 ^ 127 : ℕ) / 2 ^ 128 + (2 ^ 127).choose 2 / 2 ^ 256 + (2 ^ 127).choose 3 / 2 ^ 384 +
    (2 ^ 127).choose 4 / 2 ^ 549 + 90 / 2 ^ 200 : ℝ) < 0.65 := by
  have a := Nat.choose_le_pow_div (α := ℝ) 2 (2 ^ 127)
  have b := Nat.choose_le_pow_div (α := ℝ) 3 (2 ^ 127)
  have c := Nat.choose_le_pow_div (α := ℝ) 4 (2 ^ 127)
  generalize (Nat.choose (2 ^ 127) 2 : ℝ) = x, (Nat.choose (2 ^ 127) 3 : ℝ) = y, (Nat.choose (2 ^ 127) 4 : ℝ) = z at *
  norm_num [Nat.factorial] at *
  linarith
/-- the bound of `line_sound` is below 2^-120 at the 165 queries of the guessing attacker -/
theorem bound_165 : ((165 : ℕ) / 2 ^ 128 + (165).choose 2 / 2 ^ 256 + (165).choose 3 / 2 ^ 384 +
    (165).choose 4 / 2 ^ 549 + 90 / 2 ^ 200 : ℝ) < 1 / 2 ^ 120 := by
  rw [show Nat.choose 165 2 = 13530 by decide +kernel, show Nat.choose 165 3 = 735130 by decide +kernel,
    show Nat.choose 165 4 = 29772765 by decide +kernel]
  norm_num

/-! The parameters, relation, wire format and protocol of the page. -/
noncomputable def par0 := env.S
noncomputable def kap0 := env.keyData key0 (aes key0 plain0 + plain0)
noncomputable def rel0 : Rel par0 := rel _ env.hbe env.G' env.hG' kap0
noncomputable def wire0 : Wire par0 (tree192 K) Fs (Dat K) ((K × K) × K) := env.wire fun _ => kap0
noncomputable def proto0 : Proto (tree192 K) Fs (Dat K) := wire0.proto
noncomputable def sys0 := proto0.sys [] (fun l => Env.nx192 l.1) fun l c => by
  have kk : ∀ i j, (tree192 K).kk i j = 2 ^ (j - i) := fun i j => by simp [Tr.kk, tree192, tr]
  simp only [Tr.nx, kk]; exact le_rfl
/-- the masks fit, the field is large enough, and the relation has a valid and an invalid witness -/
theorem par0_rel0 : par0.Up ∧ par0.d < Nat.card AesLineSignature.E ∧ (∃ W, Valid rel0 W) ∧ ¬ Valid rel0 0 := by
  obtain ⟨Θ, v⟩ := env.valid_slope _ _ zero_free
  refine ⟨par_up _ env.hbe _ env.hG', ?_, ⟨_, v⟩, fun h => ?_⟩
  · rw [← Nat.card_congr env.pr.toEquiv, Nat.card_prod, env.hW]; exact (by decide : 16 < 2 ^ 64 * 2 ^ 64)
  · obtain ⟨_, -, z⟩ := (valid_aes _ env.hbe _ env.hG' key0 _ _).1 h
    exact (z 0 0).2.1 rfl
/-- two points of a line with a valid slope are good in rounds 1 and 2, for all challenges -/
theorem line_good : ∃ U, Valid rel0 U.1.1 ∧ ∀ e v g al γ,
    let Λ : Set (Fin 15 × B × Cont B AesLineSignature.E I (Fin 4)) := {(e, 0, v), (e, 1, v + U)}
    Slope Λ U ∧ ¬ par0.badRound1 Λ g ∧ ¬ badRound2 rel0 Λ g (par0.G g U) al γ := by
  obtain ⟨W, hW⟩ := par0_rel0.2.2.1
  refine ⟨((W, 0), 0), hW, ?_⟩
  have hU : Valid rel0 (((W, 0), 0) : Cont B AesLineSignature.E I (Fin 4)).1.1 := hW
  generalize (((W, 0), 0) : Cont B AesLineSignature.E I (Fin 4)) = U at *
  intro e v g al γ Λ
  have m : ∀ {e' x w}, (e', x, w) ∈ Λ → w = v + x • U ∧ (x = 0 ∨ x = 1) := fun h => by
    simp only [Λ, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp
  have d : ∀ x x' : B, v + x • U + (v + x' • U) = (x + x') • U := fun x x' => by
    rw [add_add_add_comm, two B, zero_add, add_smul]
  have s : ∀ {U'}, Slope Λ U' → U' = U := by
    rintro _ ⟨_, x, _, x', _, a, b, c, rfl⟩
    rw [(m a).1, (m b).1, d, inv_smul_smul₀ fun z => c ((ne_add B).1 z)]
  refine ⟨⟨e, 0, v, 1, v + U, by simp [Λ], by simp [Λ], zero_ne_one, ?_⟩, ?_, ?_⟩
  · rw [← add_assoc, two B]; simp
  · rintro (⟨_, _, a, b, c, -⟩ | ⟨_, _, _, _, a, b, c, -⟩)
    exacts [c ((s a).trans (s b).symm), c ((m a).1.trans (m b).1.symm)]
  · rintro (⟨_, _, _, _, _, a, b, c, -⟩ | ⟨_, a, c, -⟩)
    · rw [(m a).1, (m b).1, d, map_smul, two B] at c; exact c rfl
    · exact c (s a ▸ hU)
/-- one point in each tree is good in rounds 1 and 2, and some message makes it bad in round 3 -/
theorem points_bad (Key) (x : Fin 15 → B) (v : Fin 15 → Cont B AesLineSignature.E I (Fin 4)) (g R al γ) :
    let Λ := Set.range fun e => (e, x e, v e)
    ¬ par0.badRound1 Λ g ∧ ¬ badRound2 rel0 Λ g R al γ ∧ ∃ P Ac, badRound3 rel0 Key Λ g R al γ P Ac x := by
  intro Λ
  have m : ∀ {e y w}, (e, y, w) ∈ Λ → y = x e ∧ w = v e := by rintro _ _ _ ⟨_, ⟨⟩⟩; exact ⟨rfl, rfl⟩
  have s : ∀ {U}, ¬ Slope Λ U := fun ⟨_, _, _, _, _, a, b, c, _⟩ => c ((m a).1.trans (m b).1.symm)
  refine ⟨?_, ?_, _, fun j => if j = 16 then Z rel0 al (par0.mB v) (par0.mM v) (par0.Dx x) else 0,
    ⟨v, fun e => ⟨e, rfl⟩, fun _ => rfl, ?_⟩, fun ⟨_, a, _⟩ => s a⟩
  · rintro (⟨_, _, a, -⟩ | ⟨_, _, _, _, a, b, c, -⟩)
    exacts [s a, c ((m a).2.trans (m b).2.symm)]
  · rintro (⟨_, _, _, _, _, a, b, c, -⟩ | ⟨_, a, -⟩)
    · rw [(m a).1, (m b).1, (m a).2, (m b).2, two B, CharTwo.add_self_eq_zero, map_zero, zero_smul, add_zero] at c
      exact c rfl
    · exact s a
  · rw [sum_eq_single 16 (fun j _ h => by simp only [if_neg h, zero_mul]) fun h => (h par0.hd).elim,
      show par0.d - 16 = 0 from rfl, pow_zero, mul_one]
    exact (if_pos rfl).symm
/-- Theorem 9 for this protocol: the guessing attacker wins, and within the bound -/
theorem proto0_bounds : ∃ A, let p := Env.prob dec A 165 fun D =>
      ((tree192 K).Spread (D ++ []) ∧ NoLong D) ∧ ∃ ρ, proto0.bad [] D ρ ∅
    1 / 2 ^ 140 ≤ p ∧ p ≤ (165 : ℕ) / 2 ^ 128 + (165).choose 4 / 2 ^ 549 + 90 / 2 ^ 200 :=
  ⟨_, env.guess_lost (fun _ => kap0) 0 0 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ one_ne_zero,
    env.list_binding (fun _ => kap0) [] dec dec_inj _ 165 (by norm_num)⟩
#print axioms sys0
#print axioms par0_rel0
#print axioms line_good
#print axioms points_bad
#print axioms proto0_bounds
#print axioms Env.guess_forged
#print axioms Env.guess_lost
#print axioms Env.guess_missed
#print axioms Env.freeX_loses
#print axioms Env.honest_ext
#print axioms honest_run
#print axioms free_key_data
#print axioms fold_forged
#print axioms bound_127
#print axioms bound_165
end AesLineSignature
