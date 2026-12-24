import Vrf.Hash.Clock.Statement.Broken
import Vrf.Hash.Clock.Proof.Correct
import Vrf.Hash.Clock.Proof.Count
import Vrf.Hash.Clock.Proof.Bytes
import Common.Tools.Prog
/-! One thief for the three broken owners: it asks for a signature in slot 0, steals, and signs another message for slot 0. -/
noncomputable section
namespace Vrf.Hash.Clock.Runs
open Classical Common Function Vrf.Ahead Vrf.Core
open scoped ENNReal
variable {X Z : Type}

section Thief
variable (S : Evolving X (fun _ => Node) Bool) (fin : Option S.Sig → S.St → Calls X S.Shown)
def thief : S.Thief := fun _ => do
  let σ ← call (R := Two _ S.Reply) (.inr (.sign false)); let u ← call (R := Two _ S.Reply) (.inr .steal)
  (fun a => (0, true, a)) <$> left (fin σ u)
theorem thief_calls {n : ℕ} (h : ∀ σ u, (fin σ u).Calls (fun _ => true) n) (i) : Law.Calls Sum.isLeft (thief S fin i) n :=
  Prog.Calls.law ⟨Nat.zero_le _, fun σ => ⟨Nat.zero_le _, fun u => Prog.Calls.map (by
    simpa [left] using Prog.Calls.via (k := 1) (o' := Sum.isLeft) (fun x => Prog.Calls.call (R := Two _ S.Reply) (.inl x)) (h σ u))⟩⟩
theorem thief_run (h : 0 < S.slots) : (S.game S.Wins).run (thief S fin) () = (do
    let k ← S.keygen; let r ← S.sign k.1 k.2 false; let a ← fin r.1 r.2
    (fun b => b = true ∧ r.1.isSome) <$> S.verify k.1 0 true a) := by
  have e : ∀ {α} (p : Calls X α) u, (left p).serve (S.game S.Wins).host u = (·, u) <$> p := fun p u => by
    rw [left, Common.serve_via]
    simp only [Common.serve_call]
    exact (Common.serve_still call p u).trans (by rw [Common.via_self])
  simp only [Quantum.Code.run, thief, Common.serve_seq, Common.serve_call, Common.serve_map, e]
  simp only [Evolving.game, Evolving.answer, bind_map_left, false_or, not_le.2 h, if_false,
      pure_bind, _root_.map_bind, LawfulMonad.bind_assoc,
    Functor.map_map, Evolving.Wins]
  congr 1; funext k; congr 1; funext r
  rcases r with ⟨_ | σ, u⟩ <;> simp [h]
variable [Finite Z] (ι : Z ↪ X)
/-- The program keeps to the points of ι, and has the value a under the table G. -/
def both (G : Z → Node) : Sim (Calls X) Id where
  rel p a := p.Calls (· ∉ Set.range ι) 0 ∧ fixed (extend ι G 0) p = .pure a
  pure _ := ⟨trivial, rfl⟩
  bind h k := ⟨Prog.Calls.bind h.1 fun a => (k a).1, (Sim.fixed _).bind h.2 fun a => (k a).2⟩
theorem both_call (G : Z → Node) (z : Z) : (both ι G).rel (oracle ι z) (G z) :=
  ⟨Prog.Calls.call_zero (R := fun _ => Node) (by simp) 0, congrArg PMF.pure (ι.injective.extend_apply ..)⟩
theorem both_bind {G : Z → Node} {α β : Type} {p : Calls X α} {a} {f : α → Calls X β} {b} (h : (both ι G).rel p a)
    (k : ∀ x, (f x).Calls (· ∉ Set.range ι) 0 ∧ (x = a → fixed (extend ι G 0) (f x) = .pure b)) : (both ι G).rel (p >>= f) b :=
  ⟨Prog.Calls.bind h.1 fun x => (k x).1, by
    show fixed _ _ = _
    rw [fixed_bind, show fixed _ p = _ from h.2, PMF.pure_bind]; exact (k a).2 rfl⟩
theorem lower (h : 0 < S.slots) (K : Node → Calls X (S.Pub × S.St)) (hK : S.keygen = sample (unif Node) >>= K)
    (win : (Z → Node) → Node → Prop) (bad bad' : (Z → Node) → Node → Prop) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (rel : ∀ G x, (both ι G).rel (do
      let k ← K x; let r ← S.sign k.1 k.2 false; let a ← fin r.1 r.2
      (fun b => b = true ∧ r.1.isSome) <$> S.verify k.1 0 true a) (win G x))
    (wins : ∀ G x, ¬ bad G x → ¬ bad' G x → win G x) (rare : ∀ x, (mean (U (Z → Node)) fun G => ind (bad G x)) = ε)
    (rare' : ∀ x, (mean (U (Z → Node)) fun G => ind (bad' G x)) = ε) : 1 - 2 * ε.toReal ≤ S.forges (rom X) (thief S fin) := by
  rw [Evolving.forges, thief_run S fin h, hK, LawfulMonad.bind_assoc,
    pr_table ι (o := (· ∉ Set.range ι)) (by simp) _ (Prog.Calls.sample_bind fun x => (rel 0 x).1)]
  refine le_of_le_of_eq ?_ (congrArg ENNReal.toReal (mean_congr _ (g := fun G => mean (unif Node) fun x => ind (win G x)) fun G _ =>
    Eq.symm ((mean_bind ..).trans (mean_congr _ fun x _ => (congrArg (mean · ind) (rel G x).2).trans (mean_pure ..)))))
  rw [mean_comm]
  generalize hW : (mean (unif Node) fun x => mean (U (Z → Node)) fun G => ind (win G x)) = W
  have fin : W ≠ ⊤ := hW ▸ mean_ne_top _ fun x => mean_ind_le_one ..
  have k : 1 ≤ W + (ε + ε) := by
    rw [← hW, ← mean_add_const]
    refine le_mean _ fun x _ => ?_
    nth_rewrite 1 [← rare x]
    rw [← rare' x, ← mean_add, ← mean_add]
    refine le_mean _ fun G _ => ?_
    by_cases a : bad G x; · rw [ind_pos a]; exact le_add_left le_self_add
    by_cases b : bad' G x; · rw [ind_pos b]; exact le_add_left le_add_self
    simp [ind_pos (wins G x a b)]
  have := ENNReal.toReal_mono (by finiteness) k
  rw [ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_add hε hε, ENNReal.toReal_one] at this
  linarith
end Thief

variable {s : Shape} {Msg : Type} {M : Type → Type _} [Monad M]
/-- Signs m for slot 0 with the first stolen key, at its own clock or at that of σ. -/
def forge (H : Point s Msg → M Node) (m : Msg) (own : Bool) (σ : Option (Sig s)) (u : State s) : M (Sig s × Unit) :=
  (fun r => (r.1.getD ⟨0, 0, 0, 0, []⟩, ())) <$> spend H ⟨0, 0, [], u.leaves⟩ m
    ((u.keys.take 1).map fun e => (e.1, e.2.1, if own then e.2.2 else σ.elim 0 (·.clock)))
theorem forge_calls (H : Point s Msg → Calls X Node) (h : ∀ p, (H p).Calls (fun _ => true) 1) (m own σ u) :
    (forge H m own σ u).Calls (fun _ => true) (s.tries + s.c.v * s.c.L + 2 ^ s.g) :=
  ((cost_spend (Cost.all _ fun _ => true) h ..).mono (by
    rw [one_mul, List.length_map]; gcongr; exact mul_le_of_le_one_right' (List.length_take_le ..))).map
/-- A key of the first run has no counter for m, at the clock of key o. -/
def Stuck (G : Point s Msg → Node) (x : Node) (k o : Fin s.m) (m : Msg) : Prop :=
  pick (fun c => G (.digest (s.key 0 k) (cut 16 (G (.clock x o))) (.ofNat _ 0) m c)) = none
theorem stuck [Finite Msg] (x : Node) (k o : Fin s.m) (m : Msg) :
    (mean (U (Point s Msg → Node)) fun G => ind (Stuck G x k o m)) = miss s.c ^ s.tries := by
  rw [← U_update (.clock x o), mean_comm, ← mean_const (U Node) (miss s.c ^ s.tries)]
  refine mean_congr _ fun v _ => ?_
  simp only [Stuck, update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
  exact (U_comp (pt := fun c => Point.digest (s.key 0 k) (cut 16 v) (.ofNat _ 0) m c) (fun c c' e => by cases e; rfl)
    fun row => ind (pick row = none)).trans (mean_none s)
variable {g : Point s Msg → Node} {y : Name s → Node} (h : Holds g y)
include h
theorem row_zero (m o) : row g y 0 m o = fun c => g (.digest (s.key 0 o) (cut 16 (g (.clock (sd y 0) o))) (.ofNat _ 0) m c) := by
  funext c; rw [row, Nat.zero_div, Nat.zero_mod, h.clock s.R_pos]
theorem forged {m o own σ} {u : State s} (p : pick (row g y 0 m o) ≠ none) (l : u.leaves = lv y)
    (e : ((u.keys.take 1).map fun e => (e.1, e.2.1, if own then e.2.2 else σ.elim 0 (·.clock))) = [ent y 0 (s.key 0 o)]) :
    let a := (forge (M := Id) g m own σ u).1
    root (M := Id) g 0 m a = some (roots y (s.tree (a.key 0))) := by
  obtain ⟨d, p⟩ := Option.ne_none_iff_exists'.1 p
  have a := h.spend (Nat.pos_of_neZero _) [] m [o]
  have b : (forge (M := Id) g m own σ u).1 = sig y (s.key (0 / s.w) o) (0 % s.w) d := by
    show (spend (M := Id) g _ m _).1.getD _ = _
    rw [e, l, show spend (M := Id) g ⟨0, 0, [], lv y⟩ m [ent y 0 (s.key 0 o)] = _ from Eq.trans (by
      rw [List.map_singleton, Nat.zero_div, Nat.zero_mod, spend_cons, spend_cons]; rfl) a]
    show Option.getD (Option.map _ (choose (row g y 0 m) [o]).1) _ = _
    rw [choose, p]; rfl
  rw [b]; exact accepts h (Nat.pos_of_neZero _) p
omit h
theorem finRange_two {n : ℕ} [NeZero n] (h : 1 < n) : ∃ l, List.finRange n = 0 :: ⟨1, h⟩ :: l := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact ⟨_, by rw [List.finRange_succ, List.finRange_succ]; rfl⟩

section Owners
variable (e : Point s (Unit × Bool) ↪ X) (hm : 1 < s.m) (hw : 1 < s.w)
abbrev mount (s : Shape) (X : Type) : Mount s X Bool (Unit × Bool) := .listed (pure ()) fun _ => ()
def Lost (S : Evolving X (fun _ => Node) Bool) : Prop := ∃ A : S.Thief,
  (∀ i, Law.Calls Sum.isLeft (A i) (s.tries + s.c.v * s.c.L + 2 ^ s.g)) ∧ 1 - 2 * (miss s.c ^ s.tries).toReal ≤ S.forges (rom X) A
/-- The verdict on a forgery for slot 0. -/
def verdict (G : Point s (Unit × Bool) → Node) (r : s.Roots) (a : Sig s) : Bool :=
  (root (M := Id) G 0 ((), true) a).elim false fun x => r (s.tree (a.key 0)) = x
variable {e} in
theorem rel_verify {H : Point s (Unit × Bool) → Calls X Node} {G G'} (h : ∀ p, (both e G).rel (H p) (G' p)) (p a) :
    (both e G).rel ((clocked H (mount s X)).verify p 0 true a) (verdict G' p.1.2 a.1) :=
  (both e G).bind (f' := fun o : Option Half => o.elim false fun x => decide (p.1.2 (s.tree (a.1.key 0)) = x)) (sim_root _ h ..) fun o => by
    cases o <;> exact (both e G).pure _
theorem verdict_of {G : Point s (Unit × Bool) → Node} {r a} (h : root (M := Id) G 0 ((), true) a = some (r (s.tree (a.key 0)))) :
    verdict G r a = true := by simp [verdict, h]
theorem sim_forge {M' : Type → Type _} [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M') {H : Point s Msg → M Node} {H'}
    (h : ∀ p, S.rel (H p) (H' p)) (m own σ u) : S.rel (forge H m own σ u) (forge H' m own σ u) := S.map _ (sim_spend S h ..)
variable {e} in
theorem rel_end {H : Point s (Unit × Bool) → Calls X Node} {G G'} (h : ∀ p, (both e G).rel (H p) (G' p)) (own r σ u) :
    (both e G).rel (do
      let a ← forge H ((), true) own σ u
      (fun b => b = true ∧ σ.isSome) <$> (clocked H (mount s X)).verify (((), r), r) 0 true a)
    (verdict G' r (forge (M := Id) G' ((), true) own σ u).1 = true ∧ σ.isSome) :=
  (both e G).bind (f' := fun a : Sig s × Unit => verdict G' r a.1 = true ∧ σ.isSome) (sim_forge _ h ..) fun _ =>
    (both e G).map _ (rel_verify h ..)
theorem first_key {G : Point s (Unit × Bool) → Node} {y} (h : Holds G y) {l} (n : pick (row G y 0 ((), false) 0) ≠ none) :
    ∃ d, spend (M := Id) G (conc y 0 (0 :: l)) ((), false) (conc y 0 (0 :: l)).keys =
      (some (sig y (s.key 0 0) 0 d), l.map fun o => ent y 0 (s.key 0 o)) := by
  obtain ⟨d, p⟩ := Option.ne_none_iff_exists'.1 n
  refine ⟨d, (h.spend (Nat.pos_of_neZero _) _ _ (0 :: l)).trans ?_⟩
  show (Option.map _ (choose (row G y 0 _) _).1, List.map _ (choose (row G y 0 _) _).2.1) = _
  rw [choose, p, Nat.zero_div, Nat.zero_mod]; rfl
include hw in
theorem later_zero (l) : later s 0 l = l := by
  have : s.w ≤ s.N := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [later, if_neg (by omega), if_neg (by rw [zero_add, Nat.mod_eq_of_lt hw]; omega)]
include hm
theorem late_lost : Lost (s := s) (late (oracle e) (mount s X)) := by
  refine ⟨thief _ fun σ u => forge (oracle e) ((), true) true σ u.1,
    thief_calls _ _ fun _ _ => forge_calls _ (fun p => Prog.Calls.call_one (R := fun _ => Node) (e p)) .., ?_⟩
  refine lower _ _ e (Nat.pos_of_neZero _) (fun x => (fun k => ((((), k.1), k.1), k.2, false)) <$> keygen (oracle e) x) (by simp)
    (fun G x => let k := keygen (M := Id) G x; let r := spend (M := Id) G k.2 ((), false) k.2.keys
      verdict G k.1 (forge (M := Id) G ((), true) true r.1 { k.2 with keys := r.2 }).1 = true ∧ r.1.isSome)
    (fun G x => Stuck G x 0 0 ((), false)) (fun G x => Stuck G x ⟨1, hm⟩ ⟨1, hm⟩ ((), true)) (miss_fin _)
    (fun G x => ?_) (fun G x a b => ?_) (fun _ => stuck ..) fun _ => stuck ..
  · have h := both_call e G
    simp only [bind_map_left, Bool.false_eq_true, if_false, pure_bind, LawfulMonad.bind_assoc]
    refine both_bind e (sim_keygen _ h x) fun k => ?_
    have := (both e G).bind (sim_spend _ h k.2 ((), false) k.2.keys) fun r => rel_end h true k.1 r.1 { k.2 with keys := r.2 }
    exact ⟨this.1, by rintro rfl; exact this.2⟩
  · obtain ⟨y, h, rfl⟩ := exists_holds G x
    obtain ⟨l, f⟩ := finRange_two hm
    rw [Stuck, ← row_zero h] at a b
    obtain ⟨d, p⟩ := first_key h (l := ⟨1, hm⟩ :: l) a
    simp only [h.keygen, f, p]
    exact ⟨verdict_of (forged h b rfl rfl), rfl⟩
include hw
theorem rolled_lost : Lost (s := s) (rolled (oracle e) (mount s X)) := by
  refine ⟨thief _ fun σ u => forge (oracle e) ((), true) false σ u,
    thief_calls _ _ fun _ _ => forge_calls _ (fun p => Prog.Calls.call_one (R := fun _ => Node) (e p)) .., ?_⟩
  refine lower _ _ e (Nat.pos_of_neZero _) (fun x => (fun k => ((((), k.1), k.1), k.2)) <$> keygen (oracle e) x) (by simp)
    (fun G x => let k := keygen (M := Id) G x; let r := spend (M := Id) G k.2 ((), false) k.2.keys
      verdict G k.1 (forge (M := Id) G ((), true) false r.1 (if r.1.isSome then tick (M := Id) G k.2 else k.2)).1 = true ∧ r.1.isSome)
    (fun G x => Stuck G x 0 0 ((), false)) (fun G x => Stuck G x 0 0 ((), true)) (miss_fin _)
    (fun G x => ?_) (fun G x a b => ?_) (fun _ => stuck ..) fun _ => stuck ..
  · have h := both_call e G
    simp only [bind_map_left, LawfulMonad.bind_assoc]
    refine both_bind e (sim_keygen _ h x) fun k => ?_
    have := (both e G).bind (sim_spend _ h k.2 ((), false) k.2.keys) fun r => (both e G).bind
      ((both e G).ite (c := r.1.isSome) (sim_tick _ h k.2) ((both e G).pure k.2)) fun u => rel_end h false k.1 r.1 u
    exact ⟨this.1, by rintro rfl; exact this.2⟩
  · obtain ⟨y, h, rfl⟩ := exists_holds G x
    obtain ⟨l, f⟩ := finRange_two hm
    rw [Stuck, ← row_zero h] at a b
    obtain ⟨d, p⟩ := first_key h (l := ⟨1, hm⟩ :: l) a
    simp only [h.keygen, f, p, Option.isSome_some, if_true, h.tick' (Nat.pos_of_neZero _), later_zero hw]
    exact ⟨verdict_of (forged h b rfl (by simp [conc, ent, sig, Nat.div_eq_of_lt hw])), trivial⟩
theorem shared_lost : Lost (s := s) (shared (oracle e) (mount s X)) := by
  refine ⟨thief _ fun σ u => forge (oracle e ∘ share) ((), true) false σ u,
    thief_calls _ _ fun _ _ => forge_calls _ (fun p => Prog.Calls.call_one (R := fun _ => Node) (e (share p))) .., ?_⟩
  refine lower _ _ e (Nat.pos_of_neZero _) (fun x => (fun k => ((((), k.1), k.1), k.2)) <$> keygen (oracle e ∘ share) x) (by simp)
    (fun G x => let k := keygen (M := Id) (G ∘ share) x; let r := sign (M := Id) (G ∘ share) k.2 ((), false)
      verdict (G ∘ share) k.1 (forge (M := Id) (G ∘ share) ((), true) false r.1 r.2).1 = true ∧ r.1.isSome)
    (fun G x => Stuck G x 0 0 ((), false)) (fun G x => Stuck G x ⟨1, hm⟩ 0 ((), true)) (miss_fin _)
    (fun G x => ?_) (fun G x a b => ?_) (fun _ => stuck ..) fun _ => stuck ..
  · have h : ∀ p, (both e G).rel ((oracle e ∘ share) p) ((G ∘ share) p) := fun p => both_call e G _
    simp only [bind_map_left]
    refine both_bind e (sim_keygen _ h x) fun k => ?_
    have := (both e G).bind (sim_sign _ h k.2 ((), false)) fun r => rel_end h false k.1 r.1 r.2
    exact ⟨this.1, by rintro rfl; exact this.2⟩
  · obtain ⟨y, h, rfl⟩ := exists_holds (G ∘ share) x
    obtain ⟨l, f⟩ := finRange_two hm
    replace a : pick (row (G ∘ share) y 0 ((), false) 0) ≠ none := by rw [row_zero h]; exact a
    replace b : pick (row (G ∘ share) y 0 ((), true) ⟨1, hm⟩) ≠ none := by rw [row_zero h]; exact b
    obtain ⟨d, p⟩ := Option.ne_none_iff_exists'.1 a
    have c : ck y (s.key 0 0) 0 = ck y (s.key 0 ⟨1, hm⟩) 0 := (h.clock s.R_pos 0).symm.trans (h.clock s.R_pos ⟨1, hm⟩)
    simp only [h.keygen, f, signs h (Nat.pos_of_neZero _), choose, p, Option.elim_some, Option.isSome_some, if_true, later_zero hw,
      Option.map_some]
    exact ⟨verdict_of (forged h b rfl (by simp [conc, ent, sig, Nat.div_eq_of_lt hw, c])), trivial⟩
end Owners
end Vrf.Hash.Clock.Runs
namespace Vrf.Hash.Clock
open Common Runs in
theorem broken : Broken := fun X e => by
  have k : ∀ S, Lost (X := X) (s := eights 13) S → Loses S := fun S ⟨A, c, p⟩ => by
    refine ⟨A, fun i => Law.calls_mono (c i) (by decide), le_trans ?_ p⟩
    have a : (2 : ℝ) ^ (-15.8 : ℝ) ≤ 2 ^ (-15 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have b : (2 : ℝ) ^ (-15 : ℝ) = 1 / 2 ^ 15 := by rw [Real.rpow_neg two_pos.le]; norm_num
    have c : (miss (eights 13).c ^ (eights 13).tries).toReal < _ := miss_13.2
    linarith
  exact ⟨k _ (late_lost e (by decide)), k _ (rolled_lost e (by decide) (by decide)), k _ (shared_lost e (by decide) (by decide))⟩
end Vrf.Hash.Clock
