import Vrf.Hash.Lms.Statement
import Vrf.Hash.OneInput.Proof.Bias
/-! Honest signatures, forks and bias. -/
noncomputable section
namespace Vrf.Hash.Lms
open Classical Common Vrf.Core Function Bias
open Quantum hiding mean mean_bind mean_map mean_mul mean_mono
open Quantum.Textbook (pr)
variable {Sg Msg X : Type} (s : Shape)
section
variable {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Point s.p Sg Msg → M Node} {H' : Point s.p Sg Msg → M' Node} (h : ∀ x, S.rel (H x) (H' x))
include h
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_start (k id q i) : S.rel (start s H k id q i) (start s H' k id q i) := by cases k; exacts [h _, S.pure _]
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_values (seed id q d) : S.rel (values s H seed id q d) (values s H' seed id q d) :=
  S.each fun _ => S.bind (sim_start s S h ..) fun _ => S.walk (fun _ _ => h _) ..
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_once (seed id q) : S.rel (once s H seed id q) (once s H' seed id q) := S.bind (sim_values s S h ..) fun _ => h _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_leaf (seed id q) : S.rel (leaf s H seed id q) (leaf s H' seed id q) := S.bind (sim_once s S h ..) fun _ => h _
theorem sim_key (seed id) : S.rel (key s H seed id) (key s H' seed id) := S.map _ (S.node (fun _ _ _ _ => h _) (sim_leaf s S h _ _) ..)
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_eval (seed pk q m) : S.rel (eval s H seed pk q m) (eval s H' seed pk q m) := S.bind (sim_once s S h ..) fun _ => h _
theorem sim_sign (seed pk q msg C) : S.rel (sign s H seed pk q msg C) (sign s H' seed pk q msg C) :=
  S.bind (h _) fun _ => S.bind (sim_values s S h ..) fun _ =>
    S.bind (S.siblings (fun _ _ _ _ => h _) (sim_leaf s S h _ _) ..) fun _ => S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_extract (id q π) : S.rel (extract s H id q π) (extract s H' id q π) :=
  S.bind (h _) fun _ => S.bind (S.each fun _ => S.walk (fun _ _ => h _) ..) fun _ => h _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (id q K π) : S.rel (root s H id q K π) (root s H' id q K π) := S.bind (h _) fun _ => S.climb (fun _ _ _ _ => h _) ..
theorem sim_verify (pk q m π) : S.rel (verify s H pk q m π) (verify s H' pk q m π) :=
  S.ite (S.bind (sim_extract s S h ..) fun _ => S.bind (sim_root s S h ..) fun _ => S.ite (S.map _ (h _)) (S.pure _)) (S.pure _)
end
section
variable {M : Type → Type _} [Monad M] [LawfulMonad M] (C : Cost M) {H : Point s.p Sg Msg → M Node} (h : ∀ x, C.le (H x) 1)
include h
omit [LawfulMonad M] in
theorem cost_extract (id q π) : C.le (extract s H id q π) (1 + (s.p * s.top + 1)) :=
  C.bind (h _) fun _ => C.bind (OneInput.cost_each C fun _ => C.mono (C.walk (fun _ _ => h _) ..) (by omega)) fun _ => h _
omit [LawfulMonad M] in
theorem cost_root (id q K π) : C.le (root s H id q K π) (1 + π.length) := C.bind (h _) fun _ => C.mono (C.climb (fun _ _ _ _ => h _) ..) (by omega)
theorem cost_verify (pk q m π) : C.le (verify s H pk q m π) (calls s) := by
  unfold verify; split
  · exact C.mono (C.bind (cost_extract s C h ..) fun _ => C.bind (cost_root s C h ..) fun _ =>
      C.ite (C.map _ (h _)) (C.mono (C.pure _) zero_le_one)) (by unfold calls; omega)
  · exact C.mono (C.pure _) (Nat.zero_le _)
end

variable (g : Point s.p Sg Msg → Node)
abbrev runI (id : Half) (q i a b : ℕ) (x : Node) : Node := run s (M := Id) g id q i a b x
abbrev extractI (id : Half) (q : ℕ) (π : Proof s Sg) : Node := extract s (M := Id) g id q π
abbrev rootI (id : Half) (q : ℕ) (K : Node) (π : List Node) : Node := root s (M := Id) g id q K π
abbrev verifyI (pk : Key) (q : ℕ) (m : Msg) (π : Proof s Sg) : Option Node := verify s (M := Id) g pk q m π
theorem run_self (id q i a x) : runI s g id q i a a x = x := by rw [runI, run, Nat.sub_self]; rfl
theorem run_succ (id q i x) {a b : ℕ} (h : a ≤ b) :
    runI s g id q i a (b + 1) x = g (.step id (ix q) (.ofNat _ i) (.ofNat _ b) (runI s g id q i a b x)) := by
  have := walkI_add (fun k x => g (.step id (ix q) (.ofNat _ i) (.ofNat _ (b + 1 - 1 - k)) x)) 1 (b - a) x
  rw [show 1 + (b - a) = b + 1 - a by omega] at this
  refine this.trans ?_
  simp only [show ∀ k, b + 1 - 1 - (1 + k) = b - 1 - k from fun k => by omega]; rfl
theorem run_run (id q i x) {a b e : ℕ} (h : a ≤ b) (k : b ≤ e) : runI s g id q i b e (runI s g id q i a b x) = runI s g id q i a e x := by
  induction e, k using Nat.le_induction with
  | base => exact run_self ..
  | succ e k ih => rw [run_succ _ _ _ _ _ _ k, ih, run_succ _ _ _ _ _ _ (h.trans k)]
theorem values_eq (seed id q d) : values s (M := Id) g seed id q d = fun i : Fin s.p => runI s g id q i 0 (d i) (start s (M := Id) g seed id q i) :=
  each_id _
theorem verify_some {pk q m π y} : verifyI s g pk q m π = some y ↔ π.2.2.2.length = s.h ∧
    rootI s g pk.salt q (extractI s g pk.salt q π) π.2.2.2 = pk.root ∧ y = g (.output pk (ix q) (extractI s g pk.salt q π) m) := by
  have : verifyI s g pk q m π = if π.2.2.2.length = s.h then if rootI s g pk.salt q (extractI s g pk.salt q π) π.2.2.2 = pk.root then
    some (g (.output pk (ix q) (extractI s g pk.salt q π) m)) else none else none := rfl
  simp only [this, Option.ite_none_right_eq_some, Option.some_inj, eq_comm (a := y)]
theorem extract_sign (seed id q msg C) :
    extractI s g id q (sign s (M := Id) g seed (key s (M := Id) g seed id) q msg C) = once s (M := Id) g seed id q := by
  have k : (key s (M := Id) g seed id).salt = id := Table.salt_append ..
  refine congrArg (fun y => g (.pub id (ix q) y)) ((each_id _).trans ((funext fun i => ?_).trans (values_eq ..).symm))
  show runI s g id q i _ _ (values s (M := Id) g seed _ q _ i) = _
  rw [values_eq, k]; exact run_run s g _ _ _ _ (Nat.zero_le _) (Nat.le_of_lt_succ (Fin.isLt _))
theorem correct : Correct := by
  refine ⟨fun _ _ s g seed id q m msg C => ?_, fun _ π h => by rw [size, h]; rfl⟩
  have k : (key s (M := Id) g seed id).salt = id := Table.salt_append ..
  have x := extract_sign s g seed id q msg C
  refine (verify_some s g).2 ⟨siblingsI_length .., ?_, by rw [k, x, eval, k]; rfl⟩
  rw [k, x]
  exact (show climbI _ 0 q _ (siblingsI (par s (M := Id) g _) (leaf s (M := Id) g seed _) s.h q) = _ by
    rw [k]; exact climbI_siblings (par s (M := Id) g id) (leaf s (M := Id) g seed id) q.2).trans (Table.root_append ..).symm
theorem meet_root (id q K K') {π π' : List Node} (l : π.length = π'.length) :
    Meet g (root s (noted g) id q K π) (root s (noted g) id q K' π') (K = K') :=
  (Meet.bind (.noted _ _) (Meet.climb (pt := fun l i a b => Point.inner id (ix (2 ^ (s.h - l - 1) + i)) a b)
    (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) _ _ _ _ l)).mono fun h => by injection h.1
theorem root_noted (id q K π) : (root s (noted g) id q K π).1 = rootI s g id q K π := sim_root s (Sim.value _) (fun _ => rfl) ..
theorem extract_holds : Extract := fun _ _ s g pk q m m' π π' a b ne => by
  obtain ⟨_, a⟩ := Option.ne_none_iff_exists'.1 a
  obtain ⟨_, b⟩ := Option.ne_none_iff_exists'.1 b
  obtain ⟨l, r, -⟩ := (verify_some s g).1 a
  obtain ⟨l', r', -⟩ := (verify_some s g).1 b
  obtain ⟨w, u, v, -⟩ := (meet_root s g _ q _ _ (l.trans l'.symm)).collides
    ((root_noted ..).trans (r.trans (r'.symm.trans (root_noted ..).symm))) ne
  exact ⟨w, u, v⟩
theorem unique : Unique := fun _ _ X s e => by
  have fv (H : X → Node) (pk c m π) : fixed H (verify s (oracle e) pk c m π) = .pure (verifyI s (H ∘ e) pk c m π) :=
    sim_verify s (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) ..
  have fx (H : X → Node) (id c π) : fixed H (extract s (oracle e) id c π) = .pure (extractI s (H ∘ e) id c π) :=
    sim_extract s (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) ..
  have two (E A) (hE : Tabled E All) : (scheme s e).forks E A ≤ collision E (oracle e) ((finder s e).run A ()) := tabled_le hE fun H => by
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ⟨c, p⟩ _ => ?_
    simp only [fixed_bind, fv, fx, PMF.pure_bind, fixed_compare _ (sim_root s _ (sim_logged e H) _ _ _ _) (sim_root s _ (sim_logged e H) _ _ _ _)]
    refine pure_true_le fun ⟨a, b, k⟩ => ?_
    obtain ⟨_, a'⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨_, b'⟩ := Option.ne_none_iff_exists'.1 b
    obtain ⟨l, -, y⟩ := (verify_some s _).1 a'
    obtain ⟨l', -, y'⟩ := (verify_some s _).1 b'
    obtain ⟨u, v, w⟩ := extract_holds _ _ s _ _ _ _ _ _ _ a b fun x => k (by rw [a', b', y, y']; exact congrArg (fun K => some ((H ∘ e) (.output _ _ K _))) x)
    rw [List.take_of_length_le l.le, List.take_of_length_le l'.le]
    exact (congrArg (fun o => Collides (H ∘ e) (Option.getD o _)) v).mpr w
  have adds : Adds (finder s e) All All (2 * calls s) := adds_finally fun ⟨c, p⟩ =>
    have x (id q π) := cost_extract s (Cost.calls _ All) (H := oracle e) (fun _ => ⟨le_rfl, fun _ => trivial⟩) id q π
    have r (id q K π) := cost_root s (Cost.state _ _ All) (cost_logged e) id q K π
    Law.calls_mono (calls_seq (x ..) fun _ => calls_seq (x ..) fun _ => calls_compare _ (r _ _ _ _) (r _ _ _ _)) (by
      have := List.length_take_le s.h c.2.2.2.2.2; have := List.length_take_le s.h p.2.2.2; unfold calls; omega)
  exact ⟨two, adds, rare_of e (fun A => two _ A (tabled_rom X)) adds⟩

def holds : Point s.p Sg Msg → Node → Prop | .inner _ _ l r, y => y = l ∨ y = r | _, _ => False
def inside : Point s.p Sg Msg → Prop | .output .. => False | _ => True
theorem leads_root (id q K π) : Leads g (inside s) (holds s) (root s (noted g) id q K π) :=
  have := leads_climb (g := g) (ok := inside s) (holds := holds s) (pt := fun l i a b => Point.inner id (ix (2 ^ (s.h - l - 1) + i)) a b)
    (fun _ _ _ _ => ⟨trivial, Or.inl rfl, Or.inr rfl⟩) 0 q (g (.leaf id (ix (2 ^ s.h + q)) K)) π
  (Leads.noted (x := Point.leaf ..) trivial).bind this.1 this.2
variable (e : Point s.p Sg Msg ↪ X)
@[reducible] def paths : Paths X Node Key (Fin (2 ^ s.h) × Msg) where
  Dg := Empty
  Sec := Node
  Pf := List Node
  keyed := ⟨fun u => u.2.elim Empty.elim fun K => e (.output u.1.1 (ix u.1.2.1) K u.1.2.2), by
    rintro ⟨⟨_, c, _⟩, ⟨⟨⟩⟩ | _⟩ ⟨⟨_, c', _⟩, ⟨⟨⟩⟩ | _⟩ h
    have h := e.injective h
    have := s.hh
    simp only [Point.output.injEq] at h
    cases Fin.ext (ix_inj (fin_lt (by omega) c) (fin_lt (by omega) c') h.2.1); simp [h]⟩
  opens a K π := if π.length = s.h then root s (oracle e) a.1.salt a.2.1 K π >>= fun r => pure (decide (r = a.1.root)) else pure false
  feeds _ y := Sum.elim (fun x => ∃ p, x = e p ∧ holds s p y) fun pk => y = pk.root
theorem run_root (H : X → Node) (id q K π) : Bias.run H (root s (oracle e) id q K π) =
    some ((root s (noted (H ∘ e)) id q K π).1, (root s (noted (H ∘ e)) id q K π).2.map e) :=
  sim_root s (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) ..
theorem paths_ok : (paths s e).Ok (2 / 2 ^ 256) := by
  have pl p (hp : inside s p) : (paths s e).Plain (e p) := by rintro ⟨⟨a, ⟨⟨⟩⟩ | _⟩, k⟩; exact (e.injective k ▸ hp : inside s _)
  have one (y : Node) : pr (unif Node) (· = y) = 1 / 2 ^ 256 := by rw [pr_eq_value, card_node]
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_, ?_, ?_, by positivity, ?_⟩
  · rintro H a K T ⟨π, r⟩ x hx
    obtain ⟨-, -, rfl⟩ := guarded (run_root s e ..) r
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact .inl (pl p (leads_root s _ _ _ _ _ p hp).1)
  · rintro H a K T ⟨π, r⟩ x hx -
    obtain ⟨-, k, rfl⟩ := guarded (run_root s e ..) r
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (leads_root s _ _ _ _ _ p hp).2.imp (·.trans k) fun ⟨p', a, b⟩ =>
      ⟨_, List.mem_map_of_mem a, pl p' (leads_root s _ _ _ _ _ p' a).1, p', rfl, b⟩
  · rintro H a K T K' T' ⟨π, r⟩ ⟨π', r'⟩
    obtain ⟨l, k, rfl⟩ := guarded (run_root s e ..) r
    obtain ⟨l', k', rfl⟩ := guarded (run_root s e ..) r'
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨w, -, c, u, v⟩ := (meet_root s _ _ _ _ _ (l.trans l'.symm)).collides (k.trans k'.symm) n
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem u), _, List.mem_append_right _ (List.mem_map_of_mem v),
      pl _ (leads_root s _ _ _ _ _ _ u).1, pl _ (leads_root s _ _ _ _ _ _ v).1, e.injective.ne c.1, c.2⟩
  · rintro x (t | pk)
    · by_cases k : ∃ p, t = e p
      · obtain ⟨p, rfl⟩ := k
        obtain ⟨l, r, b⟩ : ∃ l r, ∀ y, holds s p y → y = l ∨ y = r := by
          cases p with
          | inner _ _ l r => exact ⟨l, r, fun _ => id⟩
          | _ => exact ⟨default, default, fun _ => False.elim⟩
        refine (pr_mono _ fun y ⟨p', u, v⟩ => b y (e.injective u ▸ v)).trans ((pr_or ..).trans ?_)
        rw [one, one]; norm_num
      · exact (pr_false _ fun y ⟨p, u, _⟩ => k ⟨p, u⟩).trans_le (by positivity)
    · exact (one _).trans_le (by norm_num)
theorem paths_checks (pk : Key) (x : Fin (2 ^ s.h) × Msg) (π) : (paths s e).Checks (calls s) (fun _ : Unit => some (pk, x))
    ((fun y => (y.map ((), ·)).toList) <$> verify s (oracle e) pk x.1 x.2 π) :=
    ⟨_, fun _ => rfl, (cost_verify s (OneInput.plainCost X) (plain_oracle e) ..).bind (b := 0) fun _ => trivial, fun H L T r z hz => by
      rw [run_map, show Bias.run H _ = _ from sim_verify s (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) pk x.1 x.2 π] at r
      cases r
      dsimp only at hz ⊢
      rw [show (verify s (noted (H ∘ e)) pk x.1 x.2 π).1 = _ from sim_verify s (Sim.value _) (H := noted (H ∘ e)) (H' := H ∘ e) (fun _ => rfl) ..] at hz
      obtain ⟨y, a, rfl⟩ : ∃ y, verifyI s (H ∘ e) pk x.1 x.2 π = some y ∧ ((), y) = z := by simpa using hz
      obtain ⟨l, r, rfl⟩ := (verify_some ..).1 a
      have k : (extract s (noted (H ∘ e)) pk.salt x.1 π).1 = _ := sim_extract s (Sim.value _) (H := noted (H ∘ e)) (H' := H ∘ e) (fun _ => rfl) ..
      rw [verify, if_pos l, Log.bind_snd, k, Log.bind_snd, root_noted, if_pos r]
      refine ⟨_, rfl, extractI s (H ∘ e) pk.salt x.1 π, (root s (noted (H ∘ e)) pk.salt x.1 _ π.2.2.2).2.map e, List.mem_map_of_mem (by simp), rfl,
        ⟨π.2.2.2, ?_⟩, fun y hy _ => by simp only [List.map_append, List.mem_append]; exact .inr (.inl hy)⟩
      simp only [if_pos l, run_bind, run_root, root_noted, r, Option.bind_some, Prog.pure_eq, Bias.run, Option.map_some, decide_true, List.append_nil]⟩
theorem unbiased : Unbiased := fun _ _ X _ s e => by
  have := Bias.main.2.2.1 X Node _ _ _ (fun pk x π => verify s (oracle e) pk x.1 x.2 π) (paths s e) (calls s) _ (paths_ok s e) (paths_checks s e)
  rwa [← three] at this
end Vrf.Hash.Lms
