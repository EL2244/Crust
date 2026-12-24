import Vrf.Hash.Clock.Statement.Joined
import Vrf.Hash.Secrecy.Proof.Chain
import Vrf.Core.Proof.Delta
/-! The chain tree above the signing keys: delayed programming, two openings, and honest proofs. After Vrf.Hash.Secrecy. -/
noncomputable section
namespace Vrf.Hash.Clock.Joined
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {X Msg : Type} {e : Spot Msg ↪ X} {s : ChainTree.Shape} {n : ℕ} {sub : Fin n → ℕ → Half}

/-- Keys of n owners, each by its own code. -/
theorem fixed_owners {ι Y β : Type} [Fintype ι] [Fintype Y] [Nonempty Y] {V : X → Type} (g : (x : X) → V x) {P : Fin n → Y → Prog X V β}
    {f : Fin n → Y → β} (h : ∀ u y, fixed g (P u y) = .pure (f u y)) (a : Fin n → ι) (ha : Injective a) :
    fixed g (each n fun u => sample (unif Y) >>= P u) = (unif (ι → Y)).map fun z u => f u (z (a u)) := by
  have k : fixed g (each n fun u => sample (unif Y) >>= P u) = (unif (Fin n → Y)).map fun z u => f u (z u) := by
    rw [unif_pi]; clear ha a
    induction n with
    | zero => exact (congrArg PMF.pure (Subsingleton.elim ..)).trans (PMF.pure_map (fun z u => f u (z u)) Fin.elim0).symm
    | succ n ih =>
      rw [each, fixed_bind, fixed_bind, show fixed g (sample (unif Y)) = unif Y from PMF.bind_pure _]
      simp only [fixed_bind, ih fun u => h u.succ, h, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
      refine Eq.trans ?_ (PMF.map_bind ..).symm
      refine congrArg _ (funext fun y => Eq.trans ?_ (PMF.map_bind ..).symm)
      refine congrArg _ (funext fun w => Eq.trans ?_ (PMF.pure_map ..).symm)
      exact congrArg PMF.pure (funext fun u => by cases u using Fin.cases <;> rfl)
  have : (unif (ι → Y)).map (· ∘ a) = unif (Fin n → Y) := by convert unif_comp (Y := Y) a ha
  rw [k, ← this, PMF.map_comp]; rfl
theorem tree_inj {k k' : ℕ} (a : k < 2 * 2 ^ s.h) (b : k' < 2 * 2 ^ s.h) (h : tree s k = tree s k') : k = k' := by
  unfold tree at h
  split_ifs at h with c d
  · exact congrArg Fin.val (Name.inner.inj h)
  · have := congrArg Fin.val (Name.leaf.inj h)
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
theorem tree_leaf (c : Fin (2 ^ s.h)) : tree s (2 ^ s.h + c) = .leaf c := by
  rw [tree, dif_neg (by omega)]; congr 1; exact Fin.ext (by simp)
theorem tree_pub (u k) : (u, tree s k) ∈ (family e s sub).pub := by
  unfold tree; split_ifs; exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, rfl⟩)]
variable (sub) in
inductive View : Fin n × Name s ⊕ Secrecy.Entry s n Msg → ((Fin n × Name s → Node) → Spot Msg) → Set (Fin n × Name s) → Prop
  | top (u c) : View (.inl (u, .link c (Fin.last _))) (fun v => .inl (.secret (v (u, .seed)) (ix c))) {(u, .seed)}
  | step (u c) (j : Fin s.L) : View (.inl (u, .link c j.castSucc)) (fun v => .inl (.step (v (u, .link c j.succ)))) {(u, .link c j.succ)}
  | leaf (u c) : View (.inl (u, .leaf c)) (fun v => .inr (.join (v (u, .link c 0)) (sub u c))) {(u, .link c 0)}
  | inner (u) (k : Fin (2 ^ s.h)) : k.1 ≠ 0 → View (.inl (u, .inner k))
      (fun v => .inr (.wide (v (u, tree s (2 * k))) (v (u, tree s (2 * k + 1))))) {(u, tree s (2 * k)), (u, tree s (2 * k + 1))}
  | tip (u p m) : View (.inr (u, p, m)) (fun v => .inl (.output (v (u, tree s 1)) (ix p.1) (ix (p.2 + 1)) (v (u, .link p.1 p.2.succ)) m))
      {(u, tree s 1), (u, .link p.1 p.2.succ)}
theorem View.spec {a f I} (h : View (n := n) (s := s) sub a f I) :
    (family e s sub).Live a ∧ (∀ v, (family e s sub).point a v = e (f v)) ∧ (family e s sub).ins a = I := by
  cases h with
  | top u c => exact ⟨trivial, fun _ => by simp [family, source], Set.ext fun i => by simp [family, source, Prod.ext_iff]⟩
  | step u c j => exact ⟨trivial, fun _ => congrArg (fun x : Spot Msg × Set (Name s) => e x.1) (dif_pos j.2), Set.ext fun i => by
      simp only [family, source, dif_pos (show (j.castSucc : ℕ) < s.L from j.2)]
      exact (Prod.ext_iff (x := i) (y := (u, .link c j.succ))).symm⟩
  | leaf u c => exact ⟨trivial, fun _ => rfl, Set.ext fun i => by simp [family, source, Prod.ext_iff]⟩
  | inner u k h => exact ⟨h, fun _ => rfl, Set.ext fun i => by simp [family, source, Prod.ext_iff, and_or_left]⟩
  | tip u p m => exact ⟨trivial, fun _ => rfl, rfl⟩
theorem view {a} (l : (family e s sub).Live a) : ∃ f I, View sub a f I := by
  rcases a with ⟨u, _ | ⟨c, j⟩ | c | k⟩ | ⟨u, p, m⟩
  · exact l.elim
  · induction j using Fin.lastCases
    exacts [⟨_, _, .top u c⟩, ⟨_, _, .step u c _⟩]
  exacts [⟨_, _, .leaf u c⟩, ⟨_, _, .inner u k l⟩, ⟨_, _, .tip u p m⟩]
theorem family_ok {δ : ℝ} (h₂ : (n * (2 ^ s.h * s.L) : ℕ) / 2 ^ 256 ≤ δ) :
    (family e s sub).Ok ((n * (2 ^ s.h * (s.L + 3) + 1) : ℕ) ^ 2 / 2 ^ 257) δ where
  nonneg := le_trans (by positivity) h₂
  reads a v v' h := by
    by_cases l : (family e s sub).Live a
    · obtain ⟨f, I, w⟩ := view l
      rw [(w.spec (e := e)).2.2] at h
      rw [w.spec.2.1, w.spec.2.1]
      cases w <;> simp_all
    · rcases a with ⟨u, _ | _ | _ | k⟩ | _ <;> first | rfl | exact (l trivial).elim | skip
      simp only [family, source] at h ⊢
      rw [h (u, tree s (2 * k)) ⟨rfl, .inl rfl⟩, h (u, tree s (2 * k + 1)) ⟨rfl, .inr rfl⟩]
  below i l j hj := by
    obtain ⟨f, I, w⟩ := view (a := .inl i) l
    rw [(w.spec (e := e)).2.2] at hj
    cases w with
    | top | leaf => obtain rfl := hj; simp only [family]; omega
    | step u c j => obtain rfl := hj; have := j.2; simp only [family, Fin.val_succ, Fin.val_castSucc]; omega
    | inner u k h => have := k.2; rcases hj with rfl | rfl <;> unfold tree <;> split_ifs <;> simp only [family] <;> omega
  apart v a b g la lb h := by
    obtain ⟨f, I, w⟩ := view la
    obtain ⟨f', I', w'⟩ := view lb
    rw [w.spec.2.1, w'.spec.2.1] at h
    replace h := e.injective h
    replace g : ∀ i j, v i = v j ↔ i = j := fun _ _ => Injective.eq_iff g
    have b : 2 ^ s.h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) s.hh
    cases w <;> cases w' <;> simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Hash.Point.secret.injEq, Top.wide.injEq, Top.join.injEq,
      Hash.Point.step.injEq, Hash.Point.output.injEq, g, Prod.mk.injEq, Name.link.injEq, Fin.succ_inj] at h
    · rename_i c _ c'
      rw [h.1.1, show c = c' from Fin.ext (ix_inj (c.2.trans_le b) (c'.2.trans_le b) h.2)]
    · rw [h.1, h.2.1, h.2.2]
    · obtain ⟨⟨rfl, rfl, -⟩, -⟩ := h; rfl
    · rename_i k _ _ k' _
      have := tree_inj (by have := k.2; omega) (by have := k'.2; omega) h.1.2
      rw [h.1.1, show k = k' from Fin.ext (by omega)]
    · rename_i p _ _ p' _
      rw [h.1.1, h.2.2.2.2, show p = p' from Prod.ext h.2.2.2.1.2.1 h.2.2.2.1.2.2]
  rare := by
    refine (pr_birthday spread_node id injective_id).trans ?_
    have : (Fintype.card (Fin n × Name s) : ℝ) ≤ (n * (2 ^ s.h * (s.L + 3) + 1) : ℕ) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      refine Nat.cast_le.2 (Nat.mul_le_mul_left _ ((Fintype.card_le_of_surjective _ (Name.onto s)).trans (le_of_eq ?_)))
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    rw [show ∀ a : ℝ, a ^ 2 / 2 ^ 257 = a ^ 2 / 2 * (1 / 2 ^ 256) from fun a => by rw [pow_succ 2 256]; ring]
    gcongr
  hidden S w x := by
    have tp (u k) : (family e s sub).Known S (u, tree s k) := .pub (tree_pub u k)
    have hd (u c) : (family e s sub).Known S (u, .link c 0) := .pub (.inr (.inr ⟨c, rfl⟩))
    by_cases c : ∃ y i, e (.inl (.secret y i)) = x
    · obtain ⟨y, i, rfl⟩ := c
      refine le_trans (pr_mono _ fun u ⟨_, a, l, no, h⟩ => ?_) ((pr_guess_of spread_node ((family e s sub).Known S) w
        (fun a : Fin n => (a, .seed)) y).trans (le_trans ?_ h₂))
      swap
      · obtain ⟨f, I, v⟩ := view l
        rw [Family.Open, (v.spec (e := e)).2.2] at no
        have := e.injective ((v.spec.2.1 _).symm.trans h)
        cases v with
        | top u c => exact ⟨u, by simpa using no, (Hash.Point.secret.inj (Sum.inl.inj this)).1⟩
        | _ => cases this
      · have := s.hL.1
        rw [Fintype.card_fin, mul_one_div]; gcongr; exact Nat.le_mul_of_pos_right _ (by positivity)
    let y : Spot Msg → Node := fun | .inl (.step y) | .inl (.output _ _ _ y _) => y | _ => 0
    refine le_trans (pr_mono _ fun u ⟨_, a, l, no, h⟩ => ?_) ((pr_guess_of spread_node ((family e s sub).Known S) w
      (fun a : Fin n × s.Pos => (a.1, .link a.2.1 a.2.2.succ)) (y (invFun e x))).trans (by simpa [div_eq_mul_inv] using h₂))
    obtain ⟨f, I, v⟩ := view l
    rw [Family.Open, (v.spec (e := e)).2.2] at no
    rw [v.spec.2.1] at h
    rw [← h, leftInverse_invFun e.injective]
    cases v with
    | top => exact (c ⟨_, _, h⟩).elim
    | step u c j => exact ⟨(u, c, j), by simpa using no, rfl⟩
    | leaf => simp [hd] at no
    | inner => simp [tp] at no
    | tip u p m => exact ⟨(u, p), by simpa [tp] using no, rfl⟩

section Passes
variable {sub : ℕ → Half} {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Spot Msg → M Node} {H' : Spot Msg → M' Node} (h : ∀ x, S.rel (H x) (H' x))
include h
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_leaf (x c) : S.rel (leaf H s sub x c) (leaf H' s sub x c) :=
  S.bind (ChainTree.sim_secret S (fun _ => h _) ..) fun _ => h _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_key (x) : S.rel (key H s sub x) (key H' s sub x) := S.node (fun _ _ _ _ => h _) (sim_leaf S h x) ..
theorem sim_prove (x p) : S.rel (prove H s sub x p) (prove H' s sub x p) :=
  S.bind (ChainTree.sim_secret S (fun _ => h _) ..) fun _ => S.bind (S.siblings (fun _ _ _ _ => h _) (sim_leaf S h x) ..) fun _ => S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (p π) : S.rel (root H s p π) (root H' s p π) :=
  S.bind (ChainTree.sim_down S (fun _ => h _) ..) fun _ => S.bind (h _) fun _ => S.climb (fun _ _ _ _ => h _) ..
theorem sim_verify (pk p m π) : S.rel (verify H s pk p m π) (verify H' s pk p m π) :=
  S.bind (sim_root S h ..) fun _ => S.ite (S.map _ (h _)) (S.pure _)
end Passes
section Values
variable {g : X → Node} {z v : Fin n × Name s → Node} (sol : (family e s sub).Solves g z v) (u : Fin n)
include sol
omit u in
theorem View.value {i f I} (h : View (Msg := Msg) sub (.inl i) f I) : v i = g (e (f v)) := by
  rw [sol i, if_pos (show (family e s sub).hashed i from (h.spec (e := e)).1), h.spec.2.1]
theorem secret_eq (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1)) :
    ChainTree.secret (M := Id) ((g ∘ e) ∘ .inl) s (v (u, .seed)) c j = v (u, .link c j) := by
  show ChainTree.down (M := Id) ((g ∘ e) ∘ .inl) (s.L - j) _ = _
  rw [ChainTree.down_eq]
  induction j using Fin.reverseInduction with
  | last => simpa using ((View.top u c).value sol).symm
  | cast j ih =>
    rw [(View.step u c j).value sol, ← ih, show s.L - j.castSucc = s.L - j.succ + 1 by have := j.2; simp; omega,
      Function.iterate_succ_apply']; rfl
theorem leaf_eq (c) (hc : c < 2 ^ s.h) : leaf (M := Id) (g ∘ e) s (sub u) (v (u, .seed)) c = v (u, tree s (2 ^ s.h + c)) := by
  rw [tree_leaf ⟨c, hc⟩, (View.leaf u _).value sol, ← secret_eq sol u ⟨c, hc⟩ 0]; rfl
theorem inner_eq (k) (a : k ≠ 0) (b : k < 2 ^ s.h) :
    v (u, tree s k) = g (e (.inr (.wide (v (u, tree s (2 * k))) (v (u, tree s (2 * k + 1)))))) := by
  rw [tree, dif_pos b]; exact (View.inner u ⟨k, b⟩ a).value sol
end Values
theorem known_link {S u c j} (h : (family e s sub).Known S (u, .link c j)) :
    j = 0 ∨ (∃ j', j ≤ j' ∧ (u, .link c j') ∈ S) ∨ (u, .seed) ∈ S := by
  induction j using Fin.reverseInduction with
  | last =>
    cases h with
    | pub a => simp_all [family]
    | shown a => exact .inr (.inl ⟨_, le_rfl, a⟩)
    | hash _ a =>
      cases a (u, .seed) (by rw [(View.top u c).spec.2.2]; rfl) with
      | pub a => simp [family] at a
      | shown a => exact .inr (.inr a)
      | hash a _ => exact a.elim
  | cast j ih =>
    cases h with
    | pub a => simp_all [family]
    | shown a => exact .inr (.inl ⟨_, le_rfl, a⟩)
    | hash _ a =>
      rcases ih (a _ (by rw [(View.step u c j).spec.2.2]; rfl)) with a | ⟨j', l, a⟩ | a
      exacts [absurd a (Fin.succ_ne_zero j), .inr (.inl ⟨j', j.castSucc_le_succ.trans l, a⟩), .inr (.inr a)]
theorem fits (corrupt) : (layout e s sub corrupt).Fits where
  start g sol h := by
    have sd z u : sol z (u, .seed) = z (u, .seed) := (h z _).trans (if_neg id)
    refine (Hop.fixed_map ..).trans ?_
    rw [show fixed g (each (β := Node × Node × (ℕ → Half)) n fun u => (scheme e s (sub u)).keygen) = _ from fixed_owners g
      (f := fun u x => (key (M := Id) (g ∘ e) s (sub u) x, x, sub u)) (fun u x => by
        rw [fixed_bind, sim_key (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl)
      (fun u : Fin n => (u, (.seed : Name s))) fun _ _ a => congrArg Prod.fst a, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => Prod.ext (funext fun u => ?_) (funext fun u => congrArg (fun x => ((x, sub u), x, sub u)) (sd z u).symm))
    show key (M := Id) (g ∘ e) s (sub u) (z (u, .seed)) = _
    rw [← sd z]
    exact (node_heap (val := fun k => sol z (u, tree s k)) (inner_eq (h z) u) (leaf_eq (h z) u) s.h 0 le_rfl (by simp)).trans (by simp [layout])
  output g z v l y h := by
    refine (Hop.fixed_map ..).trans ?_
    rw [ChainTree.sim_eval (Sim.fixed g) (H := oracle e ∘ .inl) (H' := (g ∘ e) ∘ .inl) (fun _ => fixed_oracle e g _), PMF.pure_map]
    exact congrArg (fun x => PMF.pure (some (g (e (.inl (.output _ _ _ x _)))))) (secret_eq h y.1 y.2.1.1 y.2.1.2.succ)
  act g z v l a h := by
    cases a with
    | prove u x a =>
      refine (Hop.fixed_map ..).trans ?_
      rw [show fixed g ((scheme e s 0).prove ..) = _ from Hop.fixed_map .., sim_prove (Sim.fixed g) (fixed_oracle e g),
        PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (congrArg (fun x => (some x, ())) (Prod.ext ?_ (Prod.ext rfl ?_))) (update_eq_self ..))
      exacts [secret_eq h u x.1.1 x.1.2.succ,
        siblings_heap (val := fun k => v (u, tree s k)) (inner_eq h u) (leaf_eq h u) x.1.1.2]
    | corrupt u => rfl
  pub v v' h := funext fun u => h _ (.pub (tree_pub ..))
  ans l a v v' h := by
    cases a with
    | prove u x a => exact congrArg (fun x => (some x, ())) (Prod.ext (h _ (.shown (.inl ⟨x, .head _, rfl⟩)))
        (Prod.ext rfl (List.map_congr_left fun _ _ => h _ (.pub (tree_pub ..)))))
    | corrupt u =>
      cases corrupt
      exacts [rfl, congrArg (fun x => some (x, sub u)) (h _ (.shown (.inr ⟨.head _, rfl⟩)))]
  none := by simp [layout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y h := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    rcases known_link (h (y.1, .link y.2.1.1 y.2.1.2.succ) (.inr rfl)) with a | ⟨j, b, ⟨x, a, c⟩ | a⟩ | ⟨_, _, a⟩ | a
    · exact absurd a (Fin.succ_ne_zero _)
    · obtain ⟨d, rfl⟩ := Name.link.inj c
      exact .inr ⟨x, (), a, .inr ⟨d, Fin.succ_le_succ_iff.1 b⟩⟩
    · cases a.2
    · cases a
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem a.1
      exact .inl ⟨q, List.suffix_append .., trivial⟩
theorem hides : Hides := fun _ _ e s n sub corrupt δ h => by
  have := family_ok (e := e) (s := s) (sub := sub) (n := n) (δ := δ) (by push_cast; rwa [← mul_assoc])
  push_cast at this
  exact secret_of Vrf.Core.Proof.deltaHides (layout e s sub corrupt) this (fits corrupt)
theorem verify_some {g : Spot Msg → Node} {pk p m π y} (h : verify (M := Id) g s pk p m π = some y) :
    π.2.2.length = s.h ∧ root (M := Id) g s p π = pk ∧ y = ChainTree.output (M := Id) (g ∘ .inl) s pk p π.1 m := by
  by_cases c : π.2.2.length = s.h ∧ root (M := Id) g s p π = pk
  · exact ⟨c.1, c.2, Option.some.inj (h.symm.trans (if_pos c))⟩
  · cases h.symm.trans (if_neg c)
theorem meet (g : Spot Msg → Node) {p} {π π' : Proof} (l : π.2.2.length = π'.2.2.length) :
    Meet g (root (noted g) s p π) (root (noted g) s p π') (π.1 = π'.1) :=
    ((Meet.walk (pt := fun _ x => (.inl (.step x) : Spot Msg)) (fun _ _ _ e => by cases e; rfl) ..).bind (((Meet.noted _ _).bind
      ((Meet.climb (pt := fun _ _ x y => (.inr (.wide x y) : Spot Msg)) (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) _ _ _ _
        l).mono fun e => ⟨e.1, trivial⟩)).mono fun e => ⟨(Top.join.inj (Sum.inr.inj e.1)).1, trivial⟩)).mono And.left
theorem binds : Binds := fun Msg g s pk p m π π' y y' a b n => by
  obtain ⟨l, r, rfl⟩ := verify_some a
  obtain ⟨l', r', rfl⟩ := verify_some b
  have v := fun π => sim_root (s := s) (Sim.value _) (H := noted g) (H' := g) (fun _ => rfl) p π
  obtain ⟨w, a, b, -⟩ := (meet g (l.trans l'.symm)).collides ((v π).trans (r.trans (r'.symm.trans (v π').symm))) fun e => n (by rw [e])
  exact ⟨w, a, b⟩
theorem opens : Opens := by
  refine ⟨fun Msg g s sub seed p m => ?_, fun s X Msg Pk Aux t v pk g r c => ?_⟩
  · intro pk
    refine if_pos ⟨siblingsI_length .., Eq.trans ?_ (climbI_siblings _ _ p.1.2)⟩
    have := ChainTree.down_secret (g ∘ .inl) s seed p.1 (j := 0) (k := p.2 + 1) (by have := p.2.2; omega)
    rw [zero_add] at this
    exact congrArg (fun x => climbI _ 0 _ (g (.inr (.join x _))) _) this
  · have o := fixed_oracle t g
    let S := Sim.fixed (V := fun _ : X => Node) g
    let par (_ _ : ℕ) x y := (g ∘ t) (.wide x y)
    let lf c := (g ∘ t) (.join (v.2 c) (r (.ofNat _ c)))
    intro T
    simp only [T, pure_bind, bind_map_left]
    rw [fixed_bind, S.node (par' := par) (leaf' := lf) (fun _ _ _ _ => o _) fun _ => o _, PMF.pure_bind, fixed_bind,
      S.siblings (par' := par) (leaf' := lf) (fun _ _ _ _ => o _) fun _ => o _, PMF.pure_bind,
      if_neg (not_not.2 (siblingsI_length ..)), fixed_bind, o, PMF.pure_bind, Hop.fixed_map,
      S.climb (par' := par) fun _ _ _ _ => o _, PMF.pure_map]
    refine congrArg PMF.pure (decide_eq_true (Eq.trans ?_ (climbI_siblings par lf c.2)))
    simp only [lf, Fin.ofNat_val_eq_self]
end Vrf.Hash.Clock.Joined
