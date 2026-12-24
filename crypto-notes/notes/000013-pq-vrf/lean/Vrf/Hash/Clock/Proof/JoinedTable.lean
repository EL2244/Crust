import Vrf.Hash.Clock.Statement.JoinedTable
import Vrf.Hash.Secrecy.Proof.Table
import Vrf.Hash.Clock.Proof.Joined
/-! The Merkle table above the signing keys. After Vrf.Hash.Secrecy.Proof.Table. -/
noncomputable section
namespace Vrf.Hash.Clock.JoinedTable
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {X Msg : Type} {e : Spot Msg ↪ X} {h n : ℕ} {sub : Fin n → ℕ → Half}

theorem tree_inj {k k' : ℕ} (a : k < 2 * 2 ^ h) (b : k' < 2 * 2 ^ h) (x : tree h k = tree h k') : k = k' := by
  unfold tree at x
  split_ifs at x with c d
  · exact congrArg Fin.val (Name.inner.inj x)
  · have := congrArg Fin.val (Name.leaf.inj x)
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
theorem tree_leaf (c : Fin (2 ^ h)) : tree h (2 ^ h + c) = .leaf c := by
  rw [tree, dif_neg (by omega)]; congr 1; exact Fin.ext (by simp)
theorem tree_pub (u k) : (u, tree h k) ∈ (family e h sub).pub := by
  unfold tree; split_ifs; exacts [.inr (.inr (.inl ⟨_, rfl⟩)), .inr (.inl ⟨_, rfl⟩)]
theorem salt_pk (v : Fin n × Name h → Node) (u) : (pk v u).salt = cut 16 (v (u, .salt)) := Hash.Table.salt_append ..
theorem family_ok (hh : h ≤ 32) (hn : n ≤ 2 ^ 128) :
    (family e h sub).Ok ((n * (4 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129) (1 / 2 ^ 128) where
  nonneg := by positivity
  reads a v v' x := by rcases a with ⟨u, _ | _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> simp_all [family, pk]
  below i l j hj := by
    rcases i with ⟨u, _ | _ | _ | _ | _ | k⟩
    · exact l.elim
    · obtain rfl := hj; exact Nat.one_pos
    · obtain rfl := hj; exact Nat.one_pos
    · rcases hj with rfl | rfl <;> exact Nat.one_lt_two
    · obtain rfl := hj; exact Nat.lt_succ_self 2
    · have : k.1 ≠ 0 := l
      have := k.2
      rcases hj with rfl | rfl <;> unfold tree <;> split_ifs <;> simp only [family] <;> omega
  apart v a b g la lb p := by
    have i : ∀ i j, v i = v j ↔ i = j := fun _ _ => g.1.eq_iff
    rcases a with ⟨u, _ | _ | c | c | c | k⟩ | ⟨u, c, m⟩ <;> rcases b with ⟨u', _ | _ | c' | c' | c' | k'⟩ | ⟨u', c', m'⟩ <;>
      first | exact la.elim | exact lb.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    all_goals replace p := e.injective p
    · rw [show u = u' by simpa [i] using p]
    · obtain ⟨a, b⟩ := Hash.Point.secret.inj (Sum.inl.inj p)
      rw [show u = u' by simpa [i] using a, Table.ix_fin hh b]
    · obtain ⟨a, b, f⟩ := Hash.Point.leaf.inj (Sum.inl.inj p)
      rw [Table.ix_fin hh b, g.2 a]
    · obtain ⟨a, b⟩ := Prod.mk.inj ((i ..).1 (Top.join.inj (Sum.inr.inj p)).1)
      rw [a, Name.head.inj b]
    · obtain ⟨a, b⟩ := Prod.mk.inj ((i ..).1 (Top.wide.inj (Sum.inr.inj p)).1)
      have := tree_inj (by have := k.2; omega) (by have := k'.2; omega) b
      rw [a, show k = k' from Fin.ext (by omega)]
    · obtain ⟨a, b, -, -, f⟩ := Hash.Point.output.inj (Sum.inl.inj p)
      have := congrArg Hash.Table.Key.root a
      simp only [pk, Hash.Table.root_append, i] at this
      rw [(Prod.mk.inj this).1, Table.ix_fin hh b, f]
  rare := by
    refine le_trans (pr_mono _ fun v a => not_and_or.1 a) ((pr_or_le _ _ _).trans (add_le_add
      ((pr_birthday spread_node id injective_id).trans ?_)
      ((pr_birthday spread_half (fun u : Fin n => (u, Name.salt)) fun _ _ a => congrArg Prod.fst a).trans (by simp; linarith))))
    have : (Fintype.card (Fin n × Name h) : ℝ) ≤ (n * (4 * 2 ^ h + 2) : ℕ) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      refine Nat.cast_le.2 (Nat.mul_le_mul_left _ ((Fintype.card_le_of_surjective _ (Name.onto h)).trans (le_of_eq ?_)))
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring
    push_cast at this
    rw [show ∀ a : ℝ, a ^ 2 / 2 ^ 257 = a ^ 2 / 2 * (1 / 2 ^ 256) from fun a => by rw [pow_succ 2 256]; ring]
    gcongr
  hidden S w x := by
    have tp (u k) : (family e h sub).Known S (u, tree h k) := .pub (tree_pub u k)
    have sp (u) : (family e h sub).Known S (u, .salt) := .pub (.inl rfl)
    by_cases c : ∃ y, e (.inl (.salt y)) = x ∨ ∃ i, e (.inl (.secret y i)) = x
    · obtain ⟨y, c⟩ := c
      refine le_trans (pr_mono _ fun u ⟨_, a, l, no, p⟩ => ?_) ((pr_guess_of spread_node ((family e h sub).Known S) w
        (fun u : Fin n => (u, .seed)) y).trans (by
          have : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
          rw [Fintype.card_fin]; linarith))
      rcases c with rfl | ⟨i, rfl⟩ <;> rcases a with ⟨u, _ | _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> first
        | exact l.elim
        | (cases e.injective p; done)
        | (refine ⟨u, fun k => no (by rintro _ rfl; exact k), ?_⟩; injection Sum.inl.inj (e.injective p))
    by_cases d : ∃ (u : Fin n) (c : Fin (2 ^ h)) (y : Half), e (.inl (.leaf (cut 16 (w (u, .salt))) (ix c) y)) = x ∨
        ∃ k j m, k.salt = cut 16 (w (u, .salt)) ∧ e (.inl (.output k (ix c) j y m)) = x
    · obtain ⟨u₀, c₀, y, d⟩ := d
      refine le_trans (pr_mono _ fun u ⟨⟨_, i⟩, a, l, no, p⟩ => ?_) ((pr_guess_of spread_half ((family e h sub).Known S) w
        (fun _ : Unit => (u₀, .secret c₀)) y).trans (by simp))
      simp only [mix_on (sp _)] at i
      rcases d with rfl | ⟨k, j, m, d, rfl⟩ <;> rcases a with ⟨u', _ | _ | _ | c | _ | _⟩ | ⟨u', c, m⟩ <;>
        first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
      · obtain ⟨a, b, f⟩ := Hash.Point.leaf.inj (Sum.inl.inj (e.injective p))
        rw [mix_on (sp _)] at a
        obtain rfl := i a; obtain rfl := Table.ix_fin hh b
        exact ⟨(), fun k => no (by rintro _ (rfl | rfl); exacts [sp _, k]), f⟩
      · obtain ⟨a, b, -, f, -⟩ := Hash.Point.output.inj (Sum.inl.inj (e.injective p))
        rw [← a, salt_pk, mix_on (sp _)] at d
        obtain rfl := i d; obtain rfl := Table.ix_fin hh b
        exact ⟨(), fun k => no (by rintro _ (rfl | rfl | rfl); exacts [sp _, tp _ _, k]), f⟩
    refine (pr_none _ fun u ⟨_, a, l, no, p⟩ => ?_).trans_le (by positivity)
    rcases a with ⟨u', _ | _ | _ | c' | c' | k⟩ | ⟨u', c', m⟩
    · exact l
    · exact c ⟨_, .inl p⟩
    · exact c ⟨_, .inr ⟨_, p⟩⟩
    · exact d ⟨u', c', _, .inl (by rw [← mix_on (w := w) (u := u) (sp u')]; exact p)⟩
    · exact no (by rintro _ rfl; exact .pub (.inr (.inr (.inr ⟨_, rfl⟩))))
    · exact no (by rintro _ (rfl | rfl) <;> exact tp ..)
    · exact d ⟨u', c', _, .inr ⟨_, _, _, by rw [salt_pk, mix_on (sp _)], p⟩⟩
section Passes
variable {sub : ℕ → Half} {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Spot Msg → M Node} {H' : Spot Msg → M' Node} (a : ∀ x, S.rel (H x) (H' x))
include a
theorem sim_leaf (x t c) : S.rel (leaf H sub x t c) (leaf H' sub x t c) :=
  S.bind (S.bind (S.map _ (a _)) fun _ => a _) fun _ => a _
theorem sim_key (x) : S.rel (key H h sub x) (key H' h sub x) :=
  S.bind (a _) fun _ => S.bind (S.node (fun _ _ _ _ => a _) (sim_leaf S a x _) ..) fun _ => S.pure _
theorem sim_prove (x k c) : S.rel (prove H h sub x k c) (prove H' h sub x k c) :=
  S.bind (S.map _ (a _)) fun _ => S.bind (S.siblings (fun _ _ _ _ => a _) (sim_leaf S a x _) ..) fun _ => S.pure _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_root (k c π) : S.rel (root H h k c π) (root H' h k c π) :=
  S.bind (a _) fun _ => S.bind (a _) fun _ => S.climb (fun _ _ _ _ => a _) ..
theorem sim_verify (k c m π) : S.rel (verify H h k c m π) (verify H' h k c m π) :=
  S.bind (sim_root S a ..) fun _ => S.ite (S.map _ (a _)) (S.pure _)
end Passes
section
variable {g : X → Node} {z v : Fin n × Name h → Node} (sol : (family e h sub).Solves g z v) (u : Fin n)
include sol
theorem secret_eq (c : Fin (2 ^ h)) : Hash.Table.secret (M := Id) ((g ∘ e) ∘ .inl) (v (u, .seed)) c = cut 16 (v (u, .secret c)) :=
  congrArg (cut 16 ·) ((sol (u, .secret c)).trans (if_pos trivial)).symm
theorem leaf_eq (c) (hc : c < 2 ^ h) :
    leaf (M := Id) (g ∘ e) (sub u) (v (u, .seed)) (cut 16 (v (u, .salt))) c = v (u, tree h (2 ^ h + c)) := by
  rw [tree_leaf ⟨c, hc⟩]
  exact (congrArg (fun x => g (e (.inr (.join x _)))) ((congrArg (fun x => g (e (.inl (.leaf _ _ x)))) (secret_eq sol u ⟨c, hc⟩)).trans
    ((sol (u, .head ⟨c, hc⟩)).trans (if_pos trivial)).symm)).trans ((sol (u, .leaf ⟨c, hc⟩)).trans (if_pos trivial)).symm
theorem inner_eq (k) (a : k ≠ 0) (b : k < 2 ^ h) :
    v (u, tree h k) = g (e (.inr (.wide (v (u, tree h (2 * k))) (v (u, tree h (2 * k + 1)))))) := by
  rw [tree, dif_pos b]; exact (sol _).trans (if_pos a)
theorem key_eq : key (M := Id) (g ∘ e) h (sub u) (v (u, .seed)) = pk v u := by
  have := node_heap (par := fun l r => g (e (.inr (.wide l r)))) (val := fun k => v (u, tree h k)) (inner_eq sol u) (leaf_eq sol u)
    h 0 le_rfl (by simp)
  rw [Nat.sub_self] at this
  rw [pk, ← show _ = v (u, tree h 1) from this, (sol (u, .salt)).trans (if_pos trivial)]; rfl
end
theorem fits (corrupt) : (layout e h sub corrupt).Fits where
  start g sol s := by
    have sd z u : sol z (u, .seed) = z (u, .seed) := (s z _).trans (if_neg id)
    refine (Hop.fixed_map ..).trans ?_
    rw [show fixed g (each (β := Hash.Table.Key × Node × (ℕ → Half)) n fun u => (scheme e h (sub u)).keygen) = _ from Joined.fixed_owners g
      (f := fun u x => (key (M := Id) (g ∘ e) h (sub u) x, x, sub u)) (fun u x => by
        rw [fixed_bind, sim_key (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl)
      (fun u : Fin n => (u, (.seed : Name h))) fun _ _ a => congrArg Prod.fst a, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => Prod.ext (funext fun u => ?_) (funext fun u => congrArg (fun x => ((x, sub u), x, sub u)) (sd z u).symm))
    show key (M := Id) (g ∘ e) h (sub u) (z (u, .seed)) = _
    rw [← sd z]; exact key_eq (s z) u
  output g z v l y s := by
    refine (Hop.fixed_map ..).trans ?_
    rw [Hash.Table.sim_eval (Sim.fixed g) (H := oracle e ∘ .inl) (H' := (g ∘ e) ∘ .inl) (fun _ => fixed_oracle e g _), PMF.pure_map]
    exact congrArg (fun x => PMF.pure (some (g (e (.inl (.output _ _ _ x _)))))) (secret_eq s y.1 y.2.1)
  act g z v l a s := by
    cases a with
    | prove u x a =>
      refine (Hop.fixed_map ..).trans ?_
      rw [show fixed g ((scheme e h 0).prove ..) = _ from Hop.fixed_map .., sim_prove (Sim.fixed g) (fixed_oracle e g),
        PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (congrArg (fun x => (some x, ())) (Prod.ext (secret_eq s u x.1) (Prod.ext rfl ?_))) (update_eq_self ..))
      exact siblings_heap (val := fun k => v (u, tree h k)) (inner_eq s u)
        (fun c hc => (congrArg (leaf (M := Id) (g ∘ e) (sub u) _ · c) (salt_pk v u)).trans (leaf_eq s u c hc)) x.1.2
    | corrupt u => rfl
  pub v v' s := funext fun u => by simp only [layout, pk, s _ (.pub (tree_pub ..)), s (u, .salt) (.pub (.inl rfl))]
  ans l a v v' s := by
    cases a with
    | prove u x a =>
      exact congrArg (fun x => (some x, ())) (Prod.ext (congrArg (fun y : Node => cut 16 y) (s (u, .secret x.1) (.shown (.inl ⟨x, .head _, rfl⟩))))
        (Prod.ext rfl (List.map_congr_left fun _ _ => s _ (.pub (tree_pub ..)))))
    | corrupt u =>
      cases corrupt
      exacts [rfl, congrArg (fun x => some (x, sub u)) (s _ (.shown (.inr ⟨.head _, rfl⟩)))]
  none := by simp [layout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y s := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    cases s (y.1, .secret y.2.1) (.inr (.inr rfl)) with
    | pub a => simp [layout, family] at a
    | shown a =>
      rcases a with ⟨x, a, c⟩ | a
      exacts [.inr ⟨x, (), a, .inr (Name.secret.inj c)⟩, nomatch a.2]
    | hash _ a =>
      cases a (y.1, .seed) rfl with
      | pub a => simp [layout, family] at a
      | shown a =>
        rcases a with ⟨_, _, a⟩ | a
        · cases a
        · obtain ⟨p, q, rfl⟩ := List.append_of_mem a.1
          exact .inl ⟨q, List.suffix_append .., trivial⟩
      | hash a _ => exact a.elim
theorem hides : Hides := fun _ _ e h _ sub corrupt hh hn =>
  secret_of Vrf.Core.Proof.deltaHides (layout e h sub corrupt) (family_ok hh hn) (fits corrupt)
theorem verify_some {g : Spot Msg → Node} {k c m π y} (a : verify (M := Id) g h k c m π = some y) :
    π.2.2.length = h ∧ root (M := Id) g h k c π = k.root ∧ y = Hash.Table.output (M := Id) (g ∘ .inl) h k c π.1 m := by
  by_cases b : π.2.2.length = h ∧ root (M := Id) g h k c π = k.root
  · exact ⟨b.1, b.2, Option.some.inj (a.symm.trans (if_pos b))⟩
  · cases a.symm.trans (if_neg b)
theorem meet (g : Spot Msg → Node) {k c} {π π' : Proof} (l : π.2.2.length = π'.2.2.length) :
    Meet g (root (noted g) h k c π) (root (noted g) h k c π') (π.1 = π'.1) :=
    ((Meet.noted _ _).bind (((Meet.noted _ _).bind
      ((Meet.climb (pt := fun _ _ x y => (.inr (.wide x y) : Spot Msg)) (fun _ _ _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) _ _ _ _
        l).mono fun e => ⟨e.1, trivial⟩)).mono fun e => ⟨(Top.join.inj (Sum.inr.inj e.1)).1, trivial⟩)).mono
      fun e => (Hash.Point.leaf.inj (Sum.inl.inj e.1)).2.2
theorem binds : Binds := fun Msg g h k c m π π' y y' a b n => by
  obtain ⟨l, r, rfl⟩ := verify_some a
  obtain ⟨l', r', rfl⟩ := verify_some b
  have v := fun π => sim_root (h := h) (Sim.value _) (H := noted g) (H' := g) (fun _ => rfl) k c π
  obtain ⟨w, a, b, -⟩ := (meet g (l.trans l'.symm)).collides ((v π).trans (r.trans (r'.symm.trans (v π').symm))) fun e => n (by rw [e])
  exact ⟨w, a, b⟩
theorem opens : Opens := fun Msg g h sub seed c m => by
  intro k
  refine if_pos ⟨siblingsI_length .., (climbI_siblings _ (leaf (M := Id) g sub seed k.salt) c.2).trans ?_⟩
  rw [show k.salt = _ from Hash.Table.salt_append ..]; exact (Hash.Table.root_append ..).symm
end Vrf.Hash.Clock.JoinedTable
