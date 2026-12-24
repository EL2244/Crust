import Vrf.Hash.Clock.Statement.Salted
import Vrf.Hash.Clock.Proof.Fair
/-! Keys of 48 bytes. After Vrf.Hash.Clock.Proof.Fair and Vrf.Hash.Clock.Proof.JoinedTable. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {X Msg : Type}

namespace Joined
open Vrf.Hash.Bias
theorem key_ext {k k' : Hash.Table.Key} (a : k.salt = k'.salt) (b : k.root = k'.root) : k = k' := funext fun i => by
  refine Fin.addCases (m := 16) (n := 32) (motive := fun i => k i = k' i) (fun j => ?_) (fun j => congrFun b j) i
  exact congrFun a j
def saltedPaths (e : Spot (Half × Msg) ↪ X) (s : ChainTree.Shape) : Paths X Node Hash.Table.Key (s.Pos × Msg) :=
  spotPaths e (fun a x => .inl (.output a.1.root (ix a.2.1.1) (ix (a.2.1.2 + 1)) x (a.1.salt, a.2.2))) (by
    rintro ⟨⟨pk, ⟨c, j⟩, m⟩, x⟩ ⟨⟨pk', ⟨c', j'⟩, m'⟩, x'⟩ h
    injection Sum.inl.inj h with h1 h2 h3 h4 h5
    have := j.2; have := j'.2; have := s.hL.2
    obtain ⟨h5, h6⟩ := Prod.mk.inj h5
    cases key_ext h5 h1; cases h4; cases h6; cases Fin.ext (Bias.ix_inj (fin_lt s.hh c) (fin_lt s.hh c') h2)
    cases Fin.ext (Nat.add_right_cancel (Bias.ix_inj (by omega) (by omega) h3)); rfl)
    Hash.Table.Key.root s.h fun a x π => root (oracle e) s a.2.1 (x, π)
theorem saltedPaths_ok (e : Spot (Half × Msg) ↪ X) (s) : (saltedPaths e s).Ok (2 / 2 ^ 256) := by
  unfold saltedPaths
  refine spotPaths_ok e _ _ _ _ _ (fun _ _ => id) (fun g (a : Hash.Table.Key × s.Pos × Msg) x π => root (noted g) s a.2.1 (x, π))
    (fun H a x π => sim_root (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) a.2.1 (x, π)) (fun g _ _ _ => ?_)
    fun g a x π x' π' l => by convert meet g (p := a.2.1) (π := (x, π)) (π' := (x', π')) l
  exact (leads_walk (pt := fun _ x => (.inl (.step x) : Spot (Half × Msg))) (fun _ _ => ⟨trivial, rfl⟩) ..).1.bind
    (leads_top ..).1 (leads_top ..).2
theorem fairSalted : FairSalted := fun X Msg _ e s =>
  three ▸ Bias.main.2.2.1 X Node _ _ _ _ (saltedPaths e s) _ _ (saltedPaths_ok e s) fun pk i π => by
  unfold saltedPaths
  exact spotPaths_checks (a := (pk, i)) (s := π.1) (π := π.2) (n := s.L + s.h + 1) _ _ _ _ _ _
    (fun l => ((plain_walk (fun _ _ => plain_oracle e _) ..).bind fun _ => plain_top e ..).mono (by have := i.1.2.2; dsimp only; omega))
    fun H => ⟨_, sim_root (Sim.fixed H) (sim_oracle e H) ..⟩
end Joined

namespace Given
open JoinedTable (Spot Name tree tree_inj tree_leaf)
variable {e : Spot Msg ↪ X} {h n : ℕ} {sub : Fin n → ℕ → Half} {salt : Fin n → Half}
theorem tree_pub (u k) : (u, tree h k) ∈ (family e h sub salt).pub := by
  unfold JoinedTable.tree; split_ifs; exacts [.inr (.inl ⟨_, rfl⟩), .inl ⟨_, rfl⟩]
theorem salt_pk (v : Fin n × Name h → Node) (u) : (pk salt v u).salt = salt u := Hash.Table.salt_append ..
theorem family_ok (hh : h ≤ 32) (hn : n ≤ 2 ^ 128) (hs : Injective salt) :
    (family e h sub salt).Ok ((n * (4 * 2 ^ h + 2)) ^ 2 / 2 ^ 257) (1 / 2 ^ 128) where
  nonneg := by positivity
  reads a v v' x := by rcases a with ⟨u, _ | _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> simp_all [family, pk]
  below i l j hj := by
    rcases i with ⟨u, _ | _ | _ | _ | _ | k⟩
    · exact l.elim
    · exact l.elim
    · obtain rfl := hj; exact Nat.one_pos
    · obtain rfl := hj; exact Nat.one_lt_two
    · obtain rfl := hj; exact Nat.lt_succ_self 2
    · have : k.1 ≠ 0 := l
      have := k.2
      rcases hj with rfl | rfl <;> unfold JoinedTable.tree <;> split_ifs <;> simp only [family, JoinedTable.family] <;> omega
  apart v a b g la lb p := by
    have i : ∀ i j, v i = v j ↔ i = j := fun _ _ => Injective.eq_iff g
    rcases a with ⟨u, _ | _ | c | c | c | k⟩ | ⟨u, c, m⟩ <;> rcases b with ⟨u', _ | _ | c' | c' | c' | k'⟩ | ⟨u', c', m'⟩ <;>
      first | exact la.elim | exact lb.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
    all_goals replace p := e.injective p
    · obtain ⟨a, b⟩ := Hash.Point.secret.inj (Sum.inl.inj p)
      rw [show u = u' by simpa [i] using a, Table.ix_fin hh b]
    · obtain ⟨a, b, f⟩ := Hash.Point.leaf.inj (Sum.inl.inj p)
      rw [Table.ix_fin hh b, hs a]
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
    refine (pr_birthday spread_node id injective_id).trans ?_
    have : (Fintype.card (Fin n × Name h) : ℝ) ≤ (n * (4 * 2 ^ h + 2) : ℕ) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      refine Nat.cast_le.2 (Nat.mul_le_mul_left _ ((Fintype.card_le_of_surjective _ (Name.onto h)).trans (le_of_eq ?_)))
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; ring
    push_cast at this
    rw [show ∀ a : ℝ, a ^ 2 / 2 ^ 257 = a ^ 2 / 2 * (1 / 2 ^ 256) from fun a => by rw [pow_succ 2 256]; ring]
    gcongr
  hidden S w x := by
    have tp (u k) : (family e h sub salt).Known S (u, tree h k) := .pub (tree_pub u k)
    by_cases c : ∃ y i, e (.inl (.secret y i)) = x
    · obtain ⟨y, i, rfl⟩ := c
      refine le_trans (pr_mono _ fun u ⟨_, a, l, no, p⟩ => ?_) ((pr_guess_of spread_node ((family e h sub salt).Known S) w
        (fun u : Fin n => (u, .seed)) y).trans (by
          have : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
          rw [Fintype.card_fin]; linarith))
      rcases a with ⟨u, _ | _ | _ | _ | _ | _⟩ | ⟨u, c, m⟩ <;> first
        | exact l.elim
        | (cases e.injective p; done)
        | (refine ⟨u, fun k => no (by rintro _ rfl; exact k), ?_⟩; injection Sum.inl.inj (e.injective p))
    by_cases d : ∃ (u : Fin n) (c : Fin (2 ^ h)) (y : Half), e (.inl (.leaf (salt u) (ix c) y)) = x ∨
        ∃ k j m, k.salt = salt u ∧ e (.inl (.output k (ix c) j y m)) = x
    · obtain ⟨u₀, c₀, y, d⟩ := d
      refine le_trans (pr_mono _ fun u ⟨_, a, l, no, p⟩ => ?_) ((pr_guess_of spread_half ((family e h sub salt).Known S) w
        (fun _ : Unit => (u₀, .secret c₀)) y).trans (by simp))
      rcases d with rfl | ⟨k, j, m, d, rfl⟩ <;> rcases a with ⟨u', _ | _ | _ | c | _ | _⟩ | ⟨u', c, m⟩ <;>
        first | exact l.elim | exact absurd (e.injective p) (fun a => by cases a) | skip
      · obtain ⟨a, b, f⟩ := Hash.Point.leaf.inj (Sum.inl.inj (e.injective p))
        obtain rfl := hs a; obtain rfl := Table.ix_fin hh b
        exact ⟨(), fun k => no (by rintro _ rfl; exact k), f⟩
      · obtain ⟨a, b, -, f, -⟩ := Hash.Point.output.inj (Sum.inl.inj (e.injective p))
        rw [← a, salt_pk] at d
        obtain rfl := hs d; obtain rfl := Table.ix_fin hh b
        exact ⟨(), fun k => no (by rintro _ (rfl | rfl); exacts [tp _ _, k]), f⟩
    refine (pr_none _ fun u ⟨_, a, l, no, p⟩ => ?_).trans_le (by positivity)
    rcases a with ⟨u', _ | _ | _ | c' | c' | k⟩ | ⟨u', c', m⟩
    · exact l
    · exact l
    · exact c ⟨_, _, p⟩
    · exact d ⟨u', c', _, .inl p⟩
    · exact no (by rintro _ rfl; exact .pub (.inr (.inr ⟨_, rfl⟩)))
    · exact no (by rintro _ (rfl | rfl) <;> exact tp ..)
    · exact d ⟨u', c', _, .inr ⟨_, _, _, salt_pk .., p⟩⟩
theorem sim_key {sub : ℕ → Half} {M : Type → Type _} {M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M']
    (S : Sim M M') {H : Spot Msg → M Node} {H' : Spot Msg → M' Node} (a : ∀ x, S.rel (H x) (H' x)) (t x) :
    S.rel (key H h sub t x) (key H' h sub t x) :=
  S.bind (S.node (fun _ _ _ _ => a _) (JoinedTable.sim_leaf S a x _) ..) fun _ => S.pure _
section
variable {g : X → Node} {z v : Fin n × Name h → Node} (sol : (family e h sub salt).Solves g z v) (u : Fin n)
include sol
theorem secret_eq (c : Fin (2 ^ h)) : Hash.Table.secret (M := Id) ((g ∘ e) ∘ .inl) (v (u, .seed)) c = cut 16 (v (u, .secret c)) :=
  congrArg (cut 16 ·) ((sol (u, .secret c)).trans (if_pos trivial)).symm
theorem leaf_eq (c) (hc : c < 2 ^ h) :
    JoinedTable.leaf (M := Id) (g ∘ e) (sub u) (v (u, .seed)) (salt u) c = v (u, tree h (2 ^ h + c)) := by
  rw [tree_leaf ⟨c, hc⟩]
  exact (congrArg (fun x => g (e (.inr (.join x _)))) ((congrArg (fun x => g (e (.inl (.leaf _ _ x)))) (secret_eq sol u ⟨c, hc⟩)).trans
    ((sol (u, .head ⟨c, hc⟩)).trans (if_pos trivial)).symm)).trans ((sol (u, .leaf ⟨c, hc⟩)).trans (if_pos trivial)).symm
theorem inner_eq (k) (a : k ≠ 0) (b : k < 2 ^ h) :
    v (u, tree h k) = g (e (.inr (.wide (v (u, tree h (2 * k))) (v (u, tree h (2 * k + 1)))))) := by
  rw [JoinedTable.tree, dif_pos b]; exact (sol _).trans (if_pos a)
theorem key_eq : key (M := Id) (g ∘ e) h (sub u) (salt u) (v (u, .seed)) = pk salt v u := by
  have := node_heap (par := fun l r => g (e (.inr (.wide l r)))) (val := fun k => v (u, tree h k)) (inner_eq sol u) (leaf_eq sol u)
    h 0 le_rfl (by simp)
  rw [Nat.sub_self] at this
  rw [pk, ← show _ = v (u, tree h 1) from this]; rfl
end
theorem fits (corrupt) : (layout e h sub salt corrupt).Fits where
  start g sol s := by
    have sd z u : sol z (u, .seed) = z (u, .seed) := (s z _).trans (if_neg id)
    refine (Hop.fixed_map ..).trans ?_
    rw [show fixed g (each n fun u => keygen e h (sub u) (salt u)) = _ from Joined.fixed_owners g
      (f := fun u x => (key (M := Id) (g ∘ e) h (sub u) (salt u) x, x, sub u)) (fun u x => by
        rw [fixed_bind, sim_key (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl)
      (fun u : Fin n => (u, (.seed : Name h))) fun _ _ a => congrArg Prod.fst a, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => Prod.ext (funext fun u => ?_)
      (funext fun u => congrArg (fun x => ((x, sub u), x, sub u)) (sd z u).symm))
    show key (M := Id) (g ∘ e) h (sub u) (salt u) (z (u, .seed)) = _
    rw [← sd z]; exact key_eq (s z) u
  output g z v l y s := by
    refine (Hop.fixed_map ..).trans ?_
    rw [Hash.Table.sim_eval (Sim.fixed g) (H := oracle e ∘ .inl) (H' := (g ∘ e) ∘ .inl) (fun _ => fixed_oracle e g _), PMF.pure_map]
    exact congrArg (fun x => PMF.pure (some (g (e (.inl (.output _ _ _ x _)))))) (secret_eq s y.1 y.2.1)
  act g z v l a s := by
    cases a with
    | prove u x a =>
      refine (Hop.fixed_map ..).trans ?_
      rw [show fixed g ((JoinedTable.scheme e h 0).prove ..) = _ from Hop.fixed_map ..,
        JoinedTable.sim_prove (Sim.fixed g) (fixed_oracle e g), PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (congrArg (fun x => (some x, ())) (Prod.ext (secret_eq s u x.1) (Prod.ext rfl ?_)))
        (update_eq_self ..))
      exact siblings_heap (val := fun k => v (u, tree h k)) (inner_eq s u)
        (fun c hc => (congrArg (JoinedTable.leaf (M := Id) (g ∘ e) (sub u) _ · c) (salt_pk v u)).trans (leaf_eq s u c hc)) x.1.2
    | corrupt u => rfl
  pub v v' s := funext fun u => congrArg (Fin.append (salt u)) (s _ (.pub (tree_pub ..)))
  ans l a v v' s := by
    cases a with
    | prove u x a =>
      exact congrArg (fun x => (some x, ())) (Prod.ext (congrArg (fun y : Node => cut 16 y)
        (s (u, .secret x.1) (.shown (.inl ⟨x, .head _, rfl⟩)))) (Prod.ext rfl (List.map_congr_left fun _ _ => s _ (.pub (tree_pub ..)))))
    | corrupt u =>
      cases corrupt
      exacts [rfl, congrArg (fun x => some (x, sub u)) (s _ (.shown (.inr ⟨.head _, rfl⟩)))]
  none := by simp [layout, JoinedTable.layout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y s := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    cases s (y.1, .secret y.2.1) (.inr rfl) with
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
theorem hides : Hides := fun _ _ e h _ sub salt corrupt hh hn hs =>
  secret_of Vrf.Core.Proof.deltaHides (layout e h sub salt corrupt) (family_ok hh hn hs) (fits corrupt)
theorem opens : Opens := fun Msg g h sub salt seed c m => by
  intro k
  refine ⟨Hash.Table.salt_append .., if_pos ⟨siblingsI_length ..,
    (climbI_siblings _ (JoinedTable.leaf (M := Id) g sub seed k.salt) c.2).trans ?_⟩⟩
  rw [show k.salt = _ from Hash.Table.salt_append ..]; exact (Hash.Table.root_append ..).symm
end Given
end Vrf.Hash.Clock
