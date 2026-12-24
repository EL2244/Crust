import Vrf.Hash.Secrecy.Proof.Family
/-! # The chain tree with one seed a key -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay
variable {X Msg T : Type} {e : Point Node Node Msg ↪ X} {s : ChainTree.Shape} {n : ℕ}

/-- A known chain value is a head, lies below a shown value, or comes from a known seed. -/
theorem known_link [Fintype T] {D : Seeds s T} {S} {u c j} (h : (D.family e n).Known S (u, .link c j)) :
    j = 0 ∨ (∃ j', j ≤ j' ∧ (u, .link c j') ∈ S) ∨ (D.family e n).Known S (u, .seed (D.top c).1) := by
  induction j using Fin.reverseInduction with
  | last =>
    cases h with
    | pub a => simp_all [Seeds.family]
    | shown a => exact .inr (.inl ⟨_, le_rfl, a⟩)
    | hash _ a => exact .inr (.inr (a _ (by rw [show (.link c (Fin.last _) : Name s T) = derived (.inr c) from rfl,
        (View.seed u (.inr c) _ rfl).spec.2.2]; rfl)))
  | cast j ih =>
    cases h with
    | pub a => simp_all [Seeds.family]
    | shown a => exact .inr (.inl ⟨_, le_rfl, a⟩)
    | hash _ a =>
      rcases ih (a _ (by rw [(View.step u c j).spec.2.2]; rfl)) with a | ⟨j', l, a⟩ | a
      exacts [absurd a (Fin.succ_ne_zero j), .inr (.inl ⟨j', j.castSucc_le_succ.trans l, a⟩), .inr (.inr a)]
theorem path_congr [Fintype T] {D : Seeds s T} {S} {v v' : Values s n T} (h : ∀ i, (D.family e n).Known S i → v i = v' i) (u c) :
    path v u c = path v' u c := List.map_congr_left fun _ _ => h _ (.pub (tree_pub e n D ..))
theorem oneSeed_sound : (oneSeed s).Sound := ⟨fun _ _ h => (by cases h), fun
  | .inl _, _, _, h, _ | _, .inl _, _, _, h => (by cases h)
  | .inr c, .inr c', _, h, h' => congrArg _ (Fin.ext (ix_inj (c.2.trans_le (Nat.pow_le_pow_right (by decide) s.hh))
      (c'.2.trans_le (Nat.pow_le_pow_right (by decide) s.hh)) (congrArg Prod.snd (Option.some.inj (h.trans h'.symm)))))⟩
theorem fixed_oracle {P : Type} (e : P ↪ X) (g : X → Node) (p : P) : (Sim.fixed (V := fun _ => Node) g).rel (oracle e p) ((g ∘ e) p) := rfl
section
variable {g : X → Node} {z v : Values s n Unit} (sol : ((oneSeed s).family e n).Solves g z v) (u : Fin n)
include sol
theorem secret_one (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1)) :
    ChainTree.secret (M := Id) (g ∘ e) s (v (u, .seed ())) c j = v (u, .link c j) := (link_eq sol u c j).symm
theorem seed_one : v (u, .seed ()) = z (u, .seed ()) := (sol _).trans (if_neg (by simp [Seeds.family, Seeds.source, oneSeed]))
end
theorem chain_fits (corrupt) : (chainLayout e s n corrupt).Fits where
  start g sol h := by
    refine (Hop.fixed_map ..).trans ?_
    rw [show fixed g (each n fun _ => (ChainTree.scheme e s).keygen) = _ from fixed_keys g
      (f := fun x => (ChainTree.key (M := Id) (g ∘ e) s x, x)) (fun x => by
        rw [fixed_bind, ChainTree.sim_key (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]; rfl)
      (fun u : Fin n => (u, (.seed () : Name s Unit))) fun _ _ a => congrArg Prod.fst a, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => Prod.ext (funext fun u => ?_) (funext fun u => ?_))
    · show ChainTree.key (M := Id) (g ∘ e) s (z (u, .seed ())) = _
      rw [← seed_one (h z)]; exact root_eq (h z) fun c => secret_one (h z) u c 0
    · exact Prod.ext (seed_one (h z) u).symm (seed_one (h z) u).symm
  output g z v l y h := by
    refine (Hop.fixed_map ..).trans ?_
    rw [ChainTree.sim_eval (Sim.fixed g) (fixed_oracle e g), PMF.pure_map]
    exact congrArg (fun x => PMF.pure (some (g (e (.output _ _ _ x _))))) (secret_one h y.1 y.2.1.1 y.2.1.2.succ)
  act g z v l a h := by
    cases a with
    | prove u x a =>
      refine (Hop.fixed_map ..).trans ?_
      rw [show fixed g ((ChainTree.scheme e s).prove ..) = _ from Hop.fixed_map .., ChainTree.sim_prove (Sim.fixed g) (fixed_oracle e g),
        PMF.pure_map, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (congrArg (fun x => (some x, ())) (Prod.ext ?_ ?_)) (update_eq_self ..))
      exacts [secret_one h u x.1.1 x.1.2.succ, path_eq h (fun c => secret_one h u c 0) x.1.1]
    | corrupt u => rfl
  pub v v' h := funext fun u => h _ (.pub (tree_pub e n _ ..))
  ans l a v v' h := by
    cases a with
    | prove u x a => exact congrArg (fun x => (some x, ())) (Prod.ext (h _ (.shown (.inl ⟨x, .head _, rfl⟩))) (path_congr h ..))
    | corrupt u =>
      cases corrupt
      exacts [rfl, congrArg some (h _ (.shown (.inr ⟨.head _, rfl⟩)))]
  none := by simp [chainLayout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun b => ⟨.tail _ b.1, b.2⟩
  opens l y h := by
    refine ⟨l, List.suffix_refl l, ?_⟩
    rcases known_link (h (y.1, .link y.2.1.1 y.2.1.2.succ) (.inr rfl)) with a | ⟨j, b, ⟨x, a, c⟩ | a⟩ | a
    · exact absurd a (Fin.succ_ne_zero _)
    · obtain ⟨d, rfl⟩ := Name.link.inj c
      exact .inr ⟨x, (), a, .inr ⟨d, Fin.succ_le_succ_iff.1 b⟩⟩
    · cases a.2
    · cases a with
      | pub a => simp [Seeds.family] at a
      | shown a =>
        rcases a with ⟨_, _, a⟩ | a
        · cases a
        · obtain ⟨p, q, rfl⟩ := List.append_of_mem a.1
          exact .inl ⟨q, List.suffix_append .., trivial⟩
      | hash a _ => simp [Seeds.family, Seeds.source, oneSeed] at a
theorem chain_of (H : Laws.DeltaHides) : Chain := fun _ _ e s n corrupt δ h => by
  have := s.hL.1
  have l : (n * (2 ^ s.h * s.L) : ℕ) / 2 ^ 256 ≤ δ := by push_cast; rwa [← mul_assoc]
  have := family_ok (e := e) (n := n) oneSeed_sound (M := 2 ^ s.h * (s.L + 2) + 1) (by simp [add_comm]) (le_trans (by
    gcongr; exact Nat.succ_le_of_lt (by positivity)) l) l
  push_cast at this
  exact secret_of H (chainLayout e s n corrupt) this (chain_fits corrupt)
theorem hands : Hands := fun _ => ⟨fun g s seed p p' m a b => by
  have : (ChainTree.down (M := Id) g (p.2 - p'.2) (ChainTree.prove (M := Id) g s seed p).1, (ChainTree.prove (M := Id) g s seed p).2) =
      ChainTree.prove (M := Id) g s seed p' := by
    have := ChainTree.down_secret g s seed p.1 (j := p'.2 + 1) (k := p.2 - p'.2) (by have := p.2.2; omega)
    rw [show (p'.2 + 1 + (p.2 - p'.2) : ℕ) = p.2 + 1 by omega] at this
    exact Prod.ext (this.trans (by rw [← a]; rfl)) (by rw [show (ChainTree.prove (M := Id) g s seed p').2 = siblingsI _ _ _ p'.1 from rfl, a]; rfl)
  intro pk π
  exact (congrArg _ this).trans (ChainTree.verify_prove ..), fun _ _ _ _ _ => Hash.Table.verify_prove ..⟩
end Vrf.Hash.Secrecy
