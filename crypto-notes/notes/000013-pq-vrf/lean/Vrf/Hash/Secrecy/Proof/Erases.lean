import Vrf.Hash.Secrecy.Proof.Forward
/-! # Forward security -/
noncomputable section
namespace Vrf.Hash.Secrecy.Forward
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay
variable {X Msg : Type} {e : Point Node Node Msg ↪ X} {s : ChainTree.Shape} {n : ℕ}

theorem root_seed {g : X → Node} {z v} (sol : ((seeds s).family e n).Solves g z v) (u) :
    v (u, .seed (Fin.ofNat _ 1)) = z (u, .seed (Fin.ofNat _ 1)) :=
  (sol _).trans (if_neg (by simp [Seeds.family, Seeds.source, seeds]))
theorem fits : (layout s e n).Fits where
  start g sol h := by
    refine (Hop.fixed_map ..).trans ?_
    rw [fixed_keys g (f := fun x => (x, keygen (M := Id) (g ∘ e) s x)) (fun x => by
        rw [Hop.fixed_map, sim_keygen (Sim.fixed g) (fixed_oracle e g), PMF.pure_map])
      (fun u : Fin n => (u, (.seed (Fin.ofNat _ 1) : Name s (Fin (2 ^ (s.h + 1)))))) fun _ _ a => congrArg Prod.fst a, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun z => ?_)
    simp only [comp, ← root_seed (h z), keygen_eq (h z)]; rfl
  output g z v l y h := by
    refine (fixed_bind ..).trans ?_
    rw [sim_secret (Sim.fixed g) (fixed_oracle e g), PMF.pure_bind]
    exact congrArg (fun x => PMF.pure (some (g (e (.output _ _ _ x _)))))
      (secret_eq h (root_kept v y.1) y.2.1.1 y.2.1.2.succ (reach_root _ (by omega) (by omega)))
  act g z v l a h := by
    cases a with
    | prove u p =>
      refine (Hop.fixed_map ..).trans ?_
      have st (b) : (layout s e n).state v ((.prove u p, b) :: l) = (layout s e n).state v l :=
        funext fun u' => by simp [layout, time]
      rw [st]
      show (fixed g (prove (oracle e) s (owner v u (time u l)) p)).map _ = .pure (if time u l ≤ p.1 then some (proof v u p) else none, _)
      unfold prove
      by_cases c : time u l ≤ p.1
      · rw [if_pos c, if_pos (show (owner v u (time u l)).time ≤ p.1 from c), Hop.fixed_map,
          sim_secret (Sim.fixed g) (fixed_oracle e g), PMF.pure_map, PMF.pure_map]
        exact congrArg (fun x => PMF.pure (some (x, _), _)) (secret_eq h (owner_kept v u _) p.1 p.2.succ
          (reach_kept _ le_rfl (by omega) (by omega) (by simpa using c)))
      · rw [if_neg c, if_neg (show ¬ (owner v u (time u l)).time ≤ p.1 from c)]; exact PMF.pure_map ..
    | tick u =>
      refine (Hop.fixed_map ..).trans ?_
      rw [tick, Hop.fixed_map, sim_keep (Sim.fixed g) (fixed_oracle e g), PMF.pure_map, PMF.pure_map,
        show keep (M := Id) (g ∘ e) s ((layout s e n).state v l u).2.kept (((layout s e n).state v l u).2.time + 1) = _ from keep_eq h (owner_kept v u (time u l)) (time u l + 1) fun d hd =>
          reach_kept _ (mem_depths.1 hd).1 (le_first (mem_depths.1 hd).1) (mem_depths.1 hd).2
            (le_trans (by omega) (first_le.1 le_rfl))]
      refine congrArg (fun x => PMF.pure ((), x)) (funext fun u' => ?_)
      by_cases c : u' = u
      · subst c; simp [layout, time, owner]
      · simp [layout, time, c, Ne.symm c]
    | steal u => exact congrArg (fun x => PMF.pure (_, x)) (funext fun u' => by simp [layout, time])
  pub v v' h := funext fun u => h _ (.pub (tree_pub e n _ ..))
  ans l a v v' h := by
    cases a with
    | prove u p =>
      simp only [layout] at h ⊢
      split_ifs with c
      · exact congrArg some (Prod.ext (h _ (.shown (.inl ⟨p, by simp [c], rfl⟩))) (path_congr h ..))
      · rfl
    | tick u => rfl
    | steal u =>
      simp only [layout, owner, path_congr h, h _ (.pub (tree_pub e n _ ..))]
      congr 1
      exact List.map_congr_left fun d hd => congrArg (_, ·) (h _ (.shown (.inr ⟨l, List.suffix_refl _, d, hd, rfl⟩)))
  none := by simp [layout]
  grows l a i := Or.imp (fun ⟨x, b, c⟩ => ⟨x, .tail _ b, c⟩) fun ⟨l', b, c⟩ => ⟨l', b.trans (List.suffix_cons ..), c⟩
  opens l y h := by
    rcases known_link (h (y.1, .link y.2.1.1 y.2.1.2.succ) (.inr rfl)) with a | ⟨j, b, ⟨x, a, c⟩ | ⟨_, _, _, _, a⟩⟩ | a
    · exact absurd a (Fin.succ_ne_zero _)
    · obtain ⟨d, rfl⟩ := Name.link.inj c
      obtain ⟨p, q, rfl⟩ := List.append_of_mem a
      exact ⟨_, List.suffix_append .., rfl, d, Fin.succ_le_succ_iff.1 b⟩
    · cases a
    · obtain ⟨l', a, b⟩ := known_seed le_rfl (by omega) (by omega) a
      exact ⟨_, a, rfl, by simpa using b⟩
theorem erases_of (H : Laws.DeltaHides) : Erases := fun _ _ e s n δ h => by
  have := s.hL.1
  have l : (n * (2 ^ s.h * (s.L + 1)) : ℕ) / 2 ^ 256 ≤ δ := by push_cast; rwa [← mul_assoc]
  have := family_ok (e := e) (n := n) sound (M := 2 ^ s.h * (s.L + 4)) (by simp [pow_succ]; exact le_of_eq (by ring))
    (le_trans (by gcongr; rw [Fintype.card_fin, pow_succ]; gcongr; omega) l) (le_trans (by gcongr; omega) l)
  push_cast at this
  exact secret_of H (layout s e n) this fits
theorem hands : Hands := fun Msg g s x t p => by
  have ok := family_ok (e := Embedding.refl (Point Node Node Msg)) (n := 1) (sound (s := s)) le_rfl (le_max_left ..) (le_max_right ..)
  obtain ⟨v, sol, -⟩ := (computes _ _ _ _ _ _ _ ok g fun _ => x).1
  have r : v (0, .seed (Fin.ofNat _ 1)) = x := root_seed sol 0
  have k0 : keygen (M := Id) g s x = owner v 0 0 := r ▸ keygen_eq sol 0
  have kt (t) : (tick (M := Id) g s)^[t] (keygen (M := Id) g s x) = owner v 0 t := by
    induction t with
    | zero => exact k0
    | succ t ih =>
      rw [iterate_succ_apply', ih]
      exact congrArg (Owner.mk (t + 1) · _ _) (keep_eq sol (owner_kept v 0 t) (t + 1) fun d hd =>
        reach_kept _ (mem_depths.1 hd).1 (le_first (mem_depths.1 hd).1) (mem_depths.1 hd).2 (le_trans (by omega) (first_le.1 le_rfl)))
  have top (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1)) : secret (M := Id) g s [(1, x)] c j = v (0, .link c j) :=
    r ▸ secret_eq sol (root_kept v 0) c j (reach_root _ (by omega) (by omega))
  have dn (c : Fin (2 ^ s.h)) (j k) (a : j + k ≤ s.L) :
      ChainTree.down (M := Id) g k (secret (M := Id) g s [(1, x)] c (j + k)) = secret (M := Id) g s [(1, x)] c j :=
    ChainTree.down_secret g s _ c a
  intro k
  have kk : k = owner v 0 t := kt t
  refine ⟨by rw [kk, k0]; rfl, fun a => if_neg (by rw [kk]; exact a.not_ge), fun a => ?_⟩
  refine ⟨(secret (M := Id) g s [(1, x)] p.1 (p.2 + 1), (keygen (M := Id) g s x).paths p.1), ?_, fun p' m b c => ?_⟩
  · rw [kk, k0, show secret (M := Id) g s [(1, x)] p.1 (p.2 + 1) = _ from top p.1 p.2.succ]
    exact (if_pos a).trans (congrArg (fun y => some (y, _)) (secret_eq sol (owner_kept v 0 t) p.1 p.2.succ
      (reach_kept _ le_rfl (by omega) (by omega) (by simpa using a))))
  · have := dn p.1 (p'.2 + 1) (p.2 - p'.2) (by have := p.2.2; omega)
    rw [show (p'.2 + 1 + (p.2 - p'.2) : ℕ) = p.2 + 1 by omega] at this
    rw [ChainTree.verify_eq, show k.pk = (keygen (M := Id) g s x).pk by rw [kk, k0]; rfl, this, ← b]
    have path : (keygen (M := Id) g s x).paths p'.1 = siblingsI (ChainTree.par (M := Id) g) (secret (M := Id) g s [(1, x)] · 0) s.h p'.1 :=
      congrFun (each_id _) _
    refine if_pos ((ChainTree.opens_iff ..).2 ⟨path ▸ siblingsI_length .., ?_⟩)
    have z := dn p'.1 0 (p'.2 + 1) (by have := p'.2.2; omega)
    rw [Nat.zero_add] at z
    show climbI _ 0 p'.1 (ChainTree.down (M := Id) g _ _) _ = _
    rw [z, path]; exact climbI_siblings _ (secret (M := Id) g s [(1, x)] · 0) p'.1.2
end Vrf.Hash.Secrecy.Forward
