import Vrf.Hash.Secrecy.Proof.Chain
/-! # The chain tree with a seed tree -/
noncomputable section
namespace Vrf.Hash.Secrecy.Forward
open Classical Common Quantum.Textbook Function Vrf.Core Vrf.Hash.Delay
variable {X Msg : Type} {e : Point Node Node Msg ↪ X} {s : ChainTree.Shape} {n : ℕ}

/-! ## Numbers -/
theorem first_le {t l k : ℕ} : first s t l ≤ k ↔ 2 ^ s.h + t ≤ k * 2 ^ (s.h - l) := by
  have : 0 < 2 ^ (s.h - l) := by positivity
  rw [first, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul this, Nat.succ_mul]; omega
theorem le_first {t l : ℕ} (a : l ≤ s.h) : 2 ^ l ≤ first s t l := by
  by_contra c
  have := first_le.1 (Nat.le_sub_one_of_lt (not_le.1 c))
  rw [Nat.sub_mul, ← pow_add, Nat.add_sub_cancel' a] at this
  have : 0 < 2 ^ (s.h - l) := by positivity
  have : 0 < 2 ^ s.h := by positivity
  omega
theorem mem_depths {t l : ℕ} : l ∈ depths s t ↔ l ≤ s.h ∧ first s t l < 2 ^ (l + 1) := by simp [depths]
theorem val_ofNat {k l : ℕ} (a : l ≤ s.h) (b : k < 2 ^ (l + 1)) : (Fin.ofNat (2 ^ (s.h + 1)) k).1 = k :=
  Nat.mod_eq_of_lt (b.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
theorem half {l : ℕ} (a : l + 1 ≤ s.h) : 2 ^ (s.h - l) = 2 * 2 ^ (s.h - (l + 1)) := by
  rw [← pow_succ', show s.h - (l + 1) + 1 = s.h - l by omega]
theorem up_eq {k l : ℕ} (a : l + 1 ≤ s.h) (b : 2 ^ (l + 1) ≤ k) (c : k < 2 ^ (l + 2)) :
    (seeds s).src (.inl (Fin.ofNat _ k)) = some (Fin.ofNat _ (k / 2), ix (k % 2)) := by
  have : 0 < 2 ^ l := by positivity
  simp only [Seeds.src, seeds, Sum.elim, val_ofNat a c]; exact if_pos (by omega)
theorem sound : (seeds s).Sound := by
  have v (k : Fin (2 ^ (s.h + 1))) : (Fin.ofNat (2 ^ (s.h + 1)) (k / 2)).1 = k / 2 := val_ofNat le_rfl (by omega)
  have w (c : Fin (2 ^ s.h)) : (Fin.ofNat (2 ^ (s.h + 1)) (2 ^ s.h + c)).1 = 2 ^ s.h + c := val_ofNat le_rfl (by omega)
  refine ⟨fun k p h => ?_, fun a b p h h' => ?_⟩
  · simp only [seeds] at h ⊢
    split_ifs at h; cases h; rw [v]; omega
  · replace h := h.trans h'.symm
    rcases a with k | c <;> rcases b with k' | c' <;> simp only [Seeds.src, seeds, Sum.elim] at h h'
    · split_ifs at h h'
      have a := congrArg Fin.val (Prod.mk.inj (Option.some.inj h)).1
      have := ix_inj (by omega) (by omega) (Prod.mk.inj (Option.some.inj h)).2
      rw [v, v] at a; rw [show k = k' from Fin.ext (by omega)]
    · split_ifs at h
      have a := congrArg Fin.val (Prod.mk.inj (Option.some.inj h)).1
      rw [v, w] at a; omega
    · split_ifs at h
      have a := congrArg Fin.val (Prod.mk.inj (Option.some.inj h)).1
      rw [v, w] at a; omega
    · have a := congrArg Fin.val (Prod.mk.inj (Option.some.inj h)).1
      rw [w, w] at a; rw [show c = c' from Fin.ext (by omega)]

/-! ## Kept seeds -/
/-- The seed k at depth l, or one above it, is kept. -/
def Reach (K : Kept) : ℕ → ℕ → Prop
  | 0, k => ∃ x, (k, x) ∈ K
  | l + 1, k => (∃ x, (k, x) ∈ K) ∨ Reach K l (k / 2)
theorem Reach.here {K : Kept} {l k x} (h : (k, x) ∈ K) : Reach K l k := by cases l; exacts [⟨x, h⟩, .inl ⟨x, h⟩]
theorem lookup_cases (K : Kept) (k) : (∃ x, K.lookup k = some x ∧ (k, x) ∈ K) ∨ K.lookup k = none ∧ ∀ x, (k, x) ∉ K := by
  induction K with
  | nil => simp
  | cons a K ih =>
    by_cases c : k = a.1
    · exact .inl ⟨a.2, by simp [List.lookup, c], by simp [c]⟩
    · rw [List.lookup, beq_false_of_ne c]
      exact ih.imp (fun ⟨x, a, b⟩ => ⟨x, a, .tail _ b⟩) fun b => ⟨b.1, fun x h => (List.mem_cons.1 h).elim
        (fun d => c (congrArg Prod.fst d)) (b.2 x)⟩
theorem reach_root (x) {l k} (a : 2 ^ l ≤ k) (b : k < 2 ^ (l + 1)) : Reach [(1, x)] l k := by
  induction l generalizing k with
  | zero => exact ⟨x, by simp; omega⟩
  | succ l ih => exact .inr (ih (by omega) (by omega))
theorem reach_kept (f : ℕ → Node) {t l k} (c : l ≤ s.h) (a : 2 ^ l ≤ k) (b : k < 2 ^ (l + 1)) (d : 2 ^ s.h + t ≤ k * 2 ^ (s.h - l)) :
    Reach ((depths s t).map fun l => (first s t l, f l)) l k := by
  induction l generalizing k with
  | zero =>
    have := first_le.2 d; have := le_first (s := s) (t := t) c
    exact ⟨f 0, List.mem_map.2 ⟨0, mem_depths.2 ⟨c, by omega⟩, by simp; omega⟩⟩
  | succ l ih =>
    rcases (first_le.2 d).eq_or_lt with x | x
    · exact .inl ⟨f _, List.mem_map.2 ⟨_, mem_depths.2 ⟨c, by omega⟩, by rw [x]⟩⟩
    · refine .inr (ih (by omega) (by omega) (by omega) ((first_le.1 (Nat.le_sub_one_of_lt x)).trans ?_))
      rw [half c, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

/-! ## The code under a fixed hash -/
section
variable {M M' : Type → Type _} [Monad M] [Monad M'] [LawfulMonad M] [LawfulMonad M'] (S : Sim M M')
  {H : Point Node Node Msg → M Node} {H' : Point Node Node Msg → M' Node} (h : ∀ p, S.rel (H p) (H' p))
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_each {β : Type} {m} {f : Fin m → M β} {f' : Fin m → M' β} (h : ∀ i, S.rel (f i) (f' i)) : S.rel (each m f) (each m f') := by
  induction m with
  | zero => exact S.pure _
  | succ m ih => exact S.bind (h 0) fun _ => S.bind (ih fun _ => h _) fun _ => S.pure _
include h
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_seed (K l k) : S.rel (seed H K l k) (seed H' K l k) := by
  induction l generalizing k with
  | zero => exact S.pure _
  | succ l ih => unfold seed; cases K.lookup k; exacts [S.bind (ih _) fun _ => h _, S.pure _]
theorem sim_keep (K t) : S.rel (keep H s K t) (keep H' s K t) := S.mapM (fun _ => S.map _ (sim_seed S h ..)) _
omit [LawfulMonad M] [LawfulMonad M'] in
theorem sim_secret (K c j) : S.rel (secret H s K c j) (secret H' s K c j) :=
  S.bind (sim_seed S h ..) fun _ => ChainTree.sim_secret S h ..
theorem sim_keygen (x) : S.rel (keygen H s x) (keygen H' s x) :=
  S.bind (sim_keep S h ..) fun _ => S.bind (S.node (fun _ _ _ _ => h _) (fun _ => sim_secret S h ..) ..) fun _ =>
    S.bind (sim_each S fun _ => S.siblings (fun _ _ _ _ => h _) (fun _ => sim_secret S h ..) ..) fun _ => S.pure _
end
theorem each_id {β : Type} {m} (f : Fin m → β) : each (M := Id) m f = f := by
  induction m with
  | zero => exact funext fun i => i.elim0
  | succ m ih => exact (congrArg (Fin.cons (α := fun _ => β) (f 0)) (ih fun i => f i.succ)).trans (Fin.cons_self_tail f)
section
variable {g : X → Node} {z v : Values s n (Fin (2 ^ (s.h + 1)))} (sol : ((seeds s).family e n).Solves g z v) {u : Fin n} {K : Kept}
  (hK : ∀ a ∈ K, a.2 = v (u, .seed (Fin.ofNat _ a.1)))
include sol hK
theorem seed_eq {l k} (c : l ≤ s.h) (a : 2 ^ l ≤ k) (b : k < 2 ^ (l + 1)) (r : Reach K l k) :
    seed (M := Id) (g ∘ e) K l k = v (u, .seed (Fin.ofNat _ k)) := by
  induction l generalizing k with
  | zero =>
    rcases lookup_cases K k with ⟨x, y, w⟩ | y
    · rw [seed, y]; exact hK _ w
    · exact (y.2 _ r.choose_spec).elim
  | succ l ih =>
    rcases lookup_cases K k with ⟨x, y, w⟩ | y
    · rw [seed, y]; exact hK _ w
    · rw [seed, y.1, ih (by omega) (by omega) (by omega) (r.resolve_left fun ⟨x, a⟩ => y.2 x a)]
      exact ((View.seed u _ _ (up_eq c a b)).value sol).symm
theorem secret_eq (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1)) (r : Reach K s.h (2 ^ s.h + c)) :
    secret (M := Id) (g ∘ e) s K c j = v (u, .link c j) := by
  rw [secret, seed_eq sol hK le_rfl (by omega) (by omega) r]; exact (link_eq sol u c j).symm
theorem keep_eq (t) (r : ∀ l ∈ depths s t, Reach K l (first s t l)) : keep (M := Id) (g ∘ e) s K t = (owner v u t).kept :=
  (List.mapM_pure (m := Id) ..).trans (List.map_congr_left fun l hl => congrArg (first s t l, ·)
    (seed_eq sol hK (mem_depths.1 hl).1 (le_first (mem_depths.1 hl).1) (mem_depths.1 hl).2 (r l hl)))
end
theorem root_kept (v : Values s n (Fin (2 ^ (s.h + 1)))) (u) :
    ∀ a ∈ [(1, v (u, .seed (Fin.ofNat _ 1)))], a.2 = v (u, .seed (Fin.ofNat _ a.1)) := by simp
theorem owner_kept (v : Values s n (Fin (2 ^ (s.h + 1)))) (u t) : ∀ a ∈ (owner v u t).kept, a.2 = v (u, .seed (Fin.ofNat _ a.1)) := by
  simp [owner]
theorem keygen_eq {g : X → Node} {z v} (sol : ((seeds s).family e n).Solves g z v) (u) :
    keygen (M := Id) (g ∘ e) s (v (u, .seed (Fin.ofNat _ 1))) = owner v u 0 := by
  have hd (c : Fin (2 ^ s.h)) := secret_eq sol (root_kept v u) c 0 (reach_root _ (by omega) (by omega))
  show Owner.mk 0 (keep (M := Id) ..) (nodeI ..) (each (M := Id) _ fun c => siblingsI ..) = _
  rw [keep_eq sol (root_kept v u) 0 fun l hl => reach_root _ (le_first (mem_depths.1 hl).1) (mem_depths.1 hl).2, root_eq sol hd,
    each_id, funext (path_eq sol hd)]; rfl
theorem known_seed {l} {u : Fin n} {d k} (c : d ≤ s.h) (a : 2 ^ d ≤ k) (b : k < 2 ^ (d + 1))
    (h : ((seeds s).family e n).Known ((layout s e n).shown l) (u, .seed (Fin.ofNat _ k))) :
    ∃ l', (.steal u, true) :: l' <:+ l ∧ 2 ^ s.h + time u l' ≤ k * 2 ^ (s.h - d) := by
  induction d generalizing k with
  | zero =>
    cases h with
    | pub a => simp [Seeds.family] at a
    | shown x =>
      obtain ⟨_, _, x⟩ | ⟨l', x, d', y, w⟩ := x
      · cases x
      · have := congrArg Fin.val (Name.seed.inj w)
        rw [val_ofNat c b, val_ofNat (mem_depths.1 y).1 (mem_depths.1 y).2] at this
        have r := (Nat.pow_lt_pow_iff_right (by decide)).1 ((le_first (mem_depths.1 y).1).trans_lt (this ▸ b))
        exact ⟨l', x, first_le.1 (by rw [this, show d' = 0 by omega])⟩
    | hash x _ => simp [Seeds.family, Seeds.source, seeds, show k = 1 by omega] at x
  | succ d ih =>
    cases h with
    | pub a => simp [Seeds.family] at a
    | shown x =>
      obtain ⟨_, _, x⟩ | ⟨l', x, d', y, w⟩ := x
      · cases x
      · have := congrArg Fin.val (Name.seed.inj w)
        rw [val_ofNat c b, val_ofNat (mem_depths.1 y).1 (mem_depths.1 y).2] at this
        have r := (Nat.pow_lt_pow_iff_right (by decide)).1 ((le_first (mem_depths.1 y).1).trans_lt (this ▸ b))
        have r' := (Nat.pow_lt_pow_iff_right (by decide)).1 (a.trans_lt (this.trans_lt (mem_depths.1 y).2))
        exact ⟨l', x, first_le.1 (by rw [this, show d' = d + 1 by omega])⟩
    | hash _ x =>
      obtain ⟨l', y, w⟩ := ih (by omega) (k := k / 2) (by omega) (by omega) (x _ (by
        rw [show (.seed (Fin.ofNat _ k) : Name s _) = derived (.inl _) from rfl, (View.seed u _ _ (up_eq c a b)).spec.2.2]; rfl))
      refine ⟨l', y, w.trans ?_⟩
      rw [half c, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
end Vrf.Hash.Secrecy.Forward
