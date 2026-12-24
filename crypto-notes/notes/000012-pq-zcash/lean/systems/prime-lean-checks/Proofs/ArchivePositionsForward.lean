import Proofs.SharedCompleteness
import Proofs.ArchiveHistoryLaws
import HostPrograms.ArchiveHost
/-! The history of files, forwards: the positions of each epoch. -/
set_option linter.deprecated false
namespace PrimeDesign.FileHist
open BuilderHist (Stp eps eps_snoc eps_late epw_eps ep_mono ep_step)
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk}
theorem sparse_take {t : Tag} : ∀ (d : Nat) (l : List W), SparseTrees.sparse t d (l.take (2 ^ d)) = SparseTrees.sparse t d l
  | d, [] => by rw [List.take_nil]
  | 0, _ :: _ => rfl
  | d + 1, x :: l => by
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (d + 1) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)).symm⟩
    have e : (x :: l).take (2 ^ (d + 1)) = x :: l.take k := by rw [hk]; rfl
    rw [e]; simp only [SparseTrees.sparse]; rw [← e, List.take_take, List.drop_take, Nat.min_eq_left (by omega), show 2 ^ (d + 1) - 2 ^ d = 2 ^ d by omega, sparse_take d (List.drop _ _)]
theorem sts_ok {e} : ∀ {b : List Stp} {u u' : W × List W}, Ok E C (b.foldlM (fun u x => do let a ← h .st [u.1, num e, x.1]; pure (a, u.2 ++ [a])) u) u' →
    ∃ N, Ok E C (sts e u.1 b) N ∧ N.map (·.2.1) = b ∧ u'.2 = u.2 ++ N.map (·.2.2) ∧ ∀ m ∈ N, Hs E C .st [m.1, num e, m.2.1.1] m.2.2
  | [], _, _, h1 => ⟨[], ok_pure.mpr rfl, rfl, by simp [ok_foldlM_nil.mp h1], nofun⟩
  | x :: b, u, _, h1 => by
    simp only [ok_foldlM_cons, ok_h, ok_bind, ok_pure] at h1
    obtain ⟨_, ⟨d, h2, rfl⟩, h3⟩ := h1
    obtain ⟨N, k1, rfl, k3, k4⟩ := sts_ok h3
    exact ⟨(u.1, x, d) :: N, ok_bind.mpr ⟨d, ok_h.mpr h2, ok_bind.mpr ⟨N, k1, ok_pure.mpr rfl⟩⟩, rfl, by simp [k3], List.forall_mem_cons.mpr ⟨h2, k4⟩⟩
theorem sts_cost {e} : ∀ {b : List Stp} {a}, Cost E (sts e a b) b.length
  | [], _ => .pure
  | _ :: b, _ => (Cost.h.bind fun _ _ => (sts_cost (b := b)).bind fun _ _ => .pure).le (by simp; omega)
/-- p finds the marks M of the stamps l and the positions P, at most n + 1, which end on tp; S: the anchors seen. -/
structure Era (c : Cfg) (E : Env) (C : Ev → Prop) (p : Pg (List Mark × List W)) (e : Nat) (l : List Stp) (n : Nat) (S : W → Prop) (tp : W)
    (M : List Mark) (P : List W) : Prop where
  run : Ok E C p (M, P) ∧ Cost E p M.length
  map : M.map (·.2.1) = l
  st : ∀ m ∈ M, Hs E C .st [m.1, num e, m.2.1.1] m.2.2 ∧ m.2.2 ∈ P
  len : P.length ≤ 2 * M.length + 1 ∧ P.length ≤ n + 1
  tag : ∀ x ∈ P, ∃ t l, t ≠ .em ∧ Hs E C t l x
  seen : ∀ x, S x → x ∈ P.take (2 ^ c.dj) ∨ x = tp
  last : P = [tp] ∨ ∃ Q r, P = Q ++ [tp] ∧ Ok E C (SparseTrees.sparse .ys c.dj Q) r ∧ Hs E C .zb [r] tp
theorem Era.imp {p e l n n' S S' tp M P} (h1 : Era c E C p e l n S tp M P) (h2 : ∀ x, S' x → S x ∨ x = tp) (h3 : n ≤ n') : Era c E C p e l n' S' tp M P :=
  { h1 with seen := fun x hx => (h2 x hx).elim (h1.seen x) .inr, len := ⟨h1.len.1, by have := h1.len.2; omega⟩ }
theorem era_new {e a l} (h1 : Hs E C .ep l a) : Era c E C (pure ([], [a])) e [] 0 (fun _ => False) a [] [a] :=
  ⟨⟨ok_pure.mpr rfl, .pure⟩, rfl, nofun, by simp, fun x hx => ⟨.ep, _, nofun, List.mem_singleton.mp hx ▸ h1⟩, nofun, .inl rfl⟩
theorem Era.step {p e l n S tp M P} (h1 : Era c E C p e l n S tp M P) {b : List Stp} (hb : b ≠ []) {u r d}
    (h2 : Ok E C (b.foldlM (fun u x => do let a ← h .st [u.1, num e, x.1]; pure (a, u.2 ++ [a])) (tp, P)) u) (h3 : Ok E C (SparseTrees.sparse .ys c.dj u.2) r)
    (h4 : Hs E C .zb [r] d) : ∃ N, Era c E C (do let y ← p; let N ← sts e tp b; pure (y.1 ++ N, y.2 ++ N.map (·.2.2) ++ [d])) e (l ++ b) (n + (b.length + 1)) S d N (u.2 ++ [d]) := by
  obtain ⟨N, k1, rfl, k3, k4⟩ := sts_ok h2
  have pos := List.length_pos_iff.mpr hb
  have := h1.len
  have sub : ∀ x ∈ P.take (2 ^ c.dj), x ∈ (P ++ N.map (·.2.2) ++ [d]).take (2 ^ c.dj) := fun x hx => by
    rw [List.append_assoc, List.take_append]; exact List.mem_append_left _ hx
  simp only at k1 k3
  rw [k3] at h3 ⊢
  refine ⟨M ++ N, ⟨ok_bind.mpr ⟨_, h1.run.1, ok_bind.mpr ⟨N, k1, ok_pure.mpr rfl⟩⟩, (h1.run.2.bind fun _ _ => sts_cost.bind fun _ _ => .pure).le (by simp)⟩,
    by rw [List.map_append, h1.map], fun m hm => ?_, by simp only [List.length_append, List.length_map, List.length_singleton] at *; omega, fun x hx => ?_,
    fun x hx => ?_, .inr ⟨_, r, rfl, h3, h4⟩⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact ⟨(h1.st m hm).1, List.mem_append_left _ (List.mem_append_left _ (h1.st m hm).2)⟩
    · exact ⟨k4 m hm, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm))⟩
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with (hx | ⟨m, hm, rfl⟩) | rfl
    · exact h1.tag x hx
    · exact ⟨.st, _, nofun, k4 m hm⟩
    · exact ⟨.zb, _, nofun, h4⟩
  · rcases h1.seen x hx with u | rfl
    · exact .inl (sub x u)
    · by_cases k : P.length ≤ 2 ^ c.dj
      · refine .inl (sub x ?_)
        rw [List.take_of_length_le k]
        rcases h1.last with u | ⟨_, _, u, _⟩ <;> rw [u] <;> simp
      · rcases h1.last with rfl | ⟨Q, r', rfl, u, v⟩
        · exact absurd (Nat.two_pow_pos _) k
        · rw [List.length_append, List.length_singleton] at k
          rw [← sparse_take, List.append_assoc, List.take_append_of_le_length (by omega), sparse_take] at h3
          cases h3.fn u; exact .inr (v.fn h4)
theorem scan_late {e lo} : ∀ {R : List Blk} {r}, c.ep (R.length - 1) < e → scan c e lo R r = pure ([], [lo])
  | [], _, _ => rfl
  | b :: R, r, h1 => by
    have := ep_mono (c := c) (Nat.sub_le R.length 1)
    replace h1 : c.ep R.length < e := h1
    simp only [scan]; rw [scan_late (by omega), pure_bind, if_neg (by omega)]
theorem tip_cons {y b r e} : tip ((y, b) :: r) e = if e = y then b else tip r e := BuilderHist.tip_cons (a := 0)
theorem tip_mem {e a r} (h1 : (e, a) ∈ r) : (e, tip r e) ∈ r := BuilderHist.tip_mem (z := 0) h1
theorem ent_mem {e a r} (h1 : (e, a) ∈ r) : (e, ent r e) ∈ r := List.mem_reverse.mp (tip_mem (List.mem_reverse.mpr h1))
theorem ent_old {e a r} (y) (h1 : (e, a) ∈ r) : ent (y :: r) e = ent r e := by
  obtain ⟨z, hz⟩ : ∃ z, r.reverse.lookup e = some z := Option.ne_none_iff_exists'.mp fun k => by
    simpa using List.lookup_eq_none_iff.mp k _ (List.mem_reverse.mpr h1)
  rw [ent, ent, List.reverse_cons, List.lookup_append, hz]; rfl
theorem ent_new {e a r} (h1 : ∀ y ∈ r, y.1 ≠ e) : ent ((e, a) :: r) e = a := by
  rw [ent, List.reverse_cons, List.lookup_append, List.lookup_eq_none_iff.mpr fun y hy => by simpa using (h1 y (List.mem_reverse.mp hy)).symm]; simp
abbrev At (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (r : List (Nat × W)) (e : Nat) (S : W → Prop) :=
  Era c E C (scan c e (ent r e) B.reverse r) e (eps c B e) (eps c (B.map ((0, []) :: ·)) e).length S (tip r e)
structure Fwd (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) (s : St) : Prop where
  hd : ∃ r, s.seen = (c.ep B.length, s.a) :: r
  rg : ∀ y ∈ s.seen, y.1 ≤ c.ep B.length
  now : s.words = epw c B (c.ep B.length) ∧ s.lo = ent s.seen (c.ep B.length) ∧ B.length ≤ 2 ^ 32
  era : ∀ e, e ≤ c.ep B.length → (∃ x, (e, x) ∈ s.seen) ∧ ∃ M P, At c E C B s.seen e (fun x => (e, x) ∈ s.seen) M P ∧ (e = c.ep B.length → P = s.pos)
  old : ∀ e, e < c.ep B.length → ∃ f z, Ok E C (SparseTrees.file (epw c B e)) f ∧ Ok E C (shut c (tip s.seen e) e f (ent s.seen e)) z ∧
    Hs E C .ep [z, num (e + 1)] (ent s.seen (e + 1))
theorem run_fwd {s : (histFile c).St} (r : Run c (histFile c) E C B s) : Fwd c E C B s := by
  induction r with
  | nil h1 =>
    obtain ⟨a, h0, h2⟩ := (ok_bind (β := St)).mp h1
    cases ok_pure.mp h2
    have z : c.ep ([] : List Blk).length = 0 := by simp [Cfg.ep]
    have en : ent [(0, a)] 0 = a := ent_new nofun
    refine ⟨⟨[], by rw [z]⟩, by rw [z]; simp, ⟨rfl, by rw [z, en], Nat.zero_le _⟩, fun e h4 => ?_, fun e _ => by omega⟩
    obtain rfl : e = 0 := by omega
    refine ⟨⟨a, List.mem_cons_self⟩, [], [a], ?_, fun _ => rfl⟩
    show Era c E C (pure ([], [ent [(0, a)] 0])) _ [] 0 _ (tip [(0, a)] 0) _ _
    rw [en, tip_cons, if_pos rfl]
    exact (era_new (ok_h.mp h0)).imp (fun x hx => .inr (by simpa using hx)) (Nat.le_refl _)
  | @snoc B s b s' _ hn _ h1 I =>
    obtain ⟨z1, z2, z3, z4, z5⟩ := s'
    replace h1 : Ok E C (tick c s B.length b) (⟨z1, z2, z3, z4, z5⟩ : St) := h1
    show Fwd c E C _ (⟨z1, z2, z3, z4, z5⟩ : St)
    generalize (⟨z1, z2, z3, z4, z5⟩ : St) = s' at h1 ⊢
    simp only [tick, ok_bind, ok_pure, ok_ite, ok_h] at h1
    obtain ⟨u, h1, a, h0, h2⟩ := h1
    have e1 : c.ep (B.length + 1) ≤ c.ep B.length + 1 := ep_step (c := c) (B.length + 1)
    have e4 : c.ep B.length ≤ c.ep (B.length + 1) := ep_mono (Nat.le_succ _)
    have ln : (B ++ [b]).length = B.length + 1 := by simp
    obtain ⟨r0, hr⟩ := I.hd
    have tz : tip s.seen (c.ep B.length) = s.a := by rw [hr, tip_cons, if_pos rfl]
    have ew : ∀ e, epw c (B ++ [b]) e = epw c B e ++ if c.ep B.length = e then b.flatMap (·.2) else [] := fun e => by
      rw [epw_eps, epw_eps, eps_snoc, List.flatMap_append]; split <;> rfl
    -- any r' that ends on the block's anchor and agrees on epochs up to this one
    have key : ∀ r' : List (Nat × W), (if c.ep B.length < c.ep (B.length + 1) then r'.tail else r') = (c.ep B.length, a.1) :: s.seen → ∀ e, e ≤ c.ep B.length →
        ent r' e = ent s.seen e → tip r' e = tip ((c.ep B.length, a.1) :: s.seen) e → (∀ x, (e, x) ∈ r' → (e, x) ∈ (c.ep B.length, a.1) :: s.seen) →
        ∃ M P, At c E C (B ++ [b]) r' e (fun x => (e, x) ∈ r') M P ∧ (e = c.ep B.length → P = a.2) := fun r' q1 e h4 q2 q3 q4 => by
      obtain ⟨_, M, P, j1, j2⟩ := I.era e h4
      simp only [At, List.reverse_append, List.reverse_singleton, List.singleton_append, scan, List.length_reverse, q1, q2, q3, List.tail_cons, List.headD_cons,
        List.map_append, List.map_singleton, eps_snoc, List.length_map, tip_cons, List.length_append]
      by_cases k : e = c.ep B.length
      · subst k
        cases j2 rfl
        rw [At, tz] at j1
        simp only [ite_true, true_and]
        rcases h0 with ⟨rfl, rfl⟩ | ⟨hb, r, k1, d, k2, rfl⟩
        · cases ok_foldlM_nil.mp h1
          simp only [ne_eq, not_true, ite_false, bind_pure, List.append_nil]
          exact ⟨M, _, j1.imp (fun x hx => (List.mem_cons.mp (q4 x hx)).symm.imp_right fun v => (Prod.mk.inj v).2) (Nat.le_add_right _ _), fun _ => rfl⟩
        · obtain ⟨N, k3⟩ := j1.step hb h1 k1 k2
          simp only [ne_eq, hb, not_false_iff, ite_true, show (s.seen.headD (0, 0)).2 = s.a by rw [hr]; rfl]
          exact ⟨N, _, k3.imp (fun x hx => (List.mem_cons.mp (q4 x hx)).symm.imp_right fun v => (Prod.mk.inj v).2) (Nat.le_refl _), fun _ => rfl⟩
      · have k' : ¬ c.ep B.length = e := fun v => k v.symm
        simp only [k, k', false_and, ite_false, bind_pure, List.append_nil, false_imp_iff, and_true]
        exact ⟨M, P, j1.imp (fun x hx => .inl ((List.mem_cons.mp (q4 x hx)).resolve_left fun v => k (Prod.mk.inj v).1)) (Nat.le_add_right _ _)⟩
    have en : ∀ y e, e ≤ c.ep B.length → ent (y :: s.seen) e = ent s.seen e := fun y e h4 => let ⟨⟨_, k⟩, _⟩ := I.era e h4; ent_old y k
    rcases h2 with ⟨v, f, h2, z, h4, a', h3, rfl⟩ | ⟨v, rfl⟩
    · have e : c.ep (B.length + 1) = c.ep B.length + 1 := by omega
      have en2 : ∀ e, e ≤ c.ep B.length → ent ((c.ep B.length + 1, a') :: (c.ep B.length, a.1) :: s.seen) e = ent s.seen e := fun e h4 =>
        let ⟨⟨_, k⟩, _⟩ := I.era e h4; (ent_old _ (List.mem_cons_of_mem _ k)).trans (ent_old _ k)
      have nw : ∀ y ∈ (c.ep B.length, a.1) :: s.seen, y.1 ≠ c.ep B.length + 1 := List.forall_mem_cons.mpr ⟨by simp, fun y hy => by have := I.rg y hy; omega⟩
      have lt : ∀ {B' : List Blk}, B'.length = B.length + 1 → c.ep (B'.length - 1) < c.ep B.length + 1 := fun k => by rw [k]; exact Nat.lt_succ_self _
      refine ⟨⟨_, by rw [ln, e]⟩, ?_, ⟨by rw [ln, e, epw_eps, eps_late (lt ln)]; rfl, by rw [ln, e, ent_new nw], by omega⟩, fun g h6 => ?_, fun g h6 => ?_⟩ <;> rw [ln, e] at *
      · simp only [List.mem_cons]
        rintro y (rfl | rfl | hy)
        · exact Nat.le_refl _
        · exact Nat.le_succ _
        · have := I.rg y hy; omega
      · by_cases k : g = c.ep B.length + 1
        · subst k
          refine ⟨⟨a', List.mem_cons_self⟩, [], [a'], ?_, fun _ => rfl⟩
          simp only [At]
          rw [scan_late (lt (by simp)), eps_late (lt (by simp)), ent_new nw, tip_cons, if_pos rfl]
          exact (era_new h3).imp (fun x hx => .inr (Prod.mk.inj ((List.mem_cons.mp hx).resolve_right fun m => nw _ m rfl)).2) (Nat.zero_le _)
        · obtain ⟨M, P, j, _⟩ := key ((c.ep B.length + 1, a') :: (c.ep B.length, a.1) :: s.seen) (if_pos v) g (by omega) (en2 g (by omega))
            (by rw [tip_cons, if_neg k]) fun x hx => (List.mem_cons.mp hx).resolve_left fun m => k (Prod.mk.inj m).1
          obtain ⟨⟨x, hx⟩, _⟩ := I.era g (by omega)
          exact ⟨⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)⟩, M, P, j, fun m => absurd m k⟩
      · dsimp only
        rw [ew, en2 g (by omega), tip_cons, if_neg (show g ≠ _ by omega), tip_cons]
        by_cases k : g = c.ep B.length
        · subst k
          rw [if_pos rfl, if_pos rfl, ent_new nw, ← I.now.1, ← I.now.2.1]; exact ⟨f, z, h2, h4, h3⟩
        · rw [if_neg k, if_neg (fun m => k m.symm), List.append_nil, en2 _ (by omega)]; exact I.old g (by omega)
    · have e : c.ep (B.length + 1) = c.ep B.length := by omega
      refine ⟨⟨_, by rw [ln, e]⟩, ?_, ⟨by rw [ln, e, ew, if_pos rfl, I.now.1], by rw [ln, e, en _ _ (Nat.le_refl _)]; exact I.now.2.1, by omega⟩,
        fun g h6 => ?_, fun g h6 => ?_⟩
      · rw [ln, e]; exact List.forall_mem_cons.mpr ⟨Nat.le_refl _, I.rg⟩
      · rw [ln, e] at h6 ⊢
        obtain ⟨⟨x, hx⟩, _⟩ := I.era g h6
        exact ⟨⟨x, List.mem_cons_of_mem _ hx⟩, key _ (if_neg v) g h6 (en _ g h6) rfl fun _ m => m⟩
      · rw [ln, e] at h6
        dsimp only
        rw [ew, en _ g (by omega), en _ _ (by omega), tip_cons, if_neg (by omega), if_neg (by omega), List.append_nil]; exact I.old g h6
end PrimeDesign.FileHist
