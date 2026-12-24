import Vrf.Hash.Audit.Statement.Tree
import Vrf.Hash.Proof.Honest
/-! The narrow tree at a fixed hash: addresses, the registrar's points, and the highest input that is not among them. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common
variable {In N : Type}

theorem addr_inj {h l l' i i' : ℕ} (hh : h ≤ 31) (hl : l ≤ h) (hl' : l' ≤ h) (hi : i < 2 ^ (h - l)) (hi' : i' < 2 ^ (h - l'))
    (e : addr h l i = addr h l' i') : l = l' ∧ i = i' := by
  have b (m : ℕ) : 2 ^ (h - m) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have e' : 2 ^ (h - l) + i = 2 ^ (h - l') + i' := by
    have := congrArg Fin.val e
    simp only [addr, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by have := b l; omega), Nat.mod_eq_of_lt (by have := b l'; omega)] at this
  have p {a b : ℕ} (h : a < b) : 2 * 2 ^ a ≤ 2 ^ b := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) h
  rcases lt_trichotomy (h - l) (h - l') with c | c | c
  · have := p c; omega
  · rw [c] at e'; omega
  · have := p c; omega
variable (g : Addr → In → N) (join : N × N ↪ In) (h : ℕ) (v : Fin (2 ^ h) → In)
/-- The hash that notes address and input. -/
abbrev mark (a : Addr) (x : In) : Log (Addr × In) N := noted (fun u => g u.1 u.2) (a, x)
abbrev val (l i : ℕ) : N := nodeI (par (M := Id) g join h) (leaf (M := Id) g h v) l i
/-- The input that the registrar hashes at level l and index i. -/
def inp : ℕ → ℕ → In
  | 0, i => v (Fin.ofNat _ i)
  | l + 1, i => join (val g join h v l (2 * i), val g join h v l (2 * i + 1))
theorem val_eq (l i : ℕ) : val g join h v l i = g (addr h l i) (inp g join h v l i) := by cases l <;> rfl
abbrev sub (l i : ℕ) := node (par (mark g) join h) (leaf (mark g) h v) l i
theorem sub_fst (l i : ℕ) : (sub g join h v l i).1 = val g join h v l i :=
  (Sim.value _).node (fun _ _ _ _ => rfl) (fun _ => rfl) l i
theorem sub_succ (l i : ℕ) : (sub g join h v (l + 1) i).2 = (sub g join h v l (2 * i)).2 ++
    ((sub g join h v l (2 * i + 1)).2 ++ [(addr h (l + 1) i, inp g join h v (l + 1) i)]) := by
  simp only [sub, node, Log.bind_snd, inp, ← sub_fst]; rfl
theorem mem_sub {l i : ℕ} {u} : u ∈ (sub g join h v l i).2 ↔
    ∃ l' i', l' ≤ l ∧ i' / 2 ^ (l - l') = i ∧ u = (addr h l' i', inp g join h v l' i') := by
  induction l generalizing i with
  | zero =>
    refine List.mem_singleton.trans ⟨fun e => ⟨0, i, le_rfl, by simp, e⟩, fun ⟨l', i', a, b, c⟩ => ?_⟩
    obtain rfl := Nat.le_zero.1 a
    obtain rfl : i' = i := by simpa using b
    exact c
  | succ l ih =>
    have d {l' : ℕ} (a : l' ≤ l) (i' : ℕ) : i' / 2 ^ (l + 1 - l') = i' / 2 ^ (l - l') / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    simp only [sub_succ, List.mem_append, ih, List.mem_singleton]
    refine ⟨?_, fun ⟨l', i', a, b, c⟩ => ?_⟩
    · rintro (⟨l', i', a, b, c⟩ | ⟨l', i', a, b, c⟩ | c)
      · exact ⟨l', i', by omega, by rw [d a]; omega, c⟩
      · exact ⟨l', i', by omega, by rw [d a]; omega, c⟩
      · exact ⟨l + 1, i, le_rfl, by simp, c⟩
    · rcases a.eq_or_lt with rfl | a
      · obtain rfl : i' = i := by simpa using b
        exact .inr (.inr c)
      · rw [d (by omega)] at b
        rcases Nat.mod_two_eq_zero_or_one (i' / 2 ^ (l - l')) with m | m
        · exact .inl ⟨l', i', by omega, by omega, c⟩
        · exact .inr (.inl ⟨l', i', by omega, by omega, c⟩)
theorem below {h l l' i i' : ℕ} (hl : l ≤ h) (hi : i < 2 ^ (h - l)) (a : l' ≤ l) (b : i' / 2 ^ (l - l') = i) :
    i' < 2 ^ (h - l') := by
  rw [show h - l' = h - l + (l - l') by omega, pow_add]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 (b ▸ hi)
theorem nodup_sub (hh : h ≤ 31) {l i : ℕ} (hl : l ≤ h) (hi : i < 2 ^ (h - l)) : ((sub g join h v l i).2.map Prod.fst).Nodup := by
  induction l generalizing i with
  | zero => exact List.nodup_singleton _
  | succ l ih =>
    have p : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    have l₀ : l ≤ h := by omega
    simp only [sub_succ, List.map_append, List.nodup_append, List.mem_append, List.mem_map, mem_sub, List.map_singleton,
      List.mem_singleton, List.nodup_singleton]
    refine ⟨ih l₀ (by omega), ⟨ih l₀ (by omega), trivial, ?_⟩, ?_⟩
    · rintro _ ⟨_, ⟨l', i', a, b, rfl⟩, rfl⟩ _ rfl e
      have := addr_inj hh (by omega) hl (below l₀ (by omega) a b) hi e; omega
    · rintro _ ⟨_, ⟨l', i', a, b, rfl⟩, rfl⟩ _ (⟨_, ⟨l₂, i₂, a₂, b₂, rfl⟩, rfl⟩ | rfl) e
      · obtain ⟨rfl, rfl⟩ := addr_inj hh (by omega) (by omega) (below l₀ (by omega) a b) (below l₀ (by omega) a₂ b₂) e
        omega
      · have := addr_inj hh (by omega) hl (below l₀ (by omega) a b) hi e; omega
/-- The registrar's points. -/
abbrev points := (root (mark g) join h v).2
theorem nodup_points (hh : h ≤ 31) : ((points g join h v).map Prod.fst).Nodup := nodup_sub g join h v hh le_rfl (by simp)
theorem mem_points {l i : ℕ} (hl : l ≤ h) (hi : i < 2 ^ (h - l)) : (addr h l i, inp g join h v l i) ∈ points g join h v :=
  (mem_sub ..).2 ⟨l, i, hl, Nat.div_eq_of_lt hi, rfl⟩

theorem climb_addr (l c : ℕ) (x y : N) {p p' : List N} (e : p.length = p'.length) :
    (climb (par (mark g) join h) l c x p).2.map Prod.fst = (climb (par (mark g) join h) l c y p').2.map Prod.fst := by
  induction p generalizing l c x y p' with
  | nil => cases p' <;> simp_all [climb]
  | cons s p ih =>
    cases p' with
    | nil => simp at e
    | cons s' p' => simp only [climb]; split <;> simpa [par] using ih _ _ _ _ (Nat.succ.inj e)
theorem climb_points (n l c : ℕ) (hl : l + n = h) (hc : c < 2 ^ n) : ∀ u ∈ (climb (par (mark g) join h) l c (val g join h v l c)
    ((List.range n).map fun k => val g join h v (l + k) ((c / 2 ^ k) ^^^ 1))).2, u ∈ points g join h v := by
  induction n generalizing l c with
  | zero => simp [climb]
  | succ n ih =>
    have e : (if c % 2 = 0 then par (mark g) join h l (c / 2) (val g join h v l c) (val g join h v l (c ^^^ 1))
        else par (mark g) join h l (c / 2) (val g join h v l (c ^^^ 1)) (val g join h v l c)) =
        mark g (addr h (l + 1) (c / 2)) (inp g join h v (l + 1) (c / 2)) := by
      rw [xor_one, inp]; split
      · rw [show 2 * (c / 2) = c by omega]; rfl
      · rw [show 2 * (c / 2) = c - 1 by omega, show c - 1 + 1 = c by omega]; rfl
    have hc' : c / 2 < 2 ^ n := by rw [pow_succ] at hc; omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [climb, Nat.add_zero, pow_zero, Nat.div_one, e, Log.bind_snd, noted_snd, noted_fst, ← val_eq,
      List.singleton_append]
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact mem_points g join h v (by omega) (by rwa [show h - (l + 1) = n by omega])
    · refine ih (l + 1) (c / 2) (by omega) hc' u ?_
      rw [show (fun k => val g join h v (l + 1 + k) (c / 2 / 2 ^ k ^^^ 1)) = _ from funext fun k => ?_]
      · exact hu
      simp only [Function.comp, Nat.div_div_eq_div_mul, ← pow_succ', Nat.succ_eq_add_one]; congr 1; omega
/-- The last member of t outside T. -/
def lastOut (T t : List (Addr × In)) := (t.filter (· ∉ T)).getLast?
theorem lastOut_congr {T T' : List (Addr × In)} (e : ∀ u, u ∈ T ↔ u ∈ T') (t) : lastOut T t = lastOut T' t := by
  simp only [lastOut, e]
theorem last_stray {T t t₀ : List (Addr × In)} (hT : (T.map Prod.fst).Nodup) (a : t.map Prod.fst = t₀.map Prod.fst)
    (b : ∀ u ∈ t₀, u ∈ T) : (t.filter (· ∉ T)).getLast? = (lastDiff t t₀).map Prod.fst := by
  induction t generalizing t₀ with
  | nil => simp [lastDiff]
  | cons u t ih =>
    cases t₀ with
    | nil => simp at a
    | cons w t₀ =>
      simp only [List.map_cons, List.cons.injEq] at a
      have := ih a.2 fun u hu => b u (List.mem_cons_of_mem _ hu)
      have m : u ∈ T ↔ u = w := ⟨fun hu => List.inj_on_of_nodup_map hT hu (b w List.mem_cons_self) a.1,
        fun e => e ▸ b w List.mem_cons_self⟩
      rw [lastDiff, Option.map_or, ← this, List.filter_cons]
      by_cases e : u = w
      · rw [if_neg (by simpa using m.2 e), if_pos e]; simp only [Option.map_none, Option.or_none]
      · rw [if_pos (by simpa using mt m.1 e), if_neg e, List.getLast?_cons]
        generalize List.getLast? _ = o; cases o <;> rfl
theorem implied_fst (c x p) : (implied (mark g) join h c x p).1 = implied (M := Id) g join h c x p :=
  (Sim.value _).bind (p := mark g _ _) rfl fun _ => (Sim.value _).climb (fun _ _ _ _ => rfl) ..
theorem path_length (c) : (path (M := Id) g join h v c).length = h := siblingsI_length ..
theorem leaf_eq (c : Fin (2 ^ h)) : leaf (M := Id) g h v c = g (addr h 0 c) (v c) := by simp [leaf]
theorem implied_path (c : Fin (2 ^ h)) :
    implied (M := Id) g join h c (v c) (path (M := Id) g join h v c) = root (M := Id) g join h v := by
  have := climbI_siblings (par (M := Id) g join h) (leaf (M := Id) g h v) c.2
  rwa [leaf_eq] at this
/-- An accepted proof is the registrar's own, or its last point outside the registrar's is a second preimage. -/
theorem stray_spec (hh : h ≤ 31) (c : Fin (2 ^ h)) {x p} (hp : p.length = h)
    (hr : implied (M := Id) g join h c x p = root (M := Id) g join h v) :
    let s := lastOut (points g join h v) (implied (mark g) join h c x p).2
    (s = none ∧ x = v c ∧ p = path (M := Id) g join h v c) ∨ ∃ u x', s = some u ∧ u ∈ (implied (mark g) join h c x p).2 ∧
      (u.1, x') ∈ points g join h v ∧ u.2 ≠ x' ∧ g u.1 u.2 = g u.1 x' := by
  have e := hp.trans (path_length g join h v c).symm
  have m : Meet (fun u : Addr × In => g u.1 u.2) (implied (mark g) join h c x p)
      (implied (mark g) join h c (v c) (path (M := Id) g join h v c)) _ := Meet.bind (Meet.noted _ _)
    (Meet.climb (pt := fun l i a b => (addr h (l + 1) i, join (a, b))) (fun _ _ _ _ _ _ e => by simpa using e) _ _ _ _ e)
  have a : (implied (mark g) join h c x p).2.map Prod.fst =
      (implied (mark g) join h c (v c) (path (M := Id) g join h v c)).2.map Prod.fst := by
    simpa [implied] using climb_addr g join h _ _ _ _ e
  have b : ∀ u ∈ (implied (mark g) join h c (v c) (path (M := Id) g join h v c)).2, u ∈ points g join h v := fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · simpa [inp] using mem_points g join h v (l := 0) (Nat.zero_le _) c.2
    · refine climb_points g join h v h 0 c (by simp) c.2 u ?_
      simp only [path, siblingsI_eq, Nat.zero_add, val, nodeI_zero, leaf_eq] at hu ⊢
      exact hu
  intro s
  have hs : s = _ := last_stray (nodup_points g join h v hh) a b
  rcases m.2 (by rw [implied_fst, implied_fst, hr, implied_path]) with ⟨w, k, n, q⟩ | ⟨k, n⟩
  · have z := (lastDiff_mem k).2
    have f : w.1.1 = w.2.1 := by
      have : (w.1.1, w.2.1) ∈ _ := List.zip_map ▸ List.mem_map_of_mem (f := Prod.map Prod.fst Prod.fst) z
      rw [a, List.zip_eq_zipWith, List.zipWith_self, List.mem_map] at this
      obtain ⟨_, -, t⟩ := this
      exact (Prod.mk.inj t).1.symm.trans (Prod.mk.inj t).2
    refine .inr ⟨w.1, w.2.2, by rw [hs, k]; rfl, (List.of_mem_zip z).1, f ▸ b _ (List.of_mem_zip z).2,
      fun t => n (Prod.ext f t), q.trans (by rw [f])⟩
  · exact .inl ⟨by rw [hs, k]; rfl, by simpa using n⟩
end Vrf.Hash.Audit
