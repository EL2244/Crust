import Ledger.NoStopCondition
import Ledger.DistinctPairs
import Ledger.PlaySizeBounds
/-! The counters of the bound hold with the written size of a play. -/
namespace PrunedLedger
open Hide KeyedHops Classical
mutual
def wz : T → Nat | .w _ => 0 | .atom i => i + 3 | .h _ a => wzs a + 3
def wzs : List T → Nat | [] => 0 | x :: a => wz x + wzs a + 1
end
def Fit (m : Nat) (x : T) : Prop := Nat.ble (wz x) m = true
/-- at most c steps on a run, each on terms of size at most m -/
def Short (m : Nat) : Play Tag → Nat → Prop
  | .ret _, _ => True
  | _, 0 => False
  | .ask t a k, c + 1 => Fit m (.h t (a.map .w)) ∧ ∀ v, Short m (k v) c
  | .shw x k, c + 1 | .dec x k, c + 1 => Fit m x ∧ ∀ v, Short m (k v) c
  | .test x y k, c + 1 => Fit m x ∧ Fit m y ∧ Short m (k true) c ∧ Short m (k false) c
mutual
theorem sz_le : ∀ x : T, x.sz ≤ wz x ∧ (subs x).length ≤ wz x ∧ ∀ i, .atom i ∈ subs x → i ≤ wz x
  | .w _ => by simp [Tm.sz, subs]
  | .atom i => by simp [Tm.sz, subs, wz]
  | .h t a => by
    have := szs_le a
    refine ⟨by simp only [Tm.sz, wz]; omega, by simp only [subs, wz, List.length_cons]; omega, fun i h => ?_⟩
    have := this.2.2 i (by simpa [subs] using h); simp only [wz]; omega
theorem szs_le : ∀ a : List T, Tm.szs a ≤ wzs a ∧ (subss a).length ≤ wzs a ∧ ∀ i, .atom i ∈ subss a → i ≤ wzs a
  | [] => by simp [Tm.szs, subss]
  | x :: a => by
    have h1 := sz_le x; have h2 := szs_le a
    refine ⟨by simp only [Tm.szs, wzs]; omega, by simp only [subss, wzs, List.length_append]; omega, fun i h => ?_⟩
    simp only [wzs]
    rcases List.mem_append.1 h with h | h
    · have := h1.2.2 i h; omega
    · have := h2.2.2 i h; omega
end
variable {m M : Nat} {H : Hash Nat}
theorem Fit.le {x} (h : Fit m x) : wz x ≤ m := Nat.le_of_ble_eq_true h
theorem Fit.len {t} {a : List Nat} (h : Fit m (.h t (a.map .w))) : a.length ≤ m := by
  have : ∀ a : List Nat, wzs (a.map .w) = a.length := fun a => by induction a <;> simp_all [wzs, wz]
  have h := h.le; rw [wz, this] at h; omega
theorem Short.small : ∀ (p : Play Tag) c d, Short m p c → c * (2 * m + 2) ≤ d → Small p d
  | .ret _, _, _, _, _ => trivial
  | .ask _ a k, c + 1, d, h, l => by
    have := h.1.len; rw [Nat.succ_mul] at l; exact ⟨by omega, fun v => Short.small _ c _ (h.2 v) (by omega)⟩
  | .shw x k, c + 1, d, h, l | .dec x k, c + 1, d, h, l => by
    have := h.1.le; have := (sz_le x).1; rw [Nat.succ_mul] at l
    exact ⟨by omega, fun v => Short.small _ c _ (h.2 v) (by omega)⟩
  | .test x y k, c + 1, d, h, l => by
    have := h.1.le; have := h.2.1.le; have := (sz_le x).1; have := (sz_le y).1; rw [Nat.succ_mul] at l
    exact ⟨by omega, fun v => Short.small _ c _ (by cases v; exacts [h.2.2.2, h.2.2.1]) (by omega)⟩
/-- depth at most d, terms at most m, seen sets at most M -/
def T1.Sm (m M : Nat) : T1 → Nat → Prop
  | .val x s k, d => 0 < d ∧ wz x ≤ m ∧ s.card ≤ M ∧ ∀ v, (k v).Sm m M (d - 1)
  | .neq x y k, d => 0 < d ∧ wz x ≤ m ∧ wz y ≤ m ∧ k.Sm m M (d - 1) | _, _ => True
theorem T1.Sm.mono : ∀ {t : T1} {d e}, t.Sm m M d → d ≤ e → t.Sm m M e
  | .val .., _, _, h, l => ⟨by have := h.1; omega, h.2.1, h.2.2.1, fun v => (h.2.2.2 v).mono (by omega)⟩
  | .neq .., _, _, h, l => ⟨by have := h.1; omega, h.2.1, h.2.2.1, h.2.2.2.mono (by omega)⟩
  | .ret _, _, _, _, _ | .pre _, _, _, _, _ | .stop, _, _, _, _ => trivial
theorem T1.Sm.once : ∀ {t : T1} {d} C, t.Sm m M d → (t.once C).Sm m M d
  | .val .., _, C, h => ⟨h.1, h.2.1, h.2.2.1, fun v => (h.2.2.2 v).once C⟩
  | .neq .., _, C, h => by
    simp only [T1.once]; split
    exacts [(h.2.2.2.once C).mono (by omega), ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.once _⟩]
  | .ret _, _, _, _ | .pre _, _, _, _ | .stop, _, _, _ => trivial
variable {d : Nat}
theorem sm_look {σ : St Tag} {p k} (h : ∀ v σ', σ'.μ ≤ σ.μ + 2 → (k v σ').Sm m M d) : (look1 H σ p k).Sm m M d := by
  unfold look1; split; trivial
  exact h _ _ (by have := Finset.card_insert_le (ans H σ p) σ.seen; simp only [St.μ, St.got]; split <;> omega)
theorem sm_node {σ : St Tag} {c : K Tag Ref} {k} (h : ∀ r σ', σ'.μ ≤ σ.μ + c.args.length + 3 → (k r σ').Sm m M d) :
    (node1 H c σ k).Sm m M d := by
  have := μ_see σ (c.args.filterMap Ref.word); have := List.length_filterMap_le Ref.word c.args
  unfold node1
  generalize σ.see (c.args.filterMap Ref.word) = ρ at *
  dsimp only; split
  · exact sm_look fun v σ' g => h _ _ (by omega)
  · split
    · exact h _ _ (by omega)
    · exact h _ _ (by simp only [St.μ, List.length_cons] at *; omega)
mutual
theorem sm_ev : ∀ (x : T) {σ : St Tag} {k}, (∀ r σ', σ'.μ ≤ σ.μ + x.sz → (k r σ').Sm m M d) → (ev1 H x σ k).Sm m M d
  | .w _, _, _, h => h _ _ le_rfl
  | .atom i, _, _, h => sm_node (H := H) (c := .atom i) h
  | .h t a, σ, k, h => by
    simp only [ev1, Tm.sz] at *
    exact sm_evs a fun rs σ' g => sm_node (c := .call t rs) fun r σ2 g2 => h _ _ (by simp only [K.args] at g2; omega)
theorem sm_evs : ∀ (a : List T) {σ : St Tag} {k},
    (∀ rs σ', σ'.μ + rs.length ≤ σ.μ + Tm.szs a → (k rs σ').Sm m M d) → (evs1 H a σ k).Sm m M d
  | [], _, _, h => h _ _ le_rfl
  | x :: a, σ, k, h => by
    simp only [evs1, Tm.szs] at *
    exact sm_ev x fun r σ' g => sm_evs a fun rs σ2 g2 => h _ _ (by simp only [List.length_cons]; omega)
end
theorem sm_settle {k : St Tag → T1} : ∀ n (σ : St Tag), (∀ σ', σ'.μ ≤ σ.μ → (k σ').Sm m M d) → (settle1 H n σ k).Sm m M d
  | 0, _, h => by unfold settle1; split; exact h _ le_rfl; trivial
  | n + 1, σ, h => by
    unfold settle1
    cases hp : pick σ.tab with
    | none => dsimp only; split; exact h _ le_rfl; trivial
    | some x =>
      obtain ⟨p, r, l⟩ := x
      obtain ⟨l1, l2, c, e, rfl, _⟩ := pick_some _ hp
      have len : (l1 ++ l2).length + 1 = σ.tab.length := by rw [e]; simp; omega
      cases r <;> dsimp only <;> (try split) <;> first
        | trivial
        | exact sm_settle n _ fun σ' g => h _ (by simp only [St.μ] at *; omega)
        | exact sm_settle n _ fun σ' g => h _ (g.trans ((μ_put ..).trans (by simp only [St.μ] at *; omega)))
theorem wz_can (L x) : wz (can L x) ≤ wz x := by
  have : ∀ x, wz (sw L x) ≤ wz x := fun x => by unfold sw; split <;> simp [wz]
  unfold can; split
  · split
    · rename_i r p _ _; have := this r; have := ‹∀ x, _› p; simp only [wz, wzs]; omega
    · rfl
  · rfl
theorem sm_cmp {x y k} (a : wz x ≤ m) (b : wz y ≤ m) (h : k.Sm m M d) : (cmp1 x y k).Sm m M (d + 1) := by
  unfold cmp1; split_ifs
  exacts [h.mono (by omega), ⟨by omega, b, a, h⟩, ⟨by omega, a, b, h⟩]
theorem sm_ties {x D k e} (a : wz x ≤ m) (b : ∀ u ∈ D, wz u ≤ m) (l : D.length ≤ e)
    (h : ∀ D', (∀ u ∈ D', wz u ≤ m) → D'.length ≤ D.length + 1 → (k D').Sm m M d) : (ties1 x D k).Sm m M (d + e) := by
  unfold ties1; split
  · rename_i u q
    have w : wz u ≤ m := by unfold watch at q; split at q <;> cases q <;> simp only [wz, wzs] at a <;> omega
    split
    · exact (h D b (by omega)).mono (by omega)
    · have : ∀ l : List T, (∀ u ∈ l, wz u ≤ m) → (l.foldr (cmp1 u) (k (u :: D))).Sm m M (d + l.length) := fun l => by
        induction l with
        | nil => exact fun _ => h _ (List.forall_mem_cons.2 ⟨w, b⟩) le_rfl
        | cons y l ih => exact fun g => sm_cmp w (g y (.head _)) (ih fun u a => g u (.tail _ a))
      exact (this D b).mono (by omega)
  · exact (h D b (by omega)).mono (by omega)
theorem sm_play {e} : ∀ (p : Play Tag) c (σ : St Tag) L D, Short m p c → σ.μ + c * (2 * m + 2) ≤ M →
    (∀ u ∈ D, wz u ≤ m) → D.length + 2 * c ≤ e → (gameOne H p σ L D).Sm m M (c * (2 * e + 1))
  | .ret _, _, _, _, _, _, _, _, _ => trivial
  | .ask _ a k, c + 1, σ, L, D, h, l, b, q => by
    have := h.1.len; have := μ_see σ a; rw [Nat.succ_mul] at l ⊢
    exact sm_look fun v σ' g => (sm_play _ c _ _ _ (h.2 v) (by omega) b (by omega)).mono (Nat.le_add_right ..)
  | .shw x k, c + 1, σ, L, D, h, l, b, q | .dec x k, c + 1, σ, L, D, h, l, b, q => by
    have := h.1.le; have := (sz_le x).1; have := wz_can L x; rw [Nat.succ_mul] at l ⊢
    rw [gameOne]
    refine sm_ev x fun r σ' g => ?_
    cases r with
    | w v => exact (sm_play _ c _ _ _ (h.2 v) (by omega) b (by omega)).mono (Nat.le_add_right ..)
    | s i =>
      refine T1.Sm.mono (sm_ties (d := c * (2 * e + 1) + 1) (e := e) (by omega) b (by omega) fun D' b' l' => ?_) (by omega)
      refine ⟨by omega, by omega, by simp only [St.μ] at *; omega, fun v => sm_settle _ _ fun σ2 g2 => ?_⟩
      have : St.μ _ ≤ σ'.μ + 1 := μ_put { σ' with drawn := v :: σ'.drawn } i v
      exact sm_play _ c _ _ _ (h.2 v) (by omega) b' (by omega)
  | .test x y k, c + 1, σ, L, D, h, l, b, q => by
    have := h.1.le; have := h.2.1.le; have := (sz_le x).1; have := (sz_le y).1; rw [Nat.succ_mul] at l ⊢
    have rp : ∀ x r, wz (rep L x r) ≤ wz x := fun x r => by cases r; exacts [Nat.zero_le _, wz_can ..]
    have s : ∀ v, Short m (k v) c := fun v => by cases v; exacts [h.2.2.2, h.2.2.1]
    rw [gameOne]
    refine sm_ev x fun r σ' g => sm_ev y fun r' σ2 g2 => ?_
    have := μ_see σ2 ([r, r'].filterMap Ref.word); have := List.length_filterMap_le Ref.word [r, r']
    simp only [List.length_cons, List.length_nil] at this
    have := rp x r; have := rp y r'
    dsimp only; split
    · exact (sm_play _ c _ _ _ (s _) (by omega) b (by omega)).mono (Nat.le_add_right ..)
    · exact (sm_ties (e := e) (by omega) b (by omega) fun D1 b1 l1 => sm_ties (e := e) (by omega) b1 (by omega)
        fun D2 b2 l2 => sm_cmp (by omega) (by omega) (sm_play (e := e) _ c _ _ _ (s _) (by omega) b2 (by omega))).mono
        (by omega)
variable {Z B : Nat}
theorem meet_le (X l : List T) : (meet X l).length ≤ X.length + l.length ∧ ∀ x ∈ meet X l, x ∈ X ∨ x ∈ l := by
  have s := (List.dedup_sublist (l.filter (· ∉ X))).trans List.filter_sublist
  exact ⟨by have := s.length_le; simp only [meet, List.length_append]; omega,
    fun x h => (List.mem_append.1 h).imp_right (s.subset ·)⟩
def Room (m B d : Nat) (X : List T) : Prop := X.length + (d + 1) * (2 * m + 2) ≤ B ∧ ∀ i, .atom i ∈ X → i ≤ 2 * m + 2
theorem Room.step {X l} (r : Room m B d X) (h : 0 < d) (a : l.length ≤ 2 * m + 2) (b : ∀ i, .atom i ∈ l → i ≤ 2 * m + 2) :
    Room m B (d - 1) (meet X l) := by
  have q := r.1; have := (meet_le X l).1
  refine ⟨?_, fun i g => ((meet_le X l).2 _ g).elim (r.2 i) (b i)⟩
  rw [show d - 1 + 1 = d by omega]; rw [Nat.succ_mul] at q; omega
theorem Room.one {X x} (r : Room m B d X) (h : 0 < d) (a : wz x ≤ m) : Room m B (d - 1) (meet X (subs x)) :=
  r.step h (by have := (sz_le x).2.1; omega) fun i g => by have := (sz_le x).2.2 i g; omega
theorem Room.two {X x y} (r : Room m B d X) (h : 0 < d) (a : wz x ≤ m) (b : wz y ≤ m) :
    Room m B (d - 1) (meet X (subss [x, y])) :=
  r.step h (by have := (szs_le [x, y]).2.1; simp only [wzs] at this; omega)
    fun i g => by have := (szs_le [x, y]).2.2 i g; simp only [wzs] at this; omega
theorem Room.le {X} (r : Room m B d X) : X.length ≤ B ∧ 2 * m + 2 ≤ B := by
  have := r.1; rw [Nat.succ_mul] at this; omega
theorem Room.fits {X} (r : Room m B d X) (z : B ≤ Z) : Fits Z X :=
  ⟨r.le.1.trans z, fun i g => by have := r.2 i g; have := r.le.2; omega⟩
theorem T1.Sm.cap (z : B ≤ Z) : ∀ {t : T1} {d X}, t.Sm m M d → Room m B d X → t.Cap Z X
  | .val .., _, _, h, r => ⟨(r.one h.1 h.2.1).fits z, fun v _ => (h.2.2.2 v).cap z (r.one h.1 h.2.1)⟩
  | .neq .., _, _, h, r => ⟨(r.two h.1 h.2.1 h.2.2.1).fits z, h.2.2.2.cap z (r.two h.1 h.2.1 h.2.2.1)⟩
  | .ret _, _, _, _, _ | .pre _, _, _, _, _ | .stop, _, _, _, _ => trivial
theorem T1.Sm.count (K) : ∀ {t : T1} {d X Q z n}, t.Sm m M d → d ≤ Q → d ≤ z → d * (M + 1) ≤ n →
    (t.named Z X).Count K Q z n
  | .val .., d + 1, _, _, _, _, h, a, b, c => by
    simp only [T1.named]; split; swap; trivial
    have := h.2.2.1; rw [Nat.succ_mul] at c
    exact ⟨by omega, by omega, fun v _ => T1.Sm.count K (d := d) (h.2.2.2 v) (by omega) (by omega) (by omega)⟩
  | .neq .., d + 1, _, _, _, _, h, a, b, c => by
    simp only [T1.named]; split; swap; trivial
    rw [Nat.succ_mul] at c
    refine ⟨by omega, ?_⟩; split
    exacts [⟨by omega, T1.Sm.count K (d := d) h.2.2.2 (by omega) (by omega) (by omega)⟩,
      T1.Sm.count K (d := d) h.2.2.2 (by omega) (by omega) (by omega)]
  | .val .., 0, _, _, _, _, h, _, _, _ | .neq .., 0, _, _, _, _, h, _, _, _ => absurd h.1 (by omega)
  | .ret _, _, _, _, _, _, _, _, _, _ | .pre _, _, _, _, _, _, _, _, _, _ | .stop, _, _, _, _, _, _, _, _, _ => trivial
/-- x is not K and never calls it -/
def Idle (H : Hash Nat) (S : List (Nm Z)) (K : Nm Z) (x : KT Tag (Nm Z)) : Prop :=
  x.name ≠ some K ∧ ∀ f, (∀ v, (f v).NoUse) → (x.q H keyPos S K f).NoUse
variable {S : List (Nm Z)} {K : Nm Z}
theorem idle_qs : ∀ (l : List (KT Tag (Nm Z))) f, (∀ x ∈ l, Idle H S K x) → (∀ v, (f v).NoUse) →
    (KT.qs H keyPos S K l f).NoUse
  | [], _, _, h => h _
  | x :: l, _, a, h => (a x (.head _)).2 _ fun _ => idle_qs l _ (fun y m => a y (.tail _ m)) fun _ => h _
mutual
theorem idle_ann {X} (k : B < K.2) (l : X.length ≤ B) : ∀ x : T, wz x ≤ B → Idle H S K (ann Z X x)
  | .w _, _ => ⟨nofun, fun _ h => h _⟩
  | .atom i, w => ⟨fun e => by
      cases e; simp only [wz] at w
      have : (i / 2) % (Z + 1) ≤ i / 2 := Nat.mod_le ..
      have : B < (i / 2) % (Z + 1) := k
      omega, fun _ h => h⟩
  | .h t a, w => by
    have ia := idle_anns k l a (by simp only [wz] at w; omega)
    rw [ann]; split
    · rename_i key _ e
      have ik := ia key (List.mem_of_getElem? e)
      refine ⟨fun e => ?_, fun f h => ?_⟩
      · cases e
        exact absurd (((Nat.mod_le ..).trans List.idxOf_le_length).trans ((List.length_filter_le ..).trans l)) (Nat.not_le.2 k)
      · rw [KT.q]; split; exact h
        rw [if_neg ik.1]
        exact ik.2 _ fun _ => idle_qs _ _ (fun y m => ia y (List.mem_of_mem_eraseIdx m)) fun _ => h _
    · exact ⟨nofun, fun f h => by rw [KT.q]; exact idle_qs _ _ ia fun _ => h _⟩
theorem idle_anns {X} (k : B < K.2) (l : X.length ≤ B) : ∀ a : List T, wzs a ≤ B → ∀ y ∈ anns Z X a, Idle H S K y
  | [], _ => nofun
  | x :: a, w => by
    simp only [wzs] at w; rw [anns]
    exact List.forall_mem_cons.2 ⟨idle_ann k l x (by omega), idle_anns k l a (by omega)⟩
end
theorem T1.Sm.idle (k : B < K.2) {b} : ∀ {t : T1} {d X}, t.Sm m M d → Room m B d X →
    (((t.named Z X).pg b).q H keyPos S K).NoUse
  | .val x .., _, _, h, r => by
    have r := r.one h.1 h.2.1
    simp only [T1.named]; split; swap; trivial
    refine (idle_ann k r.le.1 x (by have := r.le.2; have := h.2.1; omega)).2 _ fun v => ?_
    dsimp only; split; trivial
    exact (h.2.2.2 v).idle k r
  | .neq x y _, _, _, h, r => by
    have r := r.two h.1 h.2.1 h.2.2.1
    have a := idle_ann (H := H) (S := S) k r.le.1 x (by have := r.le.2; have := h.2.1; omega)
    have c := idle_ann (H := H) (S := S) k r.le.1 y (by have := r.le.2; have := h.2.2.1; omega)
    simp only [T1.named]; split; swap; trivial
    simp only [G1.pg, Pg.q, if_neg a.1, if_neg c.1]
    refine a.2 _ fun u => c.2 _ fun v => ?_
    split; trivial
    exact h.2.2.2.idle k r
  | .ret _, _, _, _, _ | .pre _, _, _, _, _ | .stop, _, _, _, _ => trivial
theorem keys_low : (keyList Z).countP (fun K => K.2.1 ≤ B) ≤ 12 * (B + 1) := by
  have a : (List.finRange (Z + 1)).countP (fun i => i.1 ≤ B) ≤ B + 1 := by
    rw [List.countP_eq_length_filter, ← List.length_map Fin.val, ← List.length_range (n := B + 1)]
    exact (List.subperm_of_subset (((List.nodup_finRange _).filter _).map Fin.val_injective) fun x m => by
      obtain ⟨i, g, rfl⟩ := List.mem_map.1 m
      simpa [Nat.lt_succ_iff] using (List.mem_filter.1 g).2).length_le
  have : ∀ l : List Nat, (l.flatMap fun j => (List.finRange (Z + 1)).map fun i => ((Fin.ofNat _ j, i) : Nm Z)).countP
      (fun K => K.2.1 ≤ B) ≤ l.length * (B + 1) := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.flatMap_cons, List.countP_append, List.countP_map, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih a
  rw [keyList, List.countP_reverse]; exact this _
/-- the counters for runs of c steps on terms of size m -/
def cQ (c : Nat) : Nat := c * (2 * (2 * c) + 1)
def cB (m c : Nat) : Nat := (cQ c + 1) * (2 * m + 2)
def cZ (m c : Nat) : Nat := 12 * (cB m c + 1)
theorem counters {p c} (h : Short m p c) : let t := gameOne H p .init [] []; let Z := cZ m c
    t.Cap Z [] ∧ (∀ K, ((t.once []).named Z []).Count K (cQ c) Z (2 * cQ c * Z)) ∧
    ∀ b S (K : Nm Z), cB m c < K.2 → ((((t.once []).named Z []).pg b).q H keyPos S K).NoUse := by
  have s : T1.Sm m (1 + c * (2 * m + 2)) _ (cQ c) :=
    sm_play (H := H) (e := 2 * c) p c .init [] [] h (by simp [St.μ, St.init]) nofun (by simp)
  have r : Room m (cB m c) (cQ c) [] := ⟨by simp [cB], nofun⟩
  have a : c ≤ cQ c := Nat.le_mul_of_pos_right _ (by omega)
  have b : c * (2 * m + 2) ≤ cB m c := Nat.mul_le_mul_right _ (by omega)
  have e : cQ c + 1 ≤ cB m c := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨s.cap (by unfold cZ; omega) r, fun K => (s.once []).count K le_rfl (show cQ c ≤ cZ m c by unfold cZ; omega) ?_,
    fun _ _ K k => (s.once []).idle k r⟩
  rw [Nat.mul_comm 2 (cQ c), Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (show _ ≤ 2 * cZ m c by unfold cZ; omega)
end PrunedLedger
