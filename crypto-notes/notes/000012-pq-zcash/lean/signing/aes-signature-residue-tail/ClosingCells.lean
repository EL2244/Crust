import FaultMachine
/-! The closing cells in schedule order with reruns, no search exhausted. In EVERY stage one secret lane may write
anything. The memory before Out is the same as without faults, and Out sends. Bytes only, no time. -/
namespace Fault
open Tm Function
variable (ST n : ℕ) (par : ℕ → Bool)
/-- none: no fault; (false, v): lane A writes v; (true, v): lane B writes v. -/
abbrev Flt := Option (Bool × Option Tm)
def stT (i : ℕ) (m : St) : Flt → St
  | none => rerT ST n par i (act ST n par (act ST n par m (.TA i)) (.TB i))
  | some (false, v) => rerT ST n par i (act ST n par { m with Ts := update m.Ts i (update (m.Ts i) false v) } (.TB i))
  | some (true, v) => rerT ST n par i { act ST n par m (.TA i) with B := update m.B i v }
def stM (m : St) : Flt → St
  | none => rerM ST n par (act ST n par (act ST n par m (.MA false)) (.MB false))
  | some (false, v) => rerM ST n par (act ST n par { m with Ms := update m.Ms false v } (.MB false))
  | some (true, v) => rerM ST n par { act ST n par m (.MA false) with BM := v }
noncomputable def stO (m : St) : Option (Option Tm) → St
  | none => rerO ST n par (act ST n par m .O)
  | some v => rerO ST n par { m with BO := v }
def tree (f : ℕ → Flt) (m : St) : ℕ → St
  | 0 => m
  | i + 1 => stT ST n par i (tree f m i) (f i)
noncomputable def sched (f : ℕ → Flt) (fM : Flt) (fO : Option (Option Tm)) (m : St) : St :=
  stO ST n par (run (ST := ST) (n := n) (par := par) (stM ST n par
    (run (ST := ST) (n := n) (par := par) (tree ST n par f m (n + 1)) [.G false false, .G true false]) fM)
    [.J false false, .J true false]) fO
variable {ST n par} {m : St} {t : Tm}

lemma rerT_form (i g b) : ∃ g' b', rerT ST n par i { m with Ts := update m.Ts i g, B := update m.B i b } =
    { m with Ts := update m.Ts i g', B := update m.B i b' } := by
  unfold rerT; simp only []
  split_ifs <;> simp only [run, List.foldl, act, update_idem] <;> exact ⟨_, _, rfl⟩
lemma stT_eq {p} (i) (e1 : tp par m = some t) (e2 : prev m i = some p) (f) : stT ST n par i m f =
    { m with Ts := update m.Ts i fun _ => some (T p (nd i t)), B := update m.B i (some (nd i t)) } := by
  have h : (∀ b, (stT ST n par i m f).Ts i b = some (T p (nd i t))) ∧ (stT ST n par i m f).B i = some (nd i t) := by
    rcases f with _ | ⟨_ | _, v⟩
    exacts [lane_T i e1 e2 _ _ (.inr rfl), lane_T i e1 e2 v _ (.inl rfl), lane_T i e1 e2 v _ (.inr rfl)]
  obtain ⟨g, b, e⟩ : ∃ g b, stT ST n par i m f = { m with Ts := update m.Ts i g, B := update m.B i b } := by
    rcases f with _ | ⟨_ | _, v⟩ <;> exact rerT_form i _ _
  rw [e] at h ⊢
  simp only [update_self] at h
  rw [funext h.1, h.2]
lemma tT_ne (i) : tT t (i + 1) ≠ ex := by simp [tT]
lemma tree_eq (e1 : tp par m = some t) (f) : ∀ k, tree ST n par f m k =
    { m with Ts := fun i => if i < k then fun _ => some (tT t (i + 1)) else m.Ts i,
             B := fun i => if i < k then some (nd i t) else m.B i }
  | 0 => by simp [tree]
  | k + 1 => by
    rw [tree, tree_eq e1 f k, stT_eq (t := t) (p := tT t k) k (by exact e1) (by cases k <;> simp [prev, sel, tT])]
    congr 1 <;> funext i <;> by_cases e : i = k <;> simp [e, update_apply, tT, Nat.le_iff_lt_or_eq]
lemma rerM_form (g b) : ∃ g' b', rerM ST n par { m with Ms := g, BM := b } = { m with Ms := g', BM := b' } := by
  unfold rerM; simp only []
  split_ifs <;> simp only [run, List.foldl, act] <;> exact ⟨_, _, rfl⟩
lemma stM_eq {g} (e1 : tp par m = some t) (e2 : sel m.Gs = some g) (f) : stM ST n par m f =
    { m with Ms := fun _ => some (M g (ms t g)), BM := some (ms t g) } := by
  have h : (∀ b, (stM ST n par m f).Ms b = some (M g (ms t g))) ∧ (stM ST n par m f).BM = some (ms t g) := by
    rcases f with _ | ⟨_ | _, v⟩
    exacts [lane_M e1 e2 (act ST n par (act ST n par m (.MA false)) (.MB false)).BM _ (.inr rfl), lane_M e1 e2 v _ (.inl rfl), lane_M e1 e2 v _ (.inr rfl)]
  obtain ⟨a, b, e⟩ : ∃ a b, stM ST n par m f = { m with Ms := a, BM := b } := by
    rcases f with _ | ⟨_ | _, v⟩ <;> exact rerM_form _ _
  rw [e] at h ⊢
  obtain ⟨h1, h2⟩ := h
  obtain rfl : a = fun _ => some (M g (ms t g)) := funext h1
  obtain rfl : b = some (ms t g) := h2
  rfl
lemma chB_BO (v) : ∀ i, chB { m with BO := v } i = chB m i
  | 0 => rfl
  | i + 1 => by simp only [chB, chB_BO v i]
lemma stO_eq {j} (e1 : tp par m = some t) (e2 : sel m.Js = some j) (e3 : prev m (n + 1) = some (tT t (n + 1)))
    (e4 : chB m (n + 1) = some (tT t (n + 1))) (f) : stO ST n par m f = { m with BO := some (op j t (tT t (n + 1)) nil) } := by
  have k : ∀ v, rerO ST n par { m with BO := v } = { m with BO := some (op j t (tT t (n + 1)) nil) } := fun v => by
    rw [← stage_O (ST := ST) (m := { m with BO := v }) e1 e2 e3 ((chB_BO v _).trans e4)]
    unfold rerO; split_ifs <;> rfl
  cases f <;> exact k _
lemma chB_true {m : St} (h : ∀ i ≤ n, m.B i = some (nd i t)) : ∀ k ≤ n + 1, chB m k = some (tT t k)
  | 0, _ => rfl
  | k + 1, hk => by simp [chB, chB_true h k (by omega), h k (by omega), tT]

theorem sched_eq (e1 : tp par m = some t) (f fM fO) : sched ST n par f fM fO m =
    { m with Ts := fun i => if i < n + 1 then fun _ => some (tT t (i + 1)) else m.Ts i,
             B := fun i => if i < n + 1 then some (nd i t) else m.B i,
             Gs := fun _ => some (tG n t), Ms := fun _ => some (tM n t), BM := some (ms t (tG n t)),
             Js := fun _ => some (J (tM n t)), BO := some (tO n t) } := by
  obtain ⟨x, e0⟩ := tp_ok e1
  have u : ∀ (s : Bool → Option Tm) v, update (update s false v) true v = fun _ => v := fun s v => by
    funext b; cases b <;> simp
  have g : ∀ m : St, ok par m = some x → ∀ r, prev m (n + 1) = some r →
      run (ST := ST) (n := n) (par := par) m [.G false false, .G true false] = { m with Gs := fun _ => some (G r) } := by
    intro m o r p
    have o' : ∀ s, ok par { m with Gs := s } = some x := fun _ => o
    have p' : ∀ s, prev { m with Gs := s } (n + 1) = some r := fun _ => p
    simp [run, act, o, p, o', p', u]
  have j : ∀ m : St, ok par m = some x → ∀ r, sel m.Ms = some r →
      run (ST := ST) (n := n) (par := par) m [.J false false, .J true false] = { m with Js := fun _ => some (J r) } := by
    intro m o r p
    have o' : ∀ s, ok par { m with Js := s } = some x := fun _ => o
    simp [run, act, o, p, o', u]
  rw [sched, tree_eq e1, g _ (by exact e0) (tT t (n + 1)) (by simp [prev, sel, tT]),
    stM_eq (t := t) (g := tG n t) (by exact e1) (by simp [sel, tG]), j _ (by exact e0) (tM n t) (by simp [sel, tM]),
    stO_eq (t := t) (j := J (tM n t)) (by exact e1) (by simp [sel]) (by simp [prev, sel, tT])
      (chB_true (fun i hi => if_pos (by omega)) _ le_rfl)]
  rfl
/-- No lane fault shows in the memory that Out reads, and Out sends the true signature. -/
theorem lanes_hidden {x} (fl : m.flag) (e0 : ok par m = some x) (e1 : tp par m = some t) (f fM fO) :
    sched ST n par f fM fO m = sched ST n par (fun _ => none) none none m ∧
    Sends n par (sched ST n par f fM fO m) x (ms t (tG n t)) (tO n t) := by
  rw [sched_eq e1, sched_eq e1]
  exact ⟨rfl, fl, e0, rfl, rfl, ⟨tG n t, by simp [sel, tG], by simp [sel, tM]⟩, J (tM n t), t, tT t n, by simp [sel],
    by simp [prev, sel, tT], rfl⟩
end Fault
#print axioms Fault.lanes_hidden
