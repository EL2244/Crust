import Vrf.Hash.Audit.Proof.Registrar
import Common.Tools.OracleTable
/-! Walking down from a root through a partial table, and runs on a random oracle that is drawn as it is read. -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function
open scoped ENNReal
variable {X Y P In N α : Type}

section Walk
variable (join : N × N ↪ In) (h : ℕ) (τ : Addr → In → Option N) (r : N)
/-- The table leads from the root r down to the value n at level l and index i. -/
inductive Aim : ℕ → ℕ → N → Prop
  | top : Aim h 0 r
  | left {l i n u v} : Aim (l + 1) i n → τ (addr h (l + 1) i) (join (u, v)) = some n → Aim l (2 * i) u
  | right {l i n u v} : Aim (l + 1) i n → τ (addr h (l + 1) i) (join (u, v)) = some n → Aim l (2 * i + 1) v
/-- Two inputs give the value that the walk asks at one address. -/
def Split : Prop := ∃ l i x x' n, x ≠ x' ∧ Aim join h τ r l i n ∧ τ (addr h l i) x = some n ∧ τ (addr h l i) x' = some n
variable {join h τ r}
theorem Aim.valid {l i n} (a : Aim join h τ r l i n) : l ≤ h ∧ i < 2 ^ (h - l) := by
  induction a with
  | top => simp
  | @left l _ _ _ _ _ _ ih | @right l _ _ _ _ _ _ ih =>
    have : 2 ^ (h - l) = 2 * 2 ^ (h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    omega
theorem Aim.inv {l i n} (a : Aim join h τ r l i n) : (l = h ∧ n = r) ∨ ∃ m u v, Aim join h τ r (l + 1) (i / 2) m ∧
    τ (addr h (l + 1) (i / 2)) (join (u, v)) = some m ∧ n = if i % 2 = 0 then u else v := by
  cases a with
  | top => exact .inl ⟨rfl, rfl⟩
  | @left _ i m _ v a t => exact .inr ⟨m, n, v, by rwa [show 2 * i / 2 = i by omega], by rwa [show 2 * i / 2 = i by omega], by simp⟩
  | @right _ i m u _ a t =>
    exact .inr ⟨m, u, n, by rwa [show (2 * i + 1) / 2 = i by omega], by rwa [show (2 * i + 1) / 2 = i by omega], by simp⟩
theorem Aim.unique (s : ¬ Split join h τ r) {l i n n'} (a : Aim join h τ r l i n) (b : Aim join h τ r l i n') : n = n' := by
  obtain ⟨k, hk⟩ : ∃ k, h - l = k := ⟨_, rfl⟩
  induction k generalizing l i n n' with
  | zero =>
    rcases a.inv with ⟨-, rfl⟩ | ⟨_, _, _, c, -⟩
    · rcases b.inv with ⟨-, rfl⟩ | ⟨_, _, _, c, -⟩; exacts [rfl, by have := c.valid.1; omega]
    · have := c.valid.1; omega
  | succ k ih =>
    rcases a.inv with ⟨_, -⟩ | ⟨m, u, v, c, d, rfl⟩; · omega
    rcases b.inv with ⟨_, -⟩ | ⟨m', u', v', c', d', rfl⟩; · omega
    obtain rfl := ih c c' (by omega)
    have := join.injective (by_contra fun n => s ⟨_, _, _, _, _, n, c, d, d'⟩)
    cases this; rfl
/-- A new entry that misses the value asked at its address splits nothing. -/
theorem split_new {τ' : Addr → In → Option N} {t₀ n₀} (e : ∀ t x n, τ' t x = some n → τ t x = some n ∨ (t = t₀ ∧ n = n₀))
    (m : ¬ ∃ l i, addr h l i = t₀ ∧ Aim join h τ r l i n₀) (s : Split join h τ' r) : Split join h τ r := by
  have old {l i x n} (a : Aim join h τ r l i n) (t : τ' (addr h l i) x = some n) : τ (addr h l i) x = some n :=
    (e _ _ _ t).resolve_right fun ⟨c, d⟩ => m ⟨l, i, c, d ▸ a⟩
  have aim {l i n} (a : Aim join h τ' r l i n) : Aim join h τ r l i n := by
    induction a with
    | top => exact .top
    | left _ t ih => exact .left ih (old ih t)
    | right _ t ih => exact .right ih (old ih t)
  obtain ⟨l, i, x, x', n, d, a, t, t'⟩ := s
  exact ⟨l, i, x, x', n, d, aim a, old (aim a) t, old (aim a) t'⟩
theorem asked_unique (hh : h ≤ 31) (s : ¬ Split join h τ r) {t n n'} (a : ∃ l i, addr h l i = t ∧ Aim join h τ r l i n)
    (b : ∃ l i, addr h l i = t ∧ Aim join h τ r l i n') : n = n' := by
  obtain ⟨l, i, rfl, a⟩ := a
  obtain ⟨l', i', e, b⟩ := b
  obtain ⟨rfl, rfl⟩ := addr_inj hh b.valid.1 a.valid.1 b.valid.2 a.valid.2 e
  exact a.unique s b
variable (join h τ r) in
/-- An accepted proof whose points the table holds. -/
def Opens (g : Addr → In → N) (c : ℕ) (w : In × List N) : Prop := w.2.length = h ∧ implied (M := Id) g join h c w.1 w.2 = r ∧
  ∀ u ∈ (implied (mark g) join h c w.1 w.2).2, τ u.1 u.2 = some (g u.1 u.2)
theorem climb_unique (s : ¬ Split join h τ r) {g : Addr → In → N} {l c y y'} {p p' : List N} (hl : l + p.length = h)
    (hp : p'.length = p.length) (hc : c < 2 ^ p.length) (a : (climb (par (mark g) join h) l c y p).1 = r)
    (a' : (climb (par (mark g) join h) l c y' p').1 = r) (b : ∀ u ∈ (climb (par (mark g) join h) l c y p).2, τ u.1 u.2 = some (g u.1 u.2))
    (b' : ∀ u ∈ (climb (par (mark g) join h) l c y' p').2, τ u.1 u.2 = some (g u.1 u.2)) :
    Aim join h τ r l c y ∧ y = y' ∧ p = p' := by
  induction p generalizing l c y y' p' with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hp
    obtain rfl : c = 0 := by simpa using hc
    obtain rfl : l = h := hl
    cases a; exact ⟨.top, a'.symm, rfl⟩
  | cons z p ih =>
    obtain ⟨z', p', rfl⟩ := List.exists_cons_of_length_eq_add_one hp
    simp only [climb, List.length_cons, pow_succ] at *
    by_cases k : c % 2 = 0 <;> simp only [k, if_true, if_false, par, Log.bind_fst, Log.bind_snd, noted_fst, noted_snd,
      List.singleton_append, List.forall_mem_cons] at a a' b b' <;>
    obtain ⟨u, v, rfl⟩ := ih (by omega) (by omega) (by omega) a a' b.2 b'.2 <;>
    have := join.injective (by_contra fun n => s ⟨_, _, _, _, _, n, u, b.1, v ▸ b'.1⟩) <;> cases this
    · exact ⟨by have := u.left b.1; rwa [show 2 * (c / 2) = c by omega] at this, rfl, rfl⟩
    · exact ⟨by have := u.right b.1; rwa [show 2 * (c / 2) + 1 = c by omega] at this, rfl, rfl⟩
theorem split_of_opens {g : Addr → In → N} {c : Fin (2 ^ h)} {w w'} (a : Opens join h τ r g c w) (b : Opens join h τ r g c w')
    (n : w ≠ w') : Split join h τ r := by_contra fun s => by
  obtain ⟨a₁, a₂, a₃⟩ := a
  obtain ⟨b₁, b₂, b₃⟩ := b
  rw [← implied_fst] at a₂ b₂
  simp only [implied, Log.bind_snd, noted_snd, List.singleton_append, List.forall_mem_cons] at a₃ b₃
  obtain ⟨u, v, t⟩ := climb_unique s (by omega) (by omega) (a₁ ▸ c.2) a₂ b₂ a₃.2 b₃.2
  exact s ⟨_, _, _, _, _, fun e => n (Prod.ext e t), u, a₃.1, b₃.1.trans (congrArg some v.symm)⟩
end Walk

/-! ## Runs on a table that grows -/
abbrev Tb (X Y : Type) := Tab fun _ : X => Y
def Le (T T' : Tb X Y) : Prop := ∀ x v, T x = some v → T' x = some v
def Agree (T : Tb X Y) (g : X → Y) : Prop := ∀ x v, T x = some v → g x = v
theorem agree_fill [Nonempty Y] (T : Tb X Y) : ∃ g, Agree T g :=
  ⟨fun x => (T x).getD (Nonempty.some inferInstance), fun x v h => by simp [h]⟩
variable (ν : X → PMF Y)
theorem ro_le {x T r} (hr : r ∈ (ro (V := fun _ => Y) ν x T).support) : Le T r.2 := fun y v h => by
  obtain ⟨a, b⟩ := mem_ro ν hr
  by_cases c : y = x
  · subst c; rw [a, update_self, b v h]
  · rwa [a, update_of_ne c]
theorem run_le (p : Prog X (fun _ => Y) α) {T r} (hr : r ∈ (lawWith (ro ν) p T).support) : Le T r.2 :=
  lawWith_inv (h := ro ν) (Inv := Le T) (fun _ _ a _ b x v h => ro_le ν b x v (a x v h)) p (fun _ _ h => h) r hr
/-- A run on the random oracle is the run at each function that agrees with its last table, and it fills the logged points. -/
def simRo (e : P → X) (g : X → Y) : Sim (Prog X fun _ => Y) (Log P) where
  rel p u := ∀ T, ∀ r ∈ (lawWith (ro ν) p T).support, Agree r.2 g →
    r.1 = u.1 ∧ (∀ z ∈ u.2, r.2 (e z) = some (g (e z))) ∧ ∀ x v, r.2 x = some v → T x = some v ∨ ∃ z ∈ u.2, e z = x
  pure a T r hr _ := by cases mem_lawWith_pure.1 hr; exact ⟨rfl, by simp, fun _ _ => .inl⟩
  bind := fun {_ _ p u f _} h k T r hr ag => by
    obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
    have le := run_le ν _ hr
    obtain ⟨a, b, c⟩ := h T w hw fun x v t => ag x v (le x v t)
    obtain ⟨a', b', c'⟩ := k w.1 w.2 r hr ag
    rw [a] at a' b' c'
    refine ⟨a', fun z hz => (List.mem_append.1 hz).elim (fun m => le _ _ (b z m)) (b' z), fun x v t => ?_⟩
    rcases c' x v t with t | ⟨z, m, t⟩
    · exact (c x v t).imp_right fun ⟨z, m, t⟩ => ⟨z, List.mem_append_left _ m, t⟩
    · exact .inr ⟨z, List.mem_append_right _ m, t⟩
variable (e : Addr × In → X) (π : Y → N)
theorem simRo_call (g : X → Y) (a x) : (simRo ν e g).rel (π <$> call (e (a, x))) (mark (fun a x => π (g (e (a, x)))) a x) := by
  intro T r hr ag
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_call] at hw
  have t := (mem_ro ν hw).1
  have u : w.2 (e (a, x)) = some w.1 := by rw [t, update_self]
  refine ⟨congrArg π (ag _ _ u).symm, by simpa [ag _ _ u] using u, fun y v q => ?_⟩
  by_cases c : y = e (a, x)
  · exact .inr ⟨_, List.mem_singleton_self _, c.symm⟩
  · exact .inl (by rwa [t, update_of_ne c] at q)
/-- The narrow table that T holds at e. -/
def seen (T : Tb X Y) (a : Addr) (x : In) : Option N := (T (e (a, x))).map π
theorem opens_of_accepts [DecidableEq N] {join : N × N ↪ In} {h r c w T y} (hy : y ∈ (lawWith (ro ν)
    (accepts (fun a x => π <$> call (e (a, x))) join h r c w) T).support) (t : y.1 = true) {T' g} (le : Le y.2 T') (ag : Agree T' g) :
    Opens join h (seen e π T') r (fun a x => π (g (e (a, x)))) c w := by
  unfold accepts at hy
  split at hy
  · obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    cases mem_lawWith_pure.1 hy
    obtain ⟨a, b, -⟩ := sim_implied (simRo ν e g) (simRo_call ν e π g) join h c w.1 w.2 T z hz fun x v q => ag x v (le x v q)
    exact ⟨‹_›, by rw [← implied_fst, ← a]; exact of_decide_eq_true t, fun u hu => by rw [seen, le _ _ (b u hu)]; rfl⟩
  · cases mem_lawWith_pure.1 hy; cases t
theorem calls_accepts [DecidableEq N] (join : N × N ↪ In) (h r c w) :
    Law.Calls All (accepts (fun a x => π <$> call (R := fun _ => Y) (e (a, x))) join h r c w) (h + 1) := by
  unfold accepts; split
  · rename_i t
    exact Law.calls_mono (calls_seq (b := 0) (cost_implied (Cost.calls (fun _ : X => Y) All) (T := fun a x => π <$> call (e (a, x)))
      (fun _ _ => Law.calls_map.2 (calls_call _ _)) join h c w.1 w.2) fun _ => trivial) (by omega)
  · trivial
/-- One call splits one of several trees with chance at most μ, if each point lies under one tree. -/
theorem split_step {ι : Type} {e : ι → Addr × In → X} (he : ∀ i j a b, e i a = e j b → i = j ∧ a = b) {μ : ℝ≥0∞}
    (hμ : ∀ x n, mean (ν x) (fun y => ind (π y = n)) ≤ μ) {join : N × N ↪ In} {h} (hh : h ≤ 31) (key : ι → N → Prop) (B : Prop)
    (one : ¬ B → ∀ i r r', key i r → key i r' → r = r') (x T) :
    mean (ro ν x T) (fun y => ind (B ∨ ∃ i r, key i r ∧ Split join h (seen (e i) π y.2) r)) ≤
      ind (B ∨ ∃ i r, key i r ∧ Split join h (seen (e i) π T) r) + μ := by
  by_cases bad : B ∨ ∃ i r, key i r ∧ Split join h (seen (e i) π T) r
  · rw [ind_pos bad]; exact (mean_ind_le_one ..).trans le_self_add
  rw [not_or] at bad
  cases k : T x with
  | some v => rw [ro_some ν k, mean_pure]; exact le_self_add
  | none =>
    rw [ro_none ν k, mean_map]
    let H (n : N) := ∃ i r z, key i r ∧ e i z = x ∧ ∃ l j, addr h l j = z.1 ∧ Aim join h (seen (e i) π T) r l j n
    have : mean (ν x) (fun y => ind (H (π y))) ≤ μ := by
      by_cases n : ∃ n, H n
      · obtain ⟨n, i, r, z, a, b, c⟩ := n
        refine le_trans (mean_mono _ fun y _ => ind_mono fun ⟨i', r', z', a', b', c'⟩ => ?_) (hμ x n)
        obtain ⟨rfl, rfl⟩ := he _ _ _ _ (b'.trans b.symm)
        obtain rfl := one bad.1 _ _ _ a a'
        exact asked_unique hh (fun s => bad.2 ⟨_, _, a, s⟩) c' c
      · exact mean_le _ fun y _ => (ind_neg fun t => n ⟨_, t⟩).trans_le zero_le
    refine le_trans (mean_mono _ fun y _ => ind_mono ?_) (this.trans le_add_self)
    rintro (b | ⟨i, r, a, s⟩); · exact absurd b bad.1
    by_contra m
    by_cases u : ∃ z, e i z = x
    · obtain ⟨z, rfl⟩ := u
      refine bad.2 ⟨i, r, a, split_new (t₀ := z.1) (n₀ := π y) (fun t w n q => ?_) (fun c => m ⟨i, r, z, a, rfl, c⟩) s⟩
      by_cases c : e i (t, w) = e i z
      · obtain rfl := (he _ _ _ _ c).2
        exact .inr ⟨rfl, by simpa [seen, eq_comm] using q⟩
      · exact .inl (by simpa only [seen, update_of_ne c] using q)
    · refine bad.2 ⟨i, r, a, ?_⟩
      rwa [show seen (e i) π (update T x (some y)) = seen (e i) π T from funext₂ fun t w => by
        rw [seen, update_of_ne fun c => u ⟨_, c⟩]; rfl] at s
end Vrf.Hash.Audit
