import TerminalRounds
import CommitFirst.HashOracleLayer
/-! G a random function on single calls.  The log, the terms it names, and the bound for any step-safe predicate on terms. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists UniformProbability
def e64 : UInt64 ≃ Fin (2 ^ 64) := ⟨(·.toFin), .ofFin, fun _ => rfl, fun _ => rfl⟩
instance : Finite UInt64 := .of_equiv _ e64.symm
noncomputable instance : Fintype UInt64 := .ofFinite _
theorem card64 : Fintype.card UInt64 = 2 ^ 64 := (Fintype.card_congr e64).trans (Fintype.card_fin _)
def eD : D4 ≃ UInt64 × UInt64 × UInt64 × UInt64 := ⟨fun x => (x.a, x.b, x.c, x.d), fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite D4 := .of_equiv _ eD.symm
noncomputable instance : Fintype D4 := .ofFinite _
def eO : Out ≃ D4 × D4 := ⟨fun x => (x.d, x.e), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite Out := .of_equiv _ eO.symm
noncomputable instance : Fintype Out := .ofFinite _
instance : Finite In := .of_injective (fun x => (x.t, x.cv, x.l, x.r)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl
noncomputable instance : Fintype In := .ofFinite _
theorem cardD : Fintype.card D4 = 2 ^ 256 := by simp only [Fintype.card_congr eD, Fintype.card_prod, card64]; norm_num
/-- tags of squeezes: kinds 4, 14, or u ≥ 2 -/
def sqT (t : UInt64) : Prop := t.toNat / 2 ^ 44 % 16 = 4 ∨ t.toNat / 2 ^ 44 % 16 = 14 ∨ 2 ≤ t.toNat / 2 ^ 52 % 4
instance : DecidablePred sqT := fun _ => by unfold sqT; infer_instance
abbrev C2 := {t // sqT t} → Out
/-- an answer and all squeezes of its digest -/
abbrev Cell := Out × C2
def In.sq (z : In) : Prop := sqT z.t ∧ z.l = fil 0 ∧ z.r = fil 8
instance : DecidablePred In.sq := fun _ => by unfold In.sq; infer_instance
def cel (G : In → Out) (z : In) : Cell := (G z, fun t => G ⟨t.1, (G z).d, fil 0, fil 8⟩)
abbrev Lg := List (In × Cell)
variable {α : Type}
/-- the calls that are not squeezes, newest first, once each -/
def OP.log (G : In → Out) : OP α → Lg → Lg
  | .ret _, L => L
  | .ask z k, L => (k (G z)).log G (if z.sq ∨ z ∈ L.map (·.1) then L else (z, cel G z) :: L)
/-- at most n calls on every branch -/
def OP.Dep : OP α → ℕ → Prop
  | .ret _, _ => True
  | .ask _ k, n => 0 < n ∧ ∀ c, (k c).Dep (n - 1)
inductive Tm | leaf | node (z : In) (c : Cell) (a l r : Tm)
/-- what the log holds under a digest -/
def unf : Lg → D4 → Tm
  | [], _ => .leaf
  | e :: L, d => if e.2.1.d = d then .node e.1 e.2 (unf L e.1.cv) (unf L e.1.l) (unf L e.1.r) else unf L d
def names (L : Lg) : List D4 := L.flatMap fun e => [e.1.cv, e.1.l, e.1.r]
variable (S : Tm → Prop)
def Good : Lg → Prop
  | [] => True
  | e :: L => Good L ∧ e.2.1.d ∉ names (e :: L) ∧ e.2.1.d ∉ L.map (·.2.1.d) ∧ S (unf (e :: L) e.2.1.d)
variable {S}
theorem Good.all (h0 : S .leaf) : ∀ {L}, Good S L → ∀ d, S (unf L d)
  | [], _, _ => h0
  | e :: L, h, d => by
    by_cases c : e.2.1.d = d
    exacts [c ▸ h.2.2.2, by rw [unf, if_neg c]; exact h.1.all h0 d]
theorem Good.unf_eq : ∀ {L}, Good S L → ∀ e ∈ L, unf L e.2.1.d = .node e.1 e.2 (unf L e.1.cv) (unf L e.1.l) (unf L e.1.r)
  | f :: L, h, e, m => by
    have n : ∀ d ∈ [e.1.cv, e.1.l, e.1.r], unf (f :: L) d = unf L d := fun d x =>
      if_neg fun c : f.2.1.d = d => h.2.1 (c ▸ List.mem_flatMap.2 ⟨e, m, x⟩)
    rw [n e.1.cv (by simp), n e.1.l (by simp), n e.1.r (by simp)]
    rcases List.mem_cons.1 m with rfl | m
    exacts [if_pos rfl, (if_neg fun c => h.2.2.1 (List.mem_map.2 ⟨e, m, c.symm⟩)).trans (h.1.unf_eq e m)]

theorem Pr_upd {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [Nonempty Y] (x : X) (p : (X → Y) × Z → Prop) (bad : Y → Prop) {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ y, ¬ bad y → Pr (fun ω : (X → Y) × Z => p (Function.update ω.1 x y, ω.2)) ≤ c) : Pr p ≤ Pr bad + c := by
  have i : Function.Involutive fun u : Y × (X → Y) × Z => (u.2.1 x, Function.update u.2.1 x u.1, u.2.2) := fun u => by simp
  refine le_trans (le_of_eq ?_) (Pr_step bad (fun u : Y × (X → Y) × Z => p (Function.update u.2.1 x u.1, u.2.2)) hc h)
  rw [Pr_bij i.bijective fun u => p u.2, Pr_eq_Ex (fun u : Y × _ => p u.2), Ex_prod]
  simp only [← Pr_eq_Ex]; simp [Ex]
abbrev Om := (In → Out) × (D4 → C2)
def mix (ω : Om) (z : In) : Out := if h : z.sq then ω.2 z.cv ⟨z.t, h.1⟩ else ω.1 z
def ov (L : List In) (K : List D4) (A ω : Om) : Om := (fun z => if z ∈ L then A.1 z else ω.1 z, fun k => if k ∈ K then A.2 k else ω.2 k)
theorem cel_mix {z : In} (h : ¬ z.sq) (ω) : cel (mix ω) z = (ω.1 z, ω.2 (ω.1 z).d) := by
  rw [cel, mix, dif_neg h]; exact Prod.ext rfl (funext fun t => dif_pos ⟨t.2, rfl, rfl⟩)
theorem Pr_hit (l : List D4) : Pr (fun c : Out => c.d ∈ l) ≤ l.length / 2 ^ 256 := by
  refine (Pr_equiv eO fun c => c.1 ∈ l).le.trans ((TerminalLayers.Pr_fst (· ∈ l)).trans ?_)
  unfold Pr; rw [cardD, Nat.cast_pow, Nat.cast_ofNat]; gcongr
  exact le_trans (Finset.card_le_card fun _ => by simp) l.toFinset_card_le
theorem Pr_1 {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (p : A → Prop) : Pr (fun c : A × B => p c.1) = Pr p := by
  rw [← Pr_equiv (.prodComm B A), Pr_eq_Ex, Ex_prod]; simp only [← Pr_eq_Ex]; simp [Ex]
theorem key {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [Nonempty Y] (z : X) (p : (X → Y) × Z → Prop) :
    Pr p = Ex fun o => Pr fun ω : (X → Y) × Z => p (Function.update ω.1 z o, ω.2) := by
  have i : Function.Involutive fun u : Y × (X → Y) × Z => (u.2.1 z, Function.update u.2.1 z u.1, u.2.2) := fun u => by simp
  have := Pr_bij i.bijective fun u => p u.2
  rw [Pr_eq_Ex (fun u : Y × _ => p u.2), Pr_eq_Ex, Ex_prod, Ex_prod] at this
  simp only [← Pr_eq_Ex] at this; rw [this]; simp [Ex]
theorem Pr_up2 {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [Nonempty Y] (k : X) (p : Z × (X → Y) → Prop) (bad : Y → Prop) {c : ℚ} (hc : 0 ≤ c)
    (h : ∀ y, ¬ bad y → Pr (fun ω : Z × (X → Y) => p (ω.1, Function.update ω.2 k y)) ≤ c) : Pr p ≤ Pr bad + c :=
  (Pr_equiv (.prodComm _ _) p).symm.trans_le (Pr_upd k _ bad hc fun y n => (Pr_equiv (.prodComm (X → Y) Z) fun ω => p (ω.1, Function.update ω.2 k y)).le.trans (h y n))
theorem ov2 {L K A k} (h : k ∉ K) (ω : Om) (y) : ov L K A (ω.1, Function.update ω.2 k y) = ov L (k :: K) (A.1, Function.update A.2 k y) ω :=
  Prod.ext rfl (funext fun j => by by_cases e : j = k <;> simp [ov, e, h])
theorem ov1 {L K A z} (h : z ∉ L) (ω : Om) (y) : ov L K A (Function.update ω.1 z y, ω.2) = ov (z :: L) K (Function.update A.1 z y, A.2) ω :=
  Prod.ext (funext fun j => by by_cases e : j = z <;> simp [ov, e, h]) rfl
/-- n calls to come after q -/
def bd (ε : ℚ) (n q : ℕ) : ℚ := n * ε + (4 * n * q + 2 * n ^ 2 + n) / 2 ^ 256
variable {ε : ℚ} (e0 : 0 ≤ ε) (h0 : S .leaf) (hS : ∀ z a l r, S a → Pr (fun c => ¬ S (.node z c a l r)) ≤ ε) {Q : ℕ}
include e0 h0 hS
theorem lazy (p : OP α) : ∀ n q (L : Lg) K A, p.Dep n → Good S L → K.length ≤ q → L.length ≤ K.length → (∀ e ∈ L, e.2.1.d ∈ K) →
    Pr (fun ω => ¬ Good S (p.log (mix (ov (L.map (·.1)) K A ω)) L)) ≤ bd ε n q := by
  induction p with (intro n q L K A d g a b c)
  | ret => rw [Pr_false fun _ n => n g, bd]; positivity
  | ask z k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.1.ne'
    have d := d.2
    have w0 : bd ε n.succ q = bd ε n (q + 1) + ε + (4 * q + 3) / 2 ^ 256 := by simp only [bd]; push_cast; ring
    have w : bd ε n (q + 1) ≤ bd ε n.succ q := by rw [w0, add_assoc]; exact le_add_of_nonneg_right (by positivity)
    have n0 : (0 : ℚ) ≤ bd ε n (q + 1) := by rw [bd]; positivity
    simp only [OP.log]
    by_cases s : z.sq
    · have : ∀ K A, K.length ≤ q + 1 → L.length ≤ K.length → (∀ e ∈ L, e.2.1.d ∈ K) → z.cv ∈ K → Pr (fun ω => ¬ Good S ((k (mix (ov (L.map (·.1)) K A ω) z)).log
          (mix (ov (L.map (·.1)) K A ω)) L)) ≤ bd ε n (q + 1) := fun K A a b c m => by
        simp only [show ∀ ω, mix (ov (L.map (·.1)) K A ω) z = A.2 z.cv ⟨z.t, s.1⟩ from fun ω => by simp [mix, s, ov, m]]
        exact ih _ n _ L K A (d _) g a b c
      simp only [s, true_or, if_true]
      by_cases m : z.cv ∈ K
      · exact (this K A (by omega) b c m).trans w
      refine (Pr_up2 z.cv _ (fun _ => False) n0 fun y _ => ?_).trans (by rwa [Pr_false (by simp), zero_add])
      simp only [ov2 m]
      exact this _ _ (by simp; omega) (by simp; omega) (fun e x => .tail _ (c e x)) (.head _)
    by_cases m : z ∈ L.map (·.1)
    · simp only [m, or_true, if_true, show ∀ ω, mix (ov (L.map (·.1)) K A ω) z = A.1 z from fun ω => by rw [mix, dif_neg s]; exact if_pos m]
      exact (ih _ n _ L K A (d _) g (by omega) b c).trans w
    simp only [s, m, or_self, if_false]
    let N := K ++ [z.cv, z.l, z.r] ++ names L
    let bad := fun c : Cell => ¬ S (.node z c (unf L z.cv) (unf L z.l) (unf L z.r))
    classical
    rw [key z]
    refine (Ex_mono (g := fun o => ((if o.d ∈ N then 1 else 0) + Pr fun y => bad (o, y)) + bd ε n (q + 1)) fun o => ?_).trans ?_
    · split <;> rename_i x
      · exact (Pr_le_one _).trans (by linarith [Pr_nonneg fun y => bad (o, y)])
      simp only [N, List.mem_append, not_or] at x
      rw [zero_add]; refine Pr_up2 o.d _ _ n0 fun y u => ?_
      have := ih o n (q + 1) ((z, o, y) :: L) (o.d :: K) (Function.update A.1 z o, Function.update A.2 o.d y) (d _)
        ⟨g, fun v => (List.mem_append.1 v).elim x.1.2 x.2, fun v => have ⟨e, e1, e2⟩ := List.mem_map.1 v; x.1.1 (by simpa [e2] using c e e1),
          by simpa [unf, bad] using u⟩ (by simp; omega) (by simpa) (List.forall_mem_cons.2 ⟨.head _, fun e x => .tail _ (c e x)⟩)
      refine le_trans (le_of_eq (congrArg _ (funext fun ω => ?_))) this
      rw [ov1 m (ω.1, _), ov2 x.1.1, cel_mix s, mix, dif_neg s]
      simp [ov]
    · have h1 := Pr_hit N
      have h2 := hS z _ (unf L z.l) (unf L z.r) (g.all h0 z.cv)
      rw [Pr_eq_Ex, Ex_prod] at h2; simp only [← Pr_eq_Ex] at h2
      have h3 : (N.length : ℚ) / 2 ^ 256 ≤ (4 * q + 3) / 2 ^ 256 := by
        gcongr; norm_cast; simp [N, names, List.length_flatMap]; omega
      rw [Ex_add, Ex_add]
      have h4 := Ex_const_le (Ω := Out) n0
      rw [Pr_eq_Ex] at h1
      have h5 : (Ex fun o : Out => if o.d ∈ N then (1 : ℚ) else 0) ≤ (4 * q + 3) / 2 ^ 256 := by convert h1.trans h3
      rw [w0]; linarith
/-- **The log is good** but for Q ε + (2 Q² + Q) 2^-256; G uniform on all points -/
theorem log_goodUniform (p : OP α) (d : p.Dep Q) : Pr (fun G => ¬ Good S (p.log G [])) ≤ Q * (ε + (2 * Q + 1) / 2 ^ 256) := by
  have i : Function.Involutive fun ω : Om => ((mix ω, fun k t => ω.1 ⟨t.1, k, fil 0, fil 8⟩) : Om) := fun ω => Prod.ext (funext fun z => by
    by_cases s : z.sq
    · obtain ⟨t, c, l, r⟩ := z; obtain ⟨_, rfl, rfl⟩ := id s; exact dif_pos s
    · simp [mix, s]) (funext₂ fun k t => dif_pos ⟨t.2, rfl, rfl⟩)
  have := lazy e0 h0 hS p Q 0 [] [] default d trivial (by simp) le_rfl (by simp)
  refine le_trans (le_of_eq ?_) (this.trans_eq (by rw [bd]; ring))
  rw [show (fun ω => ¬ Good S (p.log (mix (ov (List.map _ []) [] default ω)) [])) = fun ω => ¬ Good S (p.log (mix ω) []) from by simp [ov],
    Pr_bij i.bijective fun ω => ¬ Good S (p.log ω.1 [])]
  exact (Pr_1 _).symm
omit e0 h0 hS in
theorem two_four : Q * (ε + (2 * Q + 1) / 2 ^ 256) ≤ Q * (ε + 4 * Q / 2 ^ 256) := by
  rcases Q with _ | Q; · simp
  gcongr; push_cast; linarith [Nat.cast_nonneg (α := ℚ) Q]
theorem log_good (p : OP α) (d : p.Dep Q) : Pr (fun G => ¬ Good S (p.log G [])) ≤ Q * (ε + 4 * Q / 2 ^ 256) := (log_goodUniform e0 h0 hS p d).trans two_four
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.log_good
