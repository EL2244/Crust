import CommitFirst.RandomOracleHashLayer
/-! The log read by classes of tags: an old call bars one value of a new answer. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier.TagClasses
open TerminalVerifier (F D4)
open SampledLists UniformProbability
/-- kind; u or level, mod 2; index mod 2; first tree -/
abbrev Cls := ℕ × ℕ × ℕ × ℕ
def kd (t : UInt64) : ℕ := t.toNat / 2 ^ 44 % 16
def jj (t : UInt64) : ℕ := t.toNat / 2 ^ 32 % 4096
def uu (t : UInt64) : ℕ := t.toNat / 2 ^ 52 % 2
def t0 (t : UInt64) : ℕ := 1 - jj t / 256
def cls (t : UInt64) : Cls := if kd t = 1 then (1, uu t, 0, 0) else (kd t, if kd t = 3 then jj t % 2 else uu t, t.toNat % 2, t0 t)
def s1 : Cls := (1, 1, 0, 0)
def sd (z : In) (p : ℕ) : D4 := if p % 2 = 0 then z.l else z.r
/-- where z names class κ -/
def side (κ : Cls) (z : In) : D4 := if kd z.t = 3 then sd z κ.2.2.1 else if kd z.t = 1 ∧ κ.1 ≠ 1 then sd z (κ.2.2.1 + κ.2.2.2) else z.cv
def pick (κ : Cls) (e : In × Cell) : D4 := if cls e.1.t = κ then e.2.1.d else side κ e.1
abbrev Un := Cls → Bool → D4 → Tm
def two (f : Bool → Tm) : Tm := .node ⟨0, iv, iv, iv⟩ default .leaf (f false) (f true)
def sel : Tm → Bool → Tm | .leaf, _ => .leaf | .node _ _ _ l r, b => if b then r else l
theorem sel_two (f b) : sel (two f) b = f b := by cases b <;> rfl
def lfc (f : Bool) (p t : ℕ) : Cls := if f then (13, 0, p, t) else (2, 1, p, t)
/-- all readings of window d at side p as a top: first tree or not, leaf of kind 13 or not, depth mod 2 -/
def tops (U : Un) (p : ℕ) (d : D4) : Tm := two fun t => two fun f => two fun a => U (3, a.toNat, (p + t.toNat) % 2, t.toNat) f d
def wcv (t : UInt64) : Cls := if kd t = 1 then (1, 1 - uu t, 0, 0) else (2, if kd t = 2 then 1 - uu t else 1, t.toNat % 2, t0 t)
def par (U : Un) (z : In) : Tm := if kd z.t = 3 then .leaf else U (wcv z.t) false z.cv
def kid (U : Un) (z : In) (f : Bool) (p : ℕ) : Tm := if kd z.t = 1 then tops U p (sd z p) else if kd z.t = 3 then
  U (if jj z.t % 256 = 1 then lfc f p (t0 z.t) else (3, (jj z.t + 1) % 2, p, t0 z.t)) f (sd z p) else .leaf
def mk (U : Un) (e : In × Cell) (f : Bool) : Tm := .node e.1 e.2 (par U e.1) (kid U e.1 f 0) (kid U e.1 f 1)
def unf : Lg → Un
  | [], _, _, _ => .leaf
  | e :: L, κ, f, d => if e.2.1.d = d ∧ cls e.1.t = κ then mk (unf L) e f else unf L κ f d
theorem mk_step {U z c f} (h : cls z.t = s1) : mk U (z, c) f = mk U (z, c) false := by
  have : kd z.t = 1 := by rw [cls] at h; split at h; exacts [by assumption, congrArg (·.1) h]
  simp only [mk, kid, this, if_true]
theorem mk_congr {U U' : Un} {e f} (h : ∀ κ f, cls e.1.t ≠ κ → U κ f (side κ e.1) = U' κ f (side κ e.1)) : mk U e f = mk U' e f := by
  have u : uu e.1.t < 2 := Nat.mod_lt _ two_pos
  have k : ∀ p, kid U e.1 f p = kid U' e.1 f p := fun p => by
    unfold kid; split <;> rename_i a
    · refine congrArg two (funext fun t => congrArg two (funext fun f => congrArg two (funext fun b => ?_)))
      have := h (3, b.toNat, (p + t.toNat) % 2, t.toNat) f (by simp [cls, a])
      rwa [show side _ e.1 = sd e.1 p by simp only [side, a, sd, show ((p + t.toNat) % 2 + t.toNat) % 2 = p % 2 by omega]; simp] at this
    split <;> rename_i b; swap; · rfl
    split
    · simpa [side, b, show (lfc f p (t0 e.1.t)).2.2.1 = p by cases f <;> rfl] using h (lfc f p (t0 e.1.t)) f (by cases f <;> simp [cls, b, lfc])
    · simpa [side, b] using h (3, (jj e.1.t + 1) % 2, p, t0 e.1.t) f (by simp [cls, b]; omega)
  rw [mk, mk, k, k, par, par]; split <;> rename_i b; · rfl
  have := h (wcv e.1.t) false (by unfold cls wcv; split_ifs <;> simp_all <;> omega)
  rw [show side _ e.1 = e.1.cv by rw [side, if_neg b, if_neg fun c => c.2 (by rw [wcv, if_pos c.1])]] at this; rw [this]
/-- only the last call of a step reads its squeezes -/
def cel (G : In → Out) (z : In) : Cell := if cls z.t = s1 then ByteVerifier.cel G z else (G z, default)
variable {α : Type}
def log : OP α → (In → Out) → Lg → Lg
  | .ret _, _, L => L
  | .ask z k, G, L => log (k (G z)) G (if z.sq ∨ z ∈ L.map (·.1) then L else (z, cel G z) :: L)
variable (S : Tm → Prop)
def Good : Lg → Prop
  | [] => True
  | e :: L => Good L ∧ e.2.1.d ∉ [e.1.cv, e.1.l, e.1.r] ∧ e.2.1.d ∉ L.map (pick (cls e.1.t)) ∧ ∀ f, S (mk (unf L) e f)
variable {S}
theorem Good.all (h0 : S .leaf) : ∀ {L}, Good S L → ∀ κ f d, S (unf L κ f d)
  | [], _, _, _, _ => h0
  | e :: L, h, κ, f, d => by rw [unf]; split; exacts [h.2.2.2 f, h.1.all h0 ..]
theorem par_S (h0 : S .leaf) {U : Un} (h : ∀ κ f d, S (U κ f d)) (z) : S (par U z) := by rw [par]; split; exacts [h0, h ..]
theorem Good.unf_eq : ∀ {L}, Good S L → ∀ e ∈ L, ∀ f, unf L (cls e.1.t) f e.2.1.d = mk (unf L) e f
  | y :: L, h, e, m, f => by
    rcases List.mem_cons.1 m with rfl | m
    · exact (if_pos ⟨rfl, rfl⟩).trans (mk_congr fun κ f n => (if_neg fun c => n c.2).symm)
    · have k : ∀ κ f, unf (y :: L) κ f (pick κ e) = unf L κ f (pick κ e) := fun κ f => if_neg fun c => h.2.2.1 (List.mem_map.2 ⟨e, m, by rw [c.1, c.2]⟩)
      have := k (cls e.1.t) f; rw [pick, if_pos rfl] at this
      exact this.trans ((h.1.unf_eq e m f).trans (mk_congr fun κ f n => by have := k κ f; rw [pick, if_neg n] at this; exact this.symm))
def bd (ε : ℚ) (n q : ℕ) : ℚ := n * ε + (n * q + (n ^ 2 + 5 * n) / 2) / 2 ^ 256
variable {ε : ℚ} (e0 : 0 ≤ ε) (h0 : S .leaf) (hS : ∀ z a l r, S a → Pr (fun c => ¬ S (.node z c a l r)) ≤ ε) (h1 : ∀ z c a l r, cls z.t ≠ s1 → S a → S (.node z c a l r)) {Q : ℕ}
include e0 h0 hS h1
theorem lazy (p : OP α) : ∀ n q (L : Lg) K (J : List D4) A, p.Dep n → Good S L → J.length + L.length ≤ q → (∀ k ∈ K, k ∈ J ∨ k ∈ L.map (pick s1)) →
    Pr (fun ω => ¬ Good S (log p (mix (ov (L.map (·.1)) K A ω)) L)) ≤ bd ε n q := by
  induction p with (intro n q L K J A d g a c)
  | ret => rw [Pr_false fun _ n => n g, bd]; positivity
  | ask z k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.1.ne'
    have d := d.2
    have w0 : bd ε n.succ q = bd ε n (q + 1) + ε + (q + 3) / 2 ^ 256 := by simp only [bd]; push_cast; ring
    have w : bd ε n (q + 1) ≤ bd ε n.succ q := by rw [w0, add_assoc]; exact le_add_of_nonneg_right (by positivity)
    have n0 : (0 : ℚ) ≤ bd ε n (q + 1) := by rw [bd]; positivity
    simp only [log]
    by_cases s : z.sq
    · have : ∀ K (J : List D4) A, J.length + L.length ≤ q + 1 → (∀ k ∈ K, k ∈ J ∨ k ∈ L.map (pick s1)) → z.cv ∈ K → Pr (fun ω => ¬ Good S (log (k (mix (ov (L.map (·.1)) K A ω) z))
          (mix (ov (L.map (·.1)) K A ω)) L)) ≤ bd ε n (q + 1) := fun K J A a c m => by
        simp only [show ∀ ω, mix (ov (L.map (·.1)) K A ω) z = A.2 z.cv ⟨z.t, s.1⟩ from fun ω => by simp [mix, s, ov, m]]
        exact ih _ n _ L K J A (d _) g a c
      simp only [s, true_or, if_true]
      by_cases m : z.cv ∈ K
      · exact (this K J A (by omega) c m).trans w
      refine (Pr_up2 z.cv _ (fun _ => False) n0 fun y _ => ?_).trans (by rwa [Pr_false (by simp), zero_add])
      simp only [ov2 m]
      exact this _ (z.cv :: J) _ (by simp; omega) (List.forall_mem_cons.2 ⟨.inl (.head _), fun e x => (c e x).imp_left (.tail _)⟩) (.head _)
    by_cases m : z ∈ L.map (·.1)
    · simp only [m, or_true, if_true, show ∀ ω, mix (ov (L.map (·.1)) K A ω) z = A.1 z from fun ω => by rw [mix, dif_neg s]; exact if_pos m]
      exact (ih _ n _ L K J A (d _) g (by omega) c).trans w
    simp only [s, m, or_self, if_false]
    let N := J ++ [z.cv, z.l, z.r] ++ L.map (pick (cls z.t))
    let bad := fun c : Cell => ¬ S (.node z c (par (unf L) z) (kid (unf L) z false 0) (kid (unf L) z false 1))
    classical
    rw [key z]
    refine (Ex_mono (g := fun o => ((if o.d ∈ N then 1 else 0) + Pr fun y => bad (o, y)) + bd ε n (q + 1)) fun o => ?_).trans ?_
    · split <;> rename_i x
      · exact (Pr_le_one _).trans (by linarith [Pr_nonneg fun y => bad (o, y)])
      simp only [N, List.mem_append, not_or] at x
      rw [zero_add]
      by_cases t : cls z.t = s1; swap
      · refine le_trans (le_trans (le_of_eq (congrArg _ (funext fun ω => ?_))) (ih o n (q + 1) ((z, o, default) :: L) K J (Function.update A.1 z o, A.2) (d _)
          ⟨g, x.1.2, x.2, fun f => h1 _ _ _ _ _ t (par_S h0 (g.all h0) z)⟩ (by simp; omega) fun e x => (c e x).imp_right (.tail _))) (le_add_of_nonneg_left (Pr_nonneg _))
        rw [ov1 m, cel, if_neg t, mix, dif_neg s]; simp [ov]
      have x0 : o.d ∉ K := fun v => (c _ v).elim x.1.1 (t ▸ x.2)
      refine Pr_up2 o.d _ _ n0 fun y u => ?_
      have := ih o n (q + 1) ((z, o, y) :: L) (o.d :: K) J (Function.update A.1 z o, Function.update A.2 o.d y) (d _)
        ⟨g, x.1.2, x.2, fun f => by rw [mk_step t]; exact not_not.1 u⟩ (by simp; omega) (List.forall_mem_cons.2 ⟨.inr (List.mem_cons.2 (.inl (if_pos t).symm)), fun e x => (c e x).imp_right (.tail _)⟩)
      refine le_trans (le_of_eq (congrArg _ (funext fun ω => ?_))) this
      rw [ov1 m (ω.1, _), ov2 x0, cel, if_pos t, cel_mix s, mix, dif_neg s]
      simp [ov]
    · have h1 := Pr_hit N
      have h2 := hS z _ (kid (unf L) z false 0) (kid (unf L) z false 1) (par_S h0 (g.all h0) z)
      rw [Pr_eq_Ex, Ex_prod] at h2; simp only [← Pr_eq_Ex] at h2
      have h3 : (N.length : ℚ) / 2 ^ 256 ≤ (q + 3) / 2 ^ 256 := by
        gcongr; norm_cast; simp [N]; omega
      rw [Ex_add, Ex_add]
      have h4 := Ex_const_le (Ω := Out) n0
      rw [Pr_eq_Ex] at h1
      have h5 : (Ex fun o : Out => if o.d ∈ N then (1 : ℚ) else 0) ≤ (q + 3) / 2 ^ 256 := by convert h1.trans h3
      rw [w0]; linarith
/-- **The log is good** but for Q ε + (Q² + 5 Q) 2^-257; G uniform on all points -/
theorem log_good (p : OP α) (d : p.Dep Q) : Pr (fun G => ¬ Good S (log p G [])) ≤ Q * (ε + (Q + 5) / 2 / 2 ^ 256) := by
  have i : Function.Involutive fun ω : Om => ((mix ω, fun k t => ω.1 ⟨t.1, k, fil 0, fil 8⟩) : Om) := fun ω => Prod.ext (funext fun z => by
    by_cases s : z.sq
    · obtain ⟨t, c, l, r⟩ := z; obtain ⟨_, rfl, rfl⟩ := id s; exact dif_pos s
    · simp [mix, s]) (funext₂ fun k t => dif_pos ⟨t.2, rfl, rfl⟩)
  have := lazy e0 h0 hS h1 p Q 0 [] [] [] default d trivial (by simp) (by simp)
  refine le_trans (le_of_eq ?_) (this.trans_eq (by rw [bd]; ring))
  rw [show (fun ω => ¬ Good S (log p (mix (ov (List.map _ []) [] default ω)) [])) = fun ω => ¬ Good S (log p (mix ω) []) from by simp [ov],
    Pr_bij i.bijective fun ω => ¬ Good S (log p ω.1 [])]
  exact (Pr_1 _).symm
end CommitFirst.ByteVerifier.TagClasses
#print axioms CommitFirst.ByteVerifier.TagClasses.log_good
