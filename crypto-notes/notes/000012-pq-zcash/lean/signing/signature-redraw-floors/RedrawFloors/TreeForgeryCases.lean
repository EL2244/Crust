import RedrawFloors.TreeCellSources
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Tree
variable {L : ℕ} {B K Y M : Type} [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M]
variable (rI : Y → Fin L → B) (rD : Y → K → B) (r : ℕ)

def opened (ω : Wd L B K Y M) (ms : List M) (u : Node L B) (p : Pos B K) : Prop :=
  ∃ m ∈ ms, ∃ (j : Fin L) (g : K), u = pre j (IH rI ω m) ∧ p = (IH rI ω m j, g, dH rI rD ω m j g)
def Known (ω : Wd L B K Y M) (ms : List M) (sn : Finset (Addr L B K Y M)) : Ix L B K Y M → Prop
  | .z => False
  | .sec u p => opened rI rD ω ms u p
  | .img _ _ => True
  | .dig _ => True
  | .R m => m ∈ ms
  | .ix m => m ∈ ms
  | .dm m => m ∈ ms
  | .g x => x ∈ sn
def Sm (ms : List M) (sn : Finset (Addr L B K Y M)) (ω ω' : Wd L B K Y M) : Prop :=
  ∀ i, Known rI rD ω ms sn i → ω' i = ω i
def badA (ω : Wd L B K Y M) (ms : List M) : Addr L B K Y M → Prop
  | .c0 z _ _ => ω .z = z
  | .c1 u p x => ω (.sec u p) = x ∧ ¬ opened rI rD ω ms u p
  | .c2 _ _ => False
  | .c3 z _ => ω .z = z
  | .c4 R _ m => ω (.R m) = R ∧ m ∉ ms
  | .c5 z _ => ω .z = z
def idl (ω : Wd L B K Y M) (ms : List M) (x : Addr L B K Y M) : Y :=
  if badA rI rD ω ms x then ω (.g x) else prog rI ω x
def Dl (ω : Wd L B K Y M) (idx : Fin L → B) : List M → List Y
  | [] => []
  | m :: ms => if m ∉ ms ∧ IH rI ω m = idx then ω (.dm m) :: Dl ω idx ms else Dl ω idx ms
def cov (d : K → B) (l : List Y) : ℝ :=
  if l.length ≤ r then (Law.unif Y).iid (r - l.length) l fun l => ind (∀ g, ∃ y ∈ l, rD y g = d g)
  else 0
def psi (ω : Wd L B K Y M) (ms : List M) : Addr L B K Y M → Y → ℝ
  | .c1 u p x, y => ind (y = ω (.img u p) ∧ x ≠ ω (.sec u p))
  | .c2 u pk, y => ind (rD y = rD (ω (.dig u)) ∧ pk ≠ pkH ω u)
  | .c4 _ idx m, y => if m ∈ ms then 0 else cov rD r (rD y) (Dl rI ω idx ms)
  | _, _ => 0
def Hon (ω : Wd L B K Y M) (ms : List M) : Addr L B K Y M → Prop
  | .c1 u p x => x = ω (.sec u p)
  | .c2 u pk => pk = pkH ω u
  | .c4 _ _ m => m ∈ ms
  | _ => True
def ovl (β : ℝ) (N c : ℕ) : ℝ := N.choose (r + 1 - c) * β ^ (r + 1 - c)
def Ov (ω : Wd L B K Y M) (ms : List M) (N : ℕ) : ℝ :=
  ∑ idx, ovl r (1 / Fintype.card (Fin L → B)) N (Dl rI ω idx ms).length
/-- cells read by Gen and Sign -/
def HR (ω : Wd L B K Y M) (ms : List M) (x : Addr L B K Y M) : Prop :=
  x ∈ ((TREE M rI rD).Gen (ω .z)).calls (prog rI ω) ∨
    ∃ m ∈ ms, x ∈ ((TREE M rI rD).Sign (ω .z) m ()).calls (prog rI ω)

variable {rI rD r}
lemma Hon.psi {ω : Wd L B K Y M} {ms x} (h : Hon ω ms x) (y) : psi rI rD r ω ms x y = 0 := by
  cases x <;> simp only [Hon] at h <;> simp [Tree.psi, h, ind]
lemma Hon.mono {ω : Wd L B K Y M} {ms x} (h : Hon ω ms x) (m) : Hon ω (m :: ms) x := by
  cases x <;> simp only [Hon] at h ⊢ <;> simp [h]
lemma idl_cases (ω : Wd L B K Y M) (ms x) : Hon ω ms x ∨ idl rI rD ω ms x = ω (.g x) := by
  unfold idl
  split_ifs with h
  · exact Or.inr rfl
  · cases x <;> simp only [Hon, prog, src, badA, true_or] at h ⊢ <;> split_ifs with h2 <;> simp_all
lemma HR.hon {ω : Wd L B K Y M} {ms x} (h : HR rI rD ω ms x) : Hon ω ms x := by
  rcases h with h | ⟨m, hm, h⟩
  · rcases (gen_calls rI rD ω x).1 h with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> simp [Hon]
  · rcases (sign_calls rI rD ω m _ x).1 h with rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨j, rfl⟩
    all_goals first | (simp [Hon]; done) | skip
    unfold dcell; split_ifs <;> simp [Hon, hm]

lemma cov_nonneg (d : K → B) (l : List Y) : 0 ≤ cov rD r d l := by
  unfold cov; split_ifs
  · rw [← (Law.unif Y).iid_const 0 (r - l.length) l]; exact Law.iid_mono _ _ _ fun _ => ind_nonneg _
  · exact le_rfl
lemma cov_one {d : K → B} {l : List Y} (h : l.length ≤ r) (hc : ∀ g, ∃ y ∈ l, rD y g = d g) :
    1 ≤ cov rD r d l := by
  rw [cov, if_pos h, ← (Law.unif Y).iid_const 1 (r - l.length) l]
  refine Law.iid_mono' _ _ _ fun l' _ => (ind_pos fun g => ?_).ge
  obtain ⟨y, h1, h2⟩ := hc g
  exact ⟨y, by simp [h1], h2⟩
lemma cov_step (d : K → B) (l : List Y) :
    ((Law.unif Y).E fun y => cov rD r d (y :: l)) ≤ cov rD r d l := by
  by_cases h : l.length + 1 ≤ r
  · rw [cov, if_pos (by omega), show r - l.length = (r - (l.length + 1)) + 1 by omega]
    simp only [cov, List.length_cons, if_pos h, Law.iid, le_refl]
  · simp only [cov, List.length_cons, if_neg h, Law.E_const]; exact cov_nonneg d l
lemma cov_avg (hD : Balanced rD) (l : List Y) : ((Law.unif Y).E fun y => cov rD r (rD y) l)
    ≤ (r / Fintype.card B : ℝ) ^ Fintype.card K := by
  unfold cov; split_ifs with h
  · rw [← Law.iid_comm, ← (Law.unif Y).iid_const (_ ^ _) (r - l.length) l]
    refine Law.iid_mono' _ _ _ fun l' hl => ?_
    have hl2 : (l' ++ l).length = r := by simp; omega
    generalize l' ++ l = t at hl2
    let A := Fintype.piFinset fun g : K => (t.map fun y => rD y g).toFinset
    calc _ ≤ (Law.unif Y).E fun y => ∑ d ∈ A, ind (rD y = d) := Law.E_mono _ fun y => by
            by_cases hc : ∀ g, ∃ y' ∈ t, rD y' g = rD y g
            · rw [ind_pos hc, ← ind_pos (rfl : rD y = rD y)]
              exact single_le_sum (f := fun d => ind (rD y = d)) (fun _ _ => ind_nonneg _)
                (by simpa [A] using hc)
            · rw [ind_neg hc]; exact sum_nonneg fun _ _ => ind_nonneg _
      _ ≤ _ := by
            rw [Law.E_sum, sum_congr rfl fun d _ => hD d, sum_const, nsmul_eq_mul, div_pow, mul_one_div]
            have : A.card ≤ r ^ Fintype.card K := by
              rw [Fintype.card_piFinset, ← card_univ]
              exact prod_le_pow_card _ _ _ fun g _ => (List.toFinset_card_le _).trans (by simp [hl2])
            simp only [Fintype.card_pi, prod_const, card_univ, Nat.cast_pow]
            exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
  · simp only [Law.E_const]; positivity
lemma psi_nonneg (ω : Wd L B K Y M) (ms x y) : 0 ≤ psi rI rD r ω ms x y := by
  cases x <;> simp only [psi, le_refl, ind_nonneg]
  split_ifs
  exacts [le_rfl, cov_nonneg _ _]
lemma psi_avg (hD : Balanced rD) (hr : 1 ≤ r) (ω : Wd L B K Y M) (ms x) :
    ((Law.unif Y).E fun y => psi rI rD r ω ms x y)
      ≤ 1 / Fintype.card Y + (r / Fintype.card B : ℝ) ^ Fintype.card K := by
  have h1 : (0 : ℝ) ≤ 1 / Fintype.card Y := by positivity
  have h2 : (0 : ℝ) ≤ (r / Fintype.card B : ℝ) ^ Fintype.card K := by positivity
  cases x <;> simp only [psi, Law.E_const]
  any_goals positivity
  · exact ((Law.E_mono _ fun y => ind_mono And.left).trans_eq (unif_eq _)).trans (by linarith)
  · refine ((Law.E_mono _ fun y => ind_mono And.left).trans_eq (hD _)).trans
      (le_trans ?_ (le_add_of_nonneg_left h1))
    simp only [Fintype.card_pi, prod_const, card_univ, Nat.cast_pow, div_pow]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast hr)) (by positivity)
  · split_ifs
    · simp only [Law.E_const]; positivity
    · exact (cov_avg hD _).trans (by linarith)

lemma Dl_congr {ω ω' : Wd L B K Y M} (idx) : ∀ ms : List M,
    (∀ m ∈ ms, ω' (.ix m) = ω (.ix m) ∧ ω' (.dm m) = ω (.dm m)) → Dl rI ω' idx ms = Dl rI ω idx ms
  | [], _ => rfl
  | m :: ms, h => by
      simp only [Dl, IH, h m (by simp), Dl_congr idx ms fun m' hm => h m' (by simp [hm])]
      rfl
lemma mem_Dl (ω : Wd L B K Y M) {m} : ∀ ms : List M, m ∈ ms → ω (.dm m) ∈ Dl rI ω (IH rI ω m) ms
  | m' :: ms, h => by
      by_cases h1 : m ∈ ms
      · have := mem_Dl ω ms h1
        simp only [Dl]; split_ifs <;> simp [this]
      · have : m = m' := by simpa [h1] using h
        subst this; simp [Dl, h1]

section sm
variable {ms : List M} {sn : Finset (Addr L B K Y M)} {ω ω' : Wd L B K Y M}
lemma Sm.pkH (h : Sm rI rD ms sn ω ω') : pkH ω' = pkH ω := by
  funext u p; exact h (.img u p) trivial
lemma Sm.IH (h : Sm rI rD ms sn ω ω') {m} (hm : m ∈ ms) :
    IH rI ω' m = IH rI ω m ∧ dH rI rD ω' m = dH rI rD ω m := by
  have a : Tree.IH rI ω' m = Tree.IH rI ω m := by simp only [Tree.IH, h (.ix m) hm]
  refine ⟨a, ?_⟩
  funext j; simp only [dH, a, h (.dm m) hm, fun u => h (.dig u) trivial]
lemma Sm.opened (h : Sm rI rD ms sn ω ω') (u p) : opened rI rD ω' ms u p ↔ opened rI rD ω ms u p :=
  exists_congr fun m => and_congr_right fun hm => by rw [(h.IH hm).1, (h.IH hm).2]
lemma Sm.symm (h : Sm rI rD ms sn ω ω') : Sm rI rD ms sn ω' ω := fun i hi => by
  refine (h i ?_).symm
  cases i <;> first | exact hi | exact (h.opened _ _).1 hi
lemma Sm.sigH (h : Sm rI rD ms sn ω ω') {m} (hm : m ∈ ms) : sigH rI rD ω' m = sigH rI rD ω m := by
  simp only [Tree.sigH, (h.IH hm).1, (h.IH hm).2, h.pkH, h (.R m) hm]
  congr 1; funext j g
  exact h (.sec _ _) ⟨m, hm, j, g, rfl, rfl⟩
lemma Sm.of_cons {m} (h : Sm rI rD (m :: ms) sn ω ω') : Sm rI rD ms sn ω ω' := fun i hi => by
  refine h i ?_
  cases i <;> first | exact hi | exact List.mem_cons_of_mem _ hi | skip
  obtain ⟨m', h1, h2⟩ := hi
  exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩
lemma Sm.of_insert {x} (h : Sm rI rD ms (insert x sn) ω ω') : Sm rI rD ms sn ω ω' := fun i hi => by
  refine h i ?_
  cases i <;> first | exact hi | exact mem_insert_of_mem hi
lemma Sm.idl {x} (h : Sm rI rD ms sn ω ω') (hx : x ∈ sn) : idl rI rD ω' ms x = idl rI rD ω ms x := by
  have g := h (.g x) hx
  cases x with
  | c0 z u p => simp only [Tree.idl, badA, prog, src]; grind
  | c3 z m => simp only [Tree.idl, badA, prog, src]; grind
  | c5 z m => simp only [Tree.idl, badA, prog, src]; grind
  | c2 u pk =>
    have := h (.dig u) trivial
    simp only [Tree.idl, badA, prog, src, h.pkH]; split_ifs <;> simp_all
  | c1 u p x =>
    have a := h (.img u p) trivial
    by_cases o : Tree.opened rI rD ω ms u p
    · have b := h (.sec u p) o
      simp only [Tree.idl, badA, prog, src, h.opened, o, b]; split_ifs <;> simp_all
    · simp only [Tree.idl, badA, prog, src, h.opened, o]; split_ifs <;> simp_all
  | c4 R idx m =>
    by_cases o : m ∈ ms
    · have a := h (.dm m) o
      simp only [Tree.idl, badA, prog, src, o, h (.R m) o, h (.ix m) o]; split_ifs <;> simp_all
    · simp only [Tree.idl, badA, prog, src, o]; split_ifs <;> simp_all
lemma Sm.HR {x y} (h : Sm rI rD ms sn ω ω')
    (H : ¬ badA rI rD ω ms x ∧ HR rI rD ω ms x ∧ y = prog rI ω x) :
    ¬ badA rI rD ω' ms x ∧ HR rI rD ω' ms x ∧ y = prog rI ω' x := by
  obtain ⟨hb, H, rfl⟩ := H
  have c1 : ∀ u p, ¬ badA rI rD ω ms (.c1 u p (ω (.sec u p))) → ω (.sec u p) = ω' (.sec u p) ∧
      ¬ badA rI rD ω' ms (.c1 u p (ω' (.sec u p))) := fun u p hb => by
    have o : Tree.opened rI rD ω ms u p := by simpa [badA] using hb
    exact ⟨(h (.sec u p) o).symm, by simp [badA, h.opened, o]⟩
  rcases H with H | ⟨m, hm, H⟩
  · rcases (gen_calls rI rD ω x).1 H with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact absurd rfl hb
    · obtain ⟨a, b⟩ := c1 _ _ hb
      rw [p1, a, p1, h.pkH]
      exact ⟨b, Or.inl ((gen_calls rI rD ω' _).2 (Or.inr ⟨p, rfl⟩)), rfl⟩
  · rcases (sign_calls rI rD ω m _ x).1 H with rfl | rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨j, rfl⟩
    · exact absurd rfl hb
    · exact absurd rfl hb
    · exact absurd rfl hb
    · obtain ⟨a, b⟩ := c1 _ _ hb
      rw [p1, a, p1, h.pkH]
      refine ⟨b, Or.inr ⟨m, hm, (sign_calls rI rD ω' m _ _).2 ?_⟩, rfl⟩
      rw [(h.IH hm).1]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩)))
    · refine ⟨?_, Or.inr ⟨m, hm, (sign_calls rI rD ω' m _ _).2 ?_⟩, ?_⟩
      · unfold dcell; split_ifs <;> simp [badA, hm]
      · rw [(h.IH hm).1, h.pkH, h (.R m) hm]
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)))
      · unfold dcell; split_ifs
        · simp [prog, src, h.pkH, fun u => h (.dig u) trivial]
        · simp [prog, src, Tree.IH, h (.R m) hm, h (.ix m) hm, h (.dm m) hm]
lemma Sm.update (ω : Wd L B K Y M) {i} (hi : ¬ Known rI rD ω ms sn i) (y : Y) :
    Sm rI rD ms sn ω (Function.update ω i y) := fun j hj =>
  Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
end sm

lemma pre_inj {j j' : Fin L} {a b : Fin L → B} (h : pre j a = pre j' b) : j = j' := by
  have h1 := congrFun h j
  have h2 := congrFun h j'
  simp only [pre, lt_irrefl, if_false] at h1 h2
  apply Fin.ext
  split_ifs at h1 h2
  omega
lemma pre_succ {j : Fin L} {a b : Fin L → B} (h : pre j a = pre j b) (h2 : a j = b j) (i : Fin L)
    (hi : (i : ℕ) < j + 1) : a i = b i := by
  by_cases e : i = j
  · rw [e, h2]
  · have := congrFun h i
    have hl : (i : ℕ) < j := by have := Fin.val_ne_of_ne e; omega
    simpa [pre, hl] using this

/-- An accepted forgery needs a bad address, a bad value, or overload. -/
lemma forgery (hL : 0 < L) (ω : Wd L B K Y M) (ms : List M) (m s) (f : Addr L B K Y M → Y)
    (hm : m ∉ ms) (ha : ((TREE M rI rD).Ver (pkH ω fun _ => none) m s).run f = true)
    (hb : ∀ a, ¬ badA rI rD ω ms (vcell m s a)) (ho : (Dl rI ω s.idx ms).length ≤ r) :
    ∃ a, 1 ≤ psi rI rD r ω ms (vcell m s a) (f (vcell m s a)) := by
  by_contra hn
  push Not at hn
  rw [ver_run] at ha
  have step : ∀ j : Fin L, (if (j : ℕ) = 0 then pkH ω fun _ => none else s.p j) = pkH ω (pre j s.idx) →
      ∀ g, ∃ m' ∈ ms, (∀ i : Fin L, (i : ℕ) < j + 1 → s.idx i = IH rI ω m' i) ∧
        s.d j g = dH rI rD ω m' j g := by
    intro j hj g
    have h1 := hn (j, some g)
    have h2 := hb (j, some g)
    rw [(ha j).2 g, hj] at h1
    simp only [vcell, psi, badA, pkH, true_and] at h1 h2
    have h3 : s.x j g = ω (.sec (pre j s.idx) (s.idx j, g, s.d j g)) := by
      by_contra h; rw [ind_pos h] at h1; exact lt_irrefl _ h1
    obtain ⟨m', h4, j', g', h5, h6⟩ := not_not.1 (not_and.1 h2 h3.symm)
    obtain rfl := pre_inj h5
    simp only [Prod.mk.injEq] at h6
    obtain ⟨h6, rfl, h7⟩ := h6
    exact ⟨m', h4, pre_succ h5 h6, h7⟩
  have all : ∀ n (h : n < L), (if n = 0 then pkH ω fun _ => none else s.p ⟨n, h⟩) = pkH ω (pre n s.idx) := by
    intro n
    induction n with
    | zero => intro h; simp [pre_zero]
    | succ n ih =>
      intro h
      have h1 := hn (⟨n, by omega⟩, none)
      have h2 := (ha ⟨n, by omega⟩).1
      simp only [vcell, dcell, dif_pos h, psi] at h1 h2
      rw [if_neg (Nat.succ_ne_zero n)]
      by_contra hne
      refine absurd (ind_pos ⟨?_, hne⟩) h1.ne
      rw [h2]; funext g
      obtain ⟨m', -, h4, h5⟩ := step ⟨n, by omega⟩ (ih (by omega)) g
      have : pre (n + 1) (IH rI ω m') = pre (n + 1) s.idx := by
        funext i
        by_cases hi : (i : ℕ) < n + 1
        · simp only [pre, hi, if_true, h4 i hi]
        · simp only [pre, hi, if_false]
      rw [h5]; simp only [dH, if_pos h, this]
  have hl : ¬ (L - 1 + 1 < L) := by omega
  have h1 := hn (⟨L - 1, by omega⟩, none)
  have h2 := (ha ⟨L - 1, by omega⟩).1
  simp only [vcell, dcell, dif_neg hl, psi, if_neg hm] at h1 h2
  refine absurd (cov_one ho fun g => ?_) (not_le.2 h1)
  obtain ⟨m', h3, h4, h5⟩ := step ⟨L - 1, by omega⟩ (all _ (by omega)) g
  have : s.idx = IH rI ω m' := funext fun i => h4 i (by have := i.2; simp only; omega)
  refine ⟨ω (.dm m'), this ▸ mem_Dl ω ms h3, ?_⟩
  rw [h2, h5]; simp only [dH, if_neg hl]
end Tree
end PlainSigFloors
