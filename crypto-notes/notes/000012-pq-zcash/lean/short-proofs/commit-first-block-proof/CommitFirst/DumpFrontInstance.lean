import CommitFirst.GenericFront
import CommitFirst.FrontRowPacking
/-! Soundness on the dump: the front's tree for (b, B), with RelF as its relation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace CommitFirst
open TowerField RowChecker CompiledCircuits LayoutChecks Finset Polynomial SampledLists SampledLists.Pt SampledLists.MaskedFront SampledLists.FlatSoundness
abbrev Nu (k : ℕ) := Cube k ≃ Fin (2 ^ k)
/-- what the dump does not fix: bit orders, coin names, the basis X^z, th -/
structure Ax (E : Type) [Field E] [Algebra (ZMod 2) E] (l hc : ℕ) where
  nI : Nu l
  nK : Nu 8
  nH : Nu 12
  nF : Nu 2
  nU : Nu 8
  nC : Nu hc
  ns : ℕ
  nm : Nm l 8 ↪ Fin ns × Fin 8
  bX : ℕ → E
  ind : LinearIndependent (ZMod 2) fun z : Fin 64 => bX z
  th : E
  hth : th ^ 64 = th ^ 4 + th ^ 3 + th + 1
variable {E : Type} [Field E] [Fintype E] [Algebra (ZMod 2) E] {hc k : ℕ}
/-- a table on a cube as a function of numbers, 0 outside -/
def atN (N : Nu k) (f : Cube k → E) (i : ℕ) : E := if h : i < 2 ^ k then f (N.symm ⟨i, h⟩) else 0
lemma atN_N (N : Nu k) (f : Cube k → E) (c) : atN N f (N c) = f c := by simp [atN]
lemma atN_big (N : Nu k) (f : Cube k → E) (i) (h : 2 ^ k ≤ i) : atN N f i = 0 := dif_neg (by omega)
lemma sumN (N : Nu k) (F : ℕ → E) : ∑ c, F (N c) = ∑ i ∈ range (2 ^ k), F i :=
  (N.sum_comp fun i => F i).trans (Fin.sum_univ_eq_sum_range F _)
lemma allN (N : Nu k) (P : ℕ → Prop) : (∀ c, P (N c)) ↔ ∀ I < 2 ^ k, P I :=
  ⟨fun h I e => by simpa using h (N.symm ⟨I, e⟩), fun h c => h _ (N c).2⟩
lemma hot {n} (F : ℕ → E) (i) (h : n ≤ i → F i = 0) : (∑ c ∈ range n, if i = c then F c else 0) = F i := by
  rw [sum_ite_eq]; split_ifs with c; exacts [rfl, (h (by simpa using c)).symm]
lemma sum_list {α I : Type} [Fintype I] (l : List α) (f : α → I → E) : ∑ i, (l.map (f · i)).sum = (l.map fun x => ∑ i, f x i).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

variable (b : ByteArray) (B : DB) (Cn : ℕ) (lk : ℕ → ℕ × ℕ) (a : Ax E B.d.NI hc)
namespace Ax
variable {B}
def pos (u : Cube 12) (i : Fin 3) : ℕ := 4096 * i + a.nH u
def atP (f : Cube 12 → Fin 3 → E) (p : ℕ) : E := if h : p / 4096 < 3 then atN a.nH (f · ⟨_, h⟩) (p % 4096) else 0
variable (t : Wg E B.d.NI 12 3 2)
def eq : ℕ → E := atN a.nI (ten eqw t.r)
def W : ℕ → ℕ → E := wN b B (pullA b B (a.atP t.wa) (a.atP t.wb) (a.atP t.wc)) (a.th ^ ·)
def Gs : List (ℕ × E) := Ge B (io a.th) t.η (a.eq t) (atN a.nF t.wf) (csN (a.atP t.wa) (a.atP t.wb) (a.atP t.wc)) (a.W b t)
def Ts : List (ℕ × ℕ × E) := Te B Cn lk (a.eq t) (a.Gs b t)
/-- the front of the protocol on the dump; x = the four public words -/
noncomputable def fr (x : ℕ → K) : Fr E (Fin B.d.RD) (Fin 64) B.d.NI 12 3 8 2 8 hc where
  g0 := 8
  ns := a.ns
  dq := 2
  dS := 4
  nm := a.nm
  ε0 := 10 / Fintype.card E
  ε1 := 4 / Fintype.card E
  εt := 4 / Fintype.card E
  m := X ^ 3 + X + 1
  U c η u i := Upos (atN a.nK (ten tw fun j => c (.inl (.inr j)))) (η ^ ·) a.bX (a.th ^ ·) (c (.inr false)) (c (.inr true)) (a.pos u i)
  μ I u i := mu b B (a.nI I) (a.pos u i / 64)
  pub i := io a.th (x (a.nF i))
  w t u z := a.W b t (a.nU u) z
  k t u z := (B.d.CN.map fun x => if x.1 / 65536 = (a.nU u).1 then a.eq t (x.1 % 65536) * tE ((BitVec.ofNat 64 x.2).getLsbD z) else 0).sum
  g t u c := ((a.Ts b Cn lk t).map fun e => if e.1 = (a.nU u).1 ∧ e.2.1 / 1024 = (a.nC c.1).1 ∧ e.2.1 % 1024 = c.2.1 then e.2.2 else 0).sum
  g1 t := gOne Cn (a.Gs b t)
def bit (cel : ℕ → K) (c : Cube hc × Fin B.d.RD) (z : Fin 64) : E := tE ((cel (1024 * a.nC c.1 + c.2)).getLsbD z)

lemma atP_pos (f u i) : a.atP f (a.pos u i) = f u i := by
  have : (a.nH u : ℕ) < 4096 := (a.nH u).2
  have e1 : a.pos u i / 4096 = i := by unfold pos; omega
  have e2 : a.pos u i % 4096 = a.nH u := by unfold pos; omega
  simp only [atP, e1, e2, i.2, dif_pos, atN_N]
lemma sum_pos (F : ℕ → E) : ∑ u, ∑ i, F (a.pos u i) = ∑ p ∈ range 12288, F p := by
  rw [sum_comm, show 12288 = 4096 * 3 from rfl, sum_blk, ← Fin.sum_univ_eq_sum_range fun k => ∑ z ∈ range 4096, F (4096 * k + z)]
  exact sum_congr rfl fun i _ => sumN a.nH fun z => F (4096 * i + z)
variable (x : ℕ → K)
lemma k_sum (F : ℕ → ℕ → E) (hF : ∀ u z, 256 ≤ u → F u z = 0) : ∑ u, ∑ z : Fin 64, (a.fr b Cn lk x).k t u z * F (a.nU u) z =
    (B.d.CN.map fun x => a.eq t (x.1 % 65536) * dotB (F (x.1 / 65536)) (.ofNat 64 x.2)).sum := by
  simp only [fr, ← List.sum_map_mul_right, sum_list]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  rw [sum_comm, dotB_eq, mul_sum, ← Fin.sum_univ_eq_sum_range fun z => _ * (F _ z * _)]
  refine sum_congr rfl fun z _ => ?_
  simp only [ite_mul, zero_mul]
  rw [sumN a.nU fun u => if _ = u then _ * F u z else 0, hot (fun u => _ * F u z) _ fun h => by rw [hF _ _ h, mul_zero]]
  ring
lemma g_sum (F : ℕ → ℕ → ℕ → E) (hF : ∀ u j, 256 ≤ u ∨ 2 ^ hc ≤ j / 1024 ∨ B.d.RD ≤ j % 1024 → F u (j / 1024) (j % 1024) = 0) :
    ∑ u, ∑ c, (a.fr b Cn lk x).g t u c * F (a.nU u) (a.nC c.1) c.2 =
    ((a.Ts b Cn lk t).map fun e => e.2.2 * F e.1 (e.2.1 / 1024) (e.2.1 % 1024)).sum := by
  simp only [fr, ← List.sum_map_mul_right, sum_list]
  refine congrArg _ (List.map_congr_left fun e _ => ?_)
  by_cases h : e.1 < 2 ^ 8 ∧ e.2.1 / 1024 < 2 ^ hc ∧ e.2.1 % 1024 < B.d.RD
  · rw [Fintype.sum_eq_single (a.nU.symm ⟨_, h.1⟩) fun u n => sum_eq_zero fun c _ => by
        rw [if_neg fun z => n (a.nU.eq_symm_apply.2 (Fin.ext z.1.symm)), zero_mul],
      Fintype.sum_eq_single (a.nC.symm ⟨_, h.2.1⟩, ⟨_, h.2.2⟩) fun c n => by
        rw [if_neg fun z => n (Prod.ext (a.nC.eq_symm_apply.2 (Fin.ext z.2.1.symm)) (Fin.ext z.2.2.symm)), zero_mul]]
    simp
  · rw [hF _ _ (by omega), mul_zero]
    exact sum_eq_zero fun u _ => sum_eq_zero fun c _ => by
      rw [if_neg fun z => h (by rw [z.1, z.2.1, z.2.2]; exact ⟨(a.nU u).2, (a.nC c.1).2, c.2.2⟩), zero_mul]
lemma W_big (u z) (h : 256 ≤ u) : a.W b t u z = 0 := by
  rw [W, wN, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! the tree's values are those of the executable front -/
theorem ee_exe (y z) : (a.fr b Cn lk x).ee t y z = eeN (atN a.nU (ten twi y)) (a.W b t) z := by
  rw [eeN, lsum, show 256 = 2 ^ 8 from rfl, ← sumN a.nU fun u => atN a.nU (ten twi y) u * a.W b t u z]; simp only [atN_N]; rfl
theorem kc_exe (y) : (a.fr b Cn lk x).kc t y = kcN B (a.eq t) (atN a.nU (ten tw y)) (eeN (atN a.nU (ten twi y)) (a.W b t)) := by
  have := a.k_sum b Cn lk t x (fun u z => atN a.nU (ten tw y) u * eeN (atN a.nU (ten twi y)) (a.W b t) z)
    fun u z h => by rw [atN_big _ _ _ h, zero_mul]
  simp only [atN_N, dotB_eq, mul_assoc, ← mul_sum] at this
  simp only [Fr.kc, ee_exe, kcN, dotB_eq, mul_left_comm (atN _ _ _), ← this]
  simp only [mul_sum, mul_left_comm]
theorem Ap_exe (y y') (r : Fin B.d.RD) : (a.fr b Cn lk x).Ap t y y' r =
    (apA (atN a.nU (ten tw y)) (atN a.nC (ten twi y')) (a.Ts b Cn lk t)).getD r 0 := by
  have := a.g_sum b Cn lk t x (fun u c s => if r.1 = s then atN a.nC (ten twi y') c * atN a.nU (ten tw y) u else 0) fun u j h => by
    split_ifs with e
    · rcases h with h | h | h
      exacts [by rw [atN_big a.nU _ _ h, mul_zero], by rw [atN_big _ _ _ h, zero_mul], absurd r.2 (by omega)]
    · rfl
  simp only [atN_N, Fintype.sum_prod_type, Fin.val_inj, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true] at this
  rw [apA_get, Fr.Ap]
  refine Eq.trans ?_ (this.trans (congrArg _ (List.map_congr_left fun e _ => by split_ifs <;> ring)))
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma ok : (a.fr b Cn lk x).OK := by
  have d : (X ^ 3 + X + 1 : E[X]).natDegree = 3 := by compute_degree!
  refine ⟨a.nm.injective, ?_, le_rfl, ?_, show Monic (X ^ 3 + X + 1 : E[X]) by monicity!, (by norm_num : 0 < 3).trans_eq d.symm, congrArg (· + 2) d⟩
  · show ((8 : ℕ) : ℚ) / _ ≤ 10 / _; gcongr; norm_num
  · show (((2 : ℕ) : ℚ) + 1) / _ ≤ 4 / _; gcongr; norm_num
variable {b Cn lk} (w : Wf B Cn) (g : gwF b B.d = true) (cel : ℕ → K)
include w
lemma rel_iff (hl : lkOk B lk = true) : (((fun I j => EN b B Cn (vOf Cn lk cel) a.bX (a.nI I) (a.nK j)) = 0 ∧
      ∀ I j, X ^ 3 + X + 1 ∣ GlN b B Cn (vOf Cn lk cel) a.th (a.nI I) (a.nK j)) ∧
    (fun i => io a.th (lcv (vOf Cn lk cel) (G B.d 3 (a.nF i) 0)).c0) = fun i => io a.th (x (a.nF i))) ↔
    RelF b B Cn (vOf Cn lk cel) x := by
  simp only [funext_iff, Pi.zero_apply, pub_iff _ a.hth w, fun I => allN a.nK fun j => EN b B Cn (vOf Cn lk cel) a.bX I j = 0,
    fun I => allN a.nK fun j => X ^ 3 + X + 1 ∣ GlN b B Cn (vOf Cn lk cel) a.th I j]
  simp only [Nat.reducePow, EN_zero b B Cn _ _ a.ind, Gl_iff b _ a.hth w]
  refine ⟨fun h => ⟨if_pos rfl, fun q m => ?_, (allN a.nI _).1 h.1.1, (allN a.nI _).1 h.1.2, (allN a.nF _).1 h.2⟩,
    fun h => ⟨⟨(allN a.nI _).2 h.gates, (allN a.nI _).2 h.glue⟩, (allN a.nF _).2 h.pub⟩⟩
  have := w.bt q m
  rw [vOf, vOf, if_neg (by omega), if_pos this.1, if_neg (by omega), if_neg (by omega),
    of_decide_eq_true (List.all_eq_true.1 hl q m), Nat.mod_eq_of_lt this.2.2]
include g
lemma wires (hs : ∀ j, 2 ^ hc ≤ j / 1024 ∨ B.d.RD ≤ j % 1024 → cel j = 0#64) : (a.fr b Cn lk x).Wires (a.bit cel)
    (fun I j => EN b B Cn (vOf Cn lk cel) a.bX (a.nI I) (a.nK j)) (fun I j => GlN b B Cn (vOf Cn lk cel) a.th (a.nI I) (a.nK j))
    fun i => io a.th (lcv (vOf Cn lk cel) (G B.d 3 (a.nF i) 0)).c0 := by
  obtain ⟨g1, g2⟩ := gw_of b B g
  let T := fun η k I u i => tab b B Cn a.th η (vOf Cn lk cel) k (a.nI I) (a.pos u i)
  refine ⟨fun η => ⟨T η 0, T η 1, T η 2, fun c I => ?_, ?_⟩, fun _ _ => GlN_deg ..⟩
  · refine (a.sum_pos _).trans ((start b B Cn _ a.th a.bX g2 _ _ _ η _).trans ((sumN a.nK _).symm.trans ?_))
    simp only [atN_N]
  rintro t rfl
  have := transp b lk cel a.th t.η w e2 a.hth (a.eq t) (atN a.nF t.wf) (atN_big a.nI _) (atN_big a.nF _) g1
    (a.atP t.wa) (a.atP t.wb) (a.atP t.wc)
  simp only [← a.sum_pos, atP_pos] at this
  rw [← sumN a.nI, show 4 = 2 ^ 2 from rfl, ← sumN a.nF fun i => atN a.nF t.wf i * _] at this
  simp only [eq, atN_N] at this
  refine Eq.trans ?_ this.symm
  have gs := a.g_sum b Cn lk t x (fun u c r => dotB (a.W b t u) (cel (1024 * c + r))) fun u j h => by
    rw [Nat.div_add_mod]
    rcases h with h | h
    exacts [by simp [dotB_eq, a.W_big b t _ _ h], by rw [hs j h, dotB_zero]]
  simp only [Nat.div_add_mod] at gs
  simp only [Fr.t3, add_mul, sum_add_distrib]
  refine congrArg₂ _ (congrArg₂ _ (a.k_sum b Cn lk t x _ (a.W_big b t)) (Eq.trans (sum_congr rfl fun u _ => ?_) gs)) rfl
  simp only [sum_mul, dotB_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← Fin.sum_univ_eq_sum_range fun z => _ * (a.W b t _ z * _)]
  exact sum_congr rfl fun z _ => mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _)
end Ax

/-- **Soundness on the dump**: sound and complete for RelF; labels 10, 4, 2 over |E|. -/
theorem front_dump {b B Cn lk r0} (a : Ax E B.d.NI hc) (w : wfF B Cn r0 = true) (g : gwF b B.d = true) (hl : lkOk B lk = true)
    (x cel : ℕ → K) (hs : ∀ j, 2 ^ hc ≤ j / 1024 ∨ B.d.RD ≤ j % 1024 → cel j = 0#64) :
    Holds (fun o => ¬ RelF b B Cn (vOf Cn lk cel) x → o.ok → o.v ≠ o.tv (a.bit cel)) (a.fr b Cn lk x).run ∧
    (RelF b B Cn (vOf Cn lk cel) x → Wins (fun o => o.ok → o.v = o.tv (a.bit cel)) (a.fr b Cn lk x).run) ∧
    ∀ S, (∀ d ∈ [(10 : ℚ), 4, 2], d / Fintype.card E ∈ S) → LabS S (a.fr b Cn lk x).run :=
  have w := wf_of B Cn w
  ⟨front_holds (a.ok b Cn lk x) (a.wires x w g cel hs) (a.rel_iff x w cel hl).1,
    fun h => (front (a.ok b Cn lk x) (a.wires x w g cel hs)).2 ((a.rel_iff x w cel hl).2 h),
    fun S h => Fr.lab _ (by simpa [Ax.fr, and_comm, and_assoc, and_left_comm] using h)⟩
end CommitFirst
#print axioms CommitFirst.front_dump
#print axioms CommitFirst.Ax.Ap_exe
#print axioms CommitFirst.Ax.kc_exe
