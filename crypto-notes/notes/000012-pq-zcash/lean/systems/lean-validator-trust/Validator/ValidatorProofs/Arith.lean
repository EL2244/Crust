import Validator.ValidatorProofs.Grid
import Validator.ValidatorProofs.Sym
import Validator.ValidatorProofs.Const
import Validator.ValidatorProofs.Kec
import Validator.ValidatorParts.Pubs
/-! The inner argument of the layout protocol that well-ranged tables define, for a statement and ports. -/
open Polynomial Finset ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ByteValidator
def ze (i : ℕ) : F := ZE[i]!
/-- The low 128 bits of w as an element; part v of 512 bits; patterns applied to a row. -/
def img (w : ℕ) : F := ∑ b ∈ range 128, if w.testBit b then ze b else 0
def gd (v w : ℕ) : F := ∑ j ∈ range 16, ∑ u ∈ range 8, if w.testBit (64 * u + 16 * v + j) then ze (8 * j + u) else 0
def patL (l : List Piece) (v : ℕ) (x : ℕ → F) : F := ∑ j ∈ range 16, ∑ u ∈ range 8, ze (8 * j + u) * ((srcs l (64 * u + 16 * v + j)).map x).sum
def patX (l : List Piece) (x : ℕ → F) : F := ∑ b ∈ range 128, ze b * ((srcs l b).map x).sum
def rcw {R : Type} [Zero R] [One R] (k n : ℕ) : R := if ubit RC[3 * (k % 4) + n / 64]! (n % 64) then 1 else 0
noncomputable def mono (n : ℕ) (s : List ℕ) : Fin (n + 1) →₀ ℕ := (s.map fun i => Finsupp.single (Fin.ofNat _ i) 1).sum
theorem monv_mono (n s) (l : Fin (n + 1) → F) : monv (mono n s) l = (s.map fun i => l (Fin.ofNat _ i)).prod := by
  induction s with
  | nil => simp [mono, monv]
  | cons i s ih => rw [List.map_cons, List.prod_cons, ← ih]; simp [mono, monv, Finsupp.prod_add_index', pow_add]
theorem mono_deg (n s) : (mono n s).sum (fun _ k => k) = s.length := by
  induction s with
  | nil => simp [mono]
  | cons i s ih => rw [List.length_cons, ← ih]; simp [mono, Finsupp.sum_add_index', add_comm]
theorem mono_mem {n s} (h : ∀ i ∈ s, i ≤ n) {i} (hi : i ≤ n) : mono n s (Fin.ofNat _ i) ≠ 0 ↔ i ∈ s := by
  induction s with
  | nil => simp [mono]
  | cons j s ih =>
    have := h j (.head _)
    rw [List.mem_cons, ← ih fun i m => h i (.tail _ m), mono, List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ← mono]
    simp only [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le this), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)]
    split <;> omega
theorem all_get {α : Type} [Inhabited α] {a : Array α} {p : α → Bool} (h : a.all p = true) (d : p default = true) (i : ℕ) : p a[i]! = true := by
  by_cases l : i < a.size
  · rw [getElem!_pos a i l]; exact Array.all_eq_true.mp h i l
  · rw [getElem!_neg a i l]; exact d
section
variable {E : Type} [Field E]
theorem fil (M : ℕ) : Fil fun d (f : E → E) => PD (d * M) f :=
  ⟨fun h l => h.mono (Nat.mul_le_mul_right _ l), PD.add, fun a b => (a.mul b).mono (add_mul _ _ _).ge, fun k => PD.const _ (k : E)⟩
theorem dg_lin {f : (ℕ → E) → E} (h : ∀ M (x : E → ℕ → E), (∀ n, PD M (x · n)) → PD M fun z => f (x z)) : Dg 4 fun x _ => f x :=
  fun M x _ a _ => (h M x a).mono (by omega)
theorem dg_Sym (kp) (ze : ℕ → E) (a y v) : Dg 4 fun w c => a * Sym kp ze w c y v := fun M w c hw hc => by
  refine ((PD.const 0 a).mul ?_).mono (zero_add _).le
  have := (fil M).Sym kp (ze := fun n _ => ze n) (x := fun n z => w z n) (c := fun n z => c z n) (fun _ => PD.const _ _)
    (fun n => (hw n).mono (by omega)) (fun n => (hc n).mono (by omega)) y v
  rwa [show Sym kp (fun n _ => ze n) (fun n z => w z n) (fun n z => c z n) y v = fun r => Sym kp ze (w r) (c r) y v from
    _root_.funext fun r => map_Sym kp (fun n _ => ze n) (fun n z => w z n) (fun n z => c z n) (Pi.evalRingHom (fun _ => E) r) y v] at this
theorem pd_src {M} {w : E → ℕ → E} (h : ∀ n, PD M (w · n)) (c : E) (l : List ℕ) : PD M fun z => c * (l.map (w z)).sum :=
  ((PD.const 0 c).mul (Grid.pd_list (f := fun n z => w z n) l fun n _ => h n)).mono (by omega)
end
namespace Tables
variable (T : Tables) (x : Stmt) (po : ℕ)
/-- Equations: (h, a, to, pl, part), or a cross equation. -/
abbrev I := (Fin T.be × Fin 64 × Fin 32 × Fin 16 × Fin 4) ⊕ Fin T.ne
def vars : T.I → List ℕ
  | .inl (h, a, t, p, v) => [a, 64 + v, 68 + p, 192 + h, 224 + 32 * T.c h a + t]
  | .inr e => [128 + e % 64, 480 + e / 64]
abbrev Tm := Cel × ((ℕ → F) → (ℕ → F) → F)
noncomputable def tmL (h a t p v : ℕ) : List Tm :=
  (T.lc (T.c h a) t p).T.map (fun z : TT => (((a, z.i, 4 * h + z.s), fun w c => ze z.sh * Sym kp ze w c z.y v) : Tm)) ++
  ((T.lc (T.c h a) t p).L.map (fun z : TL => (((a, z.i, 4 * h + z.s), fun w _ => patL T.lp[z.pat]! v w) : Tm)) ++
  (T.P[64 * h + a]!.filter fun z : TP => z.to = t ∧ z.pl = p).map fun z : TP => (((a, z.i, 4 * h + z.s),
    fun w _ => ∑ i ∈ range T.TN, gd v (T.tw x z.f i) * w (64 + i)) : Tm))
def tmX (e : ℕ) : List Tm :=
  (T.E[e]!.E.filter fun z : TE => !z.byp || x.p = 1).map fun z : TE => (((z.a, z.i, 4 * z.h + z.s), fun w _ => patX T.xp[z.pat]! w) : Tm)
noncomputable def tm : T.I → List Tm
  | .inl (h, a, t, p, v) => T.tmL x h a t p v
  | .inr e => T.tmX x e
def y : T.I → F
  | .inl (h, a, t, p, v) => gd v (T.lc (T.c h a) t p).C
  | .inr e => let q := T.E[e.1]!
    (q.pub.map fun i => img (val x.pubs >>> (128 * i))).sum + ((q.port.map fun i => img (po >>> (128 * i))).sum + img q.k)
def cel (j : Fin T.nw) (a : Fin 64) : Option Cel := if 56 ≤ j.1 ∧ j - 56 < T.g.size then some (a, T.g[j.1 - 56]! % 32, T.g[j.1 - 56]! / 32) else none
def wd (u : ℕ) (j : Fin T.nw) (a : Fin 64) : F := (wideIx (j + 8) a).elim 0 fun i => if i / 128 = u then ze (i % 128) else 0
structure Ok : Prop where
  n : 0 < T.be ∧ T.be ≤ 32 ∧ T.TN ≤ 1600 ∧ 64 + T.g.size ≤ 64 * T.NB ∧ T.NB ≤ 32 ∧ T.nv ≤ 2044 ∧ T.nO ≤ T.g.size
  cl : ∀ h a, T.c h a < 8
  g : ∀ k : ℕ, T.g[k]! < 128 * T.be
  lp : ∀ k : ℕ, ∀ p ∈ T.lp[k]!, p.s + p.n ≤ 1664 ∧ 0 < p.n
  xp : ∀ k : ℕ, ∀ p ∈ T.xp[k]!, p.s + p.n ≤ 1664 ∧ 0 < p.n
  tt : ∀ c t p, ∀ z ∈ (T.lc c t p).T, z.i < 32 ∧ z.s < 4 ∧ z.y < 28 ∧ z.sh < 128
  tl : ∀ c t p, ∀ z ∈ (T.lc c t p).L, z.i < 32 ∧ z.s < 4 ∧ z.pat < T.lp.size
  tp : ∀ k : ℕ, ∀ z ∈ T.P[k]!, z.i < 32 ∧ z.s < 4 ∧ z.to < 32 ∧ z.pl < 16 ∧ z.f < T.K
  te : ∀ k : ℕ, (∀ z ∈ T.E[k]!.E, z.h < T.be ∧ z.a < 64 ∧ z.i < 32 ∧ z.s < 4 ∧ z.pat < T.xp.size) ∧ (∀ i ∈ T.E[k]!.pub, i < 33) ∧
    ∀ i ∈ T.E[k]!.port, i < T.NPW
theorem ok_of (h : T.ok = true) : T.Ok := by
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d, d'⟩, e⟩, f⟩, g⟩ := h
  simp only [decide_eq_true_eq] at a
  refine ⟨by omega, fun _ _ => of_decide_eq_true (all_get b rfl _), fun k => by simpa using all_get c (by simp; omega) k,
    fun k => by simpa [okP] using all_get d rfl k, fun k => by simpa [okP] using all_get d' rfl k, fun c t p => ?_, fun c t p => ?_,
    fun k => by simpa [and_assoc] using all_get f rfl k, fun k => by simpa [and_assoc] using all_get g rfl k⟩ <;>
  · have := all_get e rfl (512 * c + 16 * t + p)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at this
    first | exact this.1 | exact this.2
variable {T} (k : T.Ok)
include k in
theorem monos : Monos (fun ι => mono (480 + T.ne / 64) (T.vars ι)) 8 := by
  have b := k.n.2.1
  have r : ∀ ι, ∀ i ∈ T.vars ι, i ≤ 480 + T.ne / 64 := by
    rintro (⟨h, a, t, p, v⟩ | e) <;> simp only [vars, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · have := k.cl h a; omega
    · omega
  refine ⟨fun ι ι' e => ?_, fun ι e => ?_, fun ι => (mono_deg _ _).trans_le ?_⟩
  · have m : ∀ i ∈ T.vars ι, i ∈ T.vars ι' := fun i m =>
      (mono_mem (r _) (r _ _ m)).mp (DFunLike.congr_fun e _ ▸ (mono_mem (r _) (r _ _ m)).mpr m)
    revert m
    rcases ι with ⟨h, a, t, p, v⟩ | n <;> rcases ι' with ⟨h', a', t', p', v'⟩ | n' <;>
      simp only [vars, List.not_mem_nil, List.mem_cons, or_false, Sum.inl.injEq, forall_eq_or_imp, forall_eq,
        Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, imp_false]
    · omega
    · omega
    · have := k.cl h' a'; omega
    · omega
  · have := mono_deg (480 + T.ne / 64) (T.vars ι)
    rw [e] at this
    rcases ι with ⟨h, a, t, p, v⟩ | n <;> simp [vars] at this
  · rcases ι with ⟨h, a, t, p, v⟩ | n <;> simp [vars]
noncomputable def grid : Grid F (Fin T.nw) (Fin 64) T.I (Fin T.nv) 8 where
  pt := wt
  m := 4 * T.be
  m2 := by have := k.n.1; omega
  inj i (h : i < _) j (g : j < _) := have := k.n.2.1; wt_inj (by omega) (by omega)
  ent n := (entIx n).elim 0 (cf F)
  ent0 := (cf F)
  rc := rcw
  tm := T.tm x
  ok := by
    rintro (⟨h, a, t, p, v⟩ | e) <;> simp only [tm, tmL, tmX, List.forall_mem_append, List.forall_mem_map, List.mem_filter]
    · exact ⟨fun z m => ⟨by have := k.tt _ _ _ z m; omega, dg_Sym _ _ _ _ _⟩,
        fun z m => ⟨by have := k.tl _ _ _ z m; omega, dg_lin fun M w hw => PD.sum _ fun _ _ => PD.sum _ fun _ _ => pd_src hw _ _⟩,
        fun z m => ⟨by have := k.tp _ z m.1; omega, dg_lin fun M w hw => PD.sum _ fun _ _ => ((PD.const 0 _).mul (hw _)).mono (by omega)⟩⟩
    · exact fun z m => ⟨by have := (k.te _).1 z m.1; omega, dg_lin fun M w hw => PD.sum _ fun _ _ => pd_src hw _ _⟩
  cel := T.cel
  cel_ok j a c e := by
    have := k.g (j.1 - 56)
    unfold cel at e; split at e <;> cases e
    exact ⟨a.2, by simp only; omega, by simp only; omega⟩
  wd := T.wd
  y := T.y x po
  lam ι := mono (480 + T.ne / 64) (T.vars ι)
  monos := monos k
/-- **The inner argument.** Rows: slot j + 8, component 16p + a; coins: the words of the second answer; po: the ports as one number. -/
noncomputable def inner : Inner F2 F (Fin T.nw) (Fin 64) T.I (Fin T.nv) 8 := (grid x po k).inner F2
end Tables
end ByteValidator
