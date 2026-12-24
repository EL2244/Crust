import Validator.ValidatorProofs.FieldLayout
import LayoutProtocol.HonestProverDefs
/-! The inner argument of the tables is that of an Arith, and the built slots are a Plan. -/
open Polynomial Finset ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
section
variable {E : Type} [Field E]
def Mv (d : ℕ) (f : (ℕ → E) → (ℕ → E) → E) : Prop := ∃ P : MvPolynomial (ℕ ⊕ ℕ) E, P.totalDegree ≤ d ∧ ∀ x c, MvPolynomial.eval (Sum.elim x c) P = f x c
theorem Mv.const (a : E) : Mv 0 fun _ _ => a := ⟨.C a, (MvPolynomial.totalDegree_C a).le, fun _ _ => MvPolynomial.eval_C a⟩
theorem mvFil : Fil (Mv (E := E)) := ⟨fun ⟨P, a, b⟩ l => ⟨P, a.trans l, b⟩, fun ⟨P, a, b⟩ ⟨Q, c, d⟩ => ⟨P + Q, (P.totalDegree_add Q).trans (max_le a c),
  fun x y => by rw [map_add, b, d]; rfl⟩, fun ⟨P, a, b⟩ ⟨Q, c, d⟩ => ⟨P * Q, (P.totalDegree_mul Q).trans (add_le_add a c), fun x y => by rw [map_mul, b, d]; rfl⟩,
  fun k => Mv.const (k : E)⟩
theorem Mv.var (n : ℕ ⊕ ℕ) : Mv (E := E) 1 fun x c => Sum.elim x c n := ⟨.X n, (MvPolynomial.totalDegree_X n).le, fun _ _ => MvPolynomial.eval_X n⟩
theorem Mv.sum {d} (s : Finset ℕ) {f : ℕ → (ℕ → E) → (ℕ → E) → E} (h : ∀ i, Mv d (f i)) : Mv d fun x c => ∑ i ∈ s, f i x c :=
  (mvFil.sum s fun i _ => h i).imp fun _ p => ⟨p.1, fun x c => (p.2 x c).trans (by simp only [Finset.sum_apply])⟩
theorem Mv.ent (a : E) (n) : Mv 4 fun x _ => a * x n := mvFil.mono (mvFil.cmul (Mv.const a) (Mv.var (.inl n))) (by omega)
theorem Mv.src (a : E) : ∀ l : List ℕ, Mv 4 fun x _ => a * (l.map x).sum
  | [] => mvFil.mono (Mv.const (a * 0)) (by omega)
  | n :: l => (mvFil.add (Mv.ent a n) (Mv.src a l)).imp fun _ p => ⟨p.1, fun x c => (p.2 x c).trans (mul_add ..).symm⟩
theorem Mv.sym (kp) (ze : ℕ → E) (a y v) : Mv 4 fun w c => a * Sym kp ze w c y v :=
  (mvFil.cmul (Mv.const a) (mvFil.Sym kp (fun n => Mv.const (ze n)) (fun n => Mv.var (.inl n)) (fun n => Mv.var (.inr n)) y v)).imp fun _ p =>
    ⟨p.1, fun x c => (p.2 x c).trans (congrArg (a * ·) (by
      exact map_Sym (R := (ℕ → E) → (ℕ → E) → E) kp (fun n _ _ => ze n) (fun n x _ => x n) (fun n _ c => c n)
        ((Pi.evalRingHom (fun _ => E) c).comp (Pi.evalRingHom (fun _ => (ℕ → E) → E) x)) y v))⟩
end
namespace Grid
variable {F E W J I V Bx : Type} [Field F] [Field E] [Algebra F E] [Fintype W] [Fintype J] [Fintype I] [Fintype Bx] {dl : ℕ} (G : Grid E W J I V dl)
def P3 (c : Cel) : E × E × E := (G.pt c.1, G.pt c.2.1, G.pt c.2.2)
abbrev In (c : Cel) : Prop := c.1 < 64 ∧ c.2.1 < 32 ∧ c.2.2 < G.m
theorem injn (i) : Set.InjOn G.pt (range (G.n i)) := G.inj.mono fun x h => (mem_range.1 h).trans_le (by fin_cases i <;> simp [n]; all_goals omega)
theorem inj' {a b} (p : a < 64 + G.m) (q : b < 64 + G.m) : G.pt a = G.pt b → a = b := G.inj p q
theorem mem_D (i) {k} (h : k < G.n i) : G.pt k ∈ G.D i := mem_image_of_mem _ (mem_range.2 h)
theorem card_D (i) : #(G.D i) = G.n i := (card_image_of_injOn (G.injn i)).trans (card_range _)
theorem erase_D (i) {k} (h : k < G.n i) : (G.D i).erase (G.pt k) = ((range (G.n i)).erase k).image G.pt := by
  ext x; simp only [D, mem_erase, mem_image]
  exact ⟨fun ⟨a, j, m, e⟩ => ⟨j, ⟨fun q => a (q ▸ e.symm), m⟩, e⟩, fun ⟨j, ⟨a, m⟩, e⟩ => ⟨fun q => a (G.injn i m (mem_range.2 h) (e.trans q)), j, m, e⟩⟩
theorem P3_inj {c d} (a : G.In c) (b : G.In d) (e : G.P3 c = G.P3 d) : c = d := by
  simp only [P3, Prod.mk.injEq] at e
  exact Prod.ext (G.inj' (by omega) (by omega) e.1) (Prod.ext (G.inj' (by omega) (by omega) e.2.1)
    (G.inj' (by omega) (by omega) e.2.2))
variable (mv : ∀ ι, ∀ t ∈ G.tm ι, Mv 4 t.2) (ζ : Bx → E) (ws : ℕ → Bx → W × J) (en : ℕ → E[X] →ₗ[E] E)
noncomputable def arith : Arith E W J I V ℕ ℕ (Σ ι, Fin (G.tm ι).length) Bx dl where
  D := G.D
  three i := by have := G.m2; rw [card_D]; fin_cases i <;> simp [n]; omega
  ν := G.pt G.m
  hν := mem_image_of_mem _ (mem_range.2 G.m.lt_succ_self)
  o _ := G.pt 0
  ho i := mem_image_of_mem _ (mem_range.2 (by fin_cases i <;> simp [n]))
  cell p := if h : ∃ q : W × J, (G.cel q.1 q.2).map G.P3 = some p then some h.choose else none
  ζ := ζ
  wN := ws 0
  wQ0 := ws 1
  wQ a e := ws (2 + 5 * a + e)
  ent := en
  ent0 i d := G.ent0 (![0, 63, 94] i + d)
  S s := (mv s.1 _ (List.getElem_mem s.2.2)).choose
  S_deg s := (mv s.1 _ (List.getElem_mem s.2.2)).choose_spec.1
  c := G.cZ
  Γ ι p s := if s.1 = ι ∧ G.P3 (G.tm s.1)[s.2].1 = p then 1 else 0
  y := G.y
  lam := G.lam
  monos := G.monos
theorem Lg_D (i) {k} (h : k < G.n i) (z) : (G.arith mv ζ ws en).Lg i (G.pt k) z = Lg G.pt (G.n i) k z := by
  rw [Arith.Lg, Lg, Lagrange.basis, Lagrange.basis, show (G.arith mv ζ ws en).D = G.D from rfl, G.erase_D i h, prod_image ((G.injn i).mono (erase_subset _ _))]; rfl
theorem L3_P {c} (h : G.In c) (r) : (G.arith mv ζ ws en).L3 (G.P3 c) r = G.L3 c r := by
  rw [Arith.L3, Fin.prod_univ_three, mul_assoc]
  exact congrArg₂ _ (G.Lg_D mv ζ ws en 0 h.1 _) (congrArg₂ _ (G.Lg_D mv ζ ws en 1 h.2.1 _) (G.Lg_D mv ζ ws en 2 (h.2.2.trans G.m.lt_succ_self) _))
theorem sum_cells (f : E × E × E → E) : ∑ p ∈ (G.arith mv ζ ws en).cells, f p = ∑ a ∈ range 64, ∑ b ∈ range 32, ∑ c ∈ range G.m, f (G.P3 (a, b, c)) := by
  have : (G.D 2).erase (G.pt G.m) = (range G.m).image G.pt := (G.erase_D 2 G.m.lt_succ_self).trans (congrArg _ (by ext; simp [n]; omega))
  simp only [Arith.cells, arith, sum_product, this, G.sum_D, sum_image ((G.injn 2).mono (coe_subset.2 (range_mono G.m.le_succ)))]; rfl
theorem pick {c} (h : G.In c) (f : E × E × E → E) : ∑ p ∈ (G.arith mv ζ ws en).cells, (if G.P3 c = p then f p else 0) = f (G.P3 c) := by
  rw [sum_ite_eq, if_pos]
  rw [Arith.cells, mem_product, mem_product, mem_erase]
  exact ⟨G.mem_D 0 h.1, G.mem_D 1 h.2.1, fun e => h.2.2.ne (G.inj' (a := c.2.2) (b := G.m) (by omega) (by omega) e), G.mem_D 2 (h.2.2.trans G.m.lt_succ_self)⟩
theorem cZ_eq (r) : (G.arith mv ζ ws en).cZ r = G.cZ r := funext fun k => by
  have one : ∀ i z, ∑ a ∈ range (G.n i), Lg G.pt (G.n i) a z = 1 := fun i z => by
    simp only [Lg]; rw [← eval_finset_sum, Lagrange.sum_basis (G.injn i) ⟨0, mem_range.2 (by fin_cases i <;> simp [n])⟩, eval_one]
  rw [Arith.cZ, sum_cells, sum_congr rfl fun a p => sum_congr rfl fun b q => sum_congr rfl fun c u => by
    have h : G.In (a, b, c) := ⟨mem_range.1 p, mem_range.1 q, mem_range.1 u⟩
    rw [L3_P _ _ _ _ _ h, show (G.arith mv ζ ws en).c (G.P3 (a, b, c)) = G.rc c from (G.at_cell (F := E) 0 h).2, L3, mul_assoc, mul_assoc]]
  simp only [← mul_sum, ← sum_mul]
  rw [show ∑ a ∈ range 64, Lg G.pt 64 a r.1 = 1 from one 0 _, show ∑ a ∈ range 32, Lg G.pt 32 a r.2.1 = 1 from one 1 _, one_mul, one_mul, cZ]
theorem sum_sy (g : I → Cel × ((ℕ → E) → (ℕ → E) → E) → E) : ∑ s : Σ ι, Fin (G.tm ι).length, g s.1 (G.tm s.1)[s.2] = ∑ ι, ((G.tm ι).map (g ι)).sum := by
  rw [Fintype.sum_sigma]; exact sum_congr rfl fun ι _ => Fin.sum_univ_fun_getElem _ (g ι)
variable (one : ∀ q q' : W × J, ∀ c, G.cel q.1 q.2 = some c → G.cel q'.1 q'.2 = some c → q = q') (wd : ∀ u < 17, ∀ i j, G.wd u i j = ∑ b, if ws u b = (i, j) then ζ b else 0)
include one
theorem cell_iff (p q) : (G.arith mv ζ ws en).cell p = some q ↔ (G.cel q.1 q.2).map G.P3 = some p := by
  simp only [arith]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · split at e
    · rename_i h; exact Option.some.inj e ▸ h.choose_spec
    · cases e
  · have h : ∃ q : W × J, (G.cel q.1 q.2).map G.P3 = some p := ⟨q, e⟩
    obtain ⟨c, a, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨d, b, u⟩ := Option.map_eq_some_iff.1 h.choose_spec
    rw [dif_pos h, one h.choose q c (G.P3_inj (G.cel_ok _ _ _ b) (G.cel_ok _ _ _ a) u ▸ b) a]
include wd
theorem gives (bl : ∀ ι, ∀ t ∈ G.tm ι, ∀ v c, t.2 (en · v) c = t.2 (G.ent · v) c) : (G.arith mv ζ ws en).Gives (G.inner F) := by
  have S : ∀ v c s, (G.arith mv ζ ws en).sym v c s = (G.tm s.1)[s.2].2 (G.ent · v) c := fun v c s =>
    ((mv s.1 _ (List.getElem_mem s.2.2)).choose_spec.2 _ _).trans (bl _ _ (List.getElem_mem s.2.2) v c)
  have k : ∀ s : Σ ι, Fin (G.tm ι).length, G.In (G.tm s.1)[s.2].1 := fun s => (G.ok s.1 _ (List.getElem_mem s.2.2)).1
  have g : G.γ = (G.arith mv ζ ws en).γ := funext₃ fun r i j => by
    rw [γ, Arith.γ, wd 0 (by omega), show (G.arith mv ζ ws en).Lg 2 (G.arith mv ζ ws en).ν (co r 2) = _ from G.Lg_D mv ζ ws en 2 G.m.lt_succ_self _]
    refine congrArg₂ _ ?_ rfl
    simp only [G.cell_iff mv ζ ws en one]
    cases e : G.cel i j with
    | none => simp
    | some c => simp only [Option.map_some, Option.some.injEq, G.pick mv ζ ws en (G.cel_ok i j c e), G.L3_P mv ζ ws en (G.cel_ok i j c e), Option.elim]
  have g0 : G.γ0 = (G.arith mv ζ ws en).γ0 := funext₃ fun r i j => by
    rw [γ0, wd 1 (by omega), sum_congr rfl fun a _ => sum_congr rfl fun e _ => by rw [wd _ (by omega)]]; rfl
  have ψ : G.Ψ = (G.arith mv ζ ws en).Ψ := funext₂ fun r v => by
    have l := fun i z => G.Lg_D mv ζ ws en i (k := 0) (by fin_cases i <;> simp [n]) z
    rw [Arith.Ψ, Fin.sum_univ_three, show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide, show (univ : Finset (Fin 3)).erase 1 = {2, 0} by decide,
      show (univ : Finset (Fin 3)).erase 2 = {0, 1} by decide, prod_pair (by decide), prod_pair (by decide), prod_pair (by decide), add_assoc]
    simp only [show ∀ i, (G.arith mv ζ ws en).o i = G.pt 0 from fun _ => rfl, l, show (G.arith mv ζ ws en).D = G.D from rfl, card_D]
    simp only [arith, Matrix.cons_val_zero, zero_add]; rfl
  have f : G.fin = (G.arith mv ζ ws en).fin := funext₂ fun l r => funext₂ fun v v₀ => by
    rw [fin, Arith.fin, ψ, cZ_eq]
    simp only [← List.sum_map_mul_left]
    rw [← G.sum_sy fun ι t => monv (G.lam ι) l * (G.L3 t.1 r * t.2 (G.ent · v) (G.cZ r))]
    refine congrArg₂ _ (sum_congr rfl fun s _ => ?_) rfl
    rw [S, ← mul_assoc, mul_comm (monv _ _), ← G.L3_P mv ζ ws en (k s), ← G.pick mv ζ ws en (k s) fun p => (G.arith mv ζ ws en).L3 p r * monv (G.lam s.1) l]
    exact congrArg₂ _ (sum_congr rfl fun p _ => by simp [arith, ite_and]) rfl
  refine ⟨rfl, fun i => by rw [show (G.arith mv ζ ws en).D = G.D from rfl, card_D]; fin_cases i <;> rfl, rfl, rfl, funext₂ fun ι w => ?_, g, g0, f,
    fun w l r => by rw [← comb_γ, ← comb_γ0, ← g, ← g0, ← f]; rfl, fun w => by
      simp only [sum_product, ← comb_γ0, ← g0, ← ψ, inner, show (G.arith mv ζ ws en).D = G.D from rfl]⟩
  rw [Arith.lhs, sum_comm, sum_congr rfl (g := fun s => if s.1 = ι then (G.tm s.1)[s.2].2 (G.ent · (G.row w (G.tm s.1)[s.2].1)) (G.rc (G.tm s.1)[s.2].1.2.2) else 0) fun s _ => ?_,
    G.sum_sy fun ι' t => if ι' = ι then t.2 (G.ent · (G.row w t.1)) (G.rc t.1.2.2) else 0, Fintype.sum_eq_single ι fun _ n => by simp [n]]
  · simp only [if_true]; rfl
  split
  · rw [sum_congr rfl (g := fun p => if G.P3 (G.tm s.1)[s.2].1 = p then (G.arith mv ζ ws en).sym ((G.arith mv ζ ws en).cellRow w p) (G.cZ p) s else 0) fun p _ => by
      simp [arith, *], G.pick mv ζ ws en (k s), S, show G.cZ (G.P3 (G.tm s.1)[s.2].1) = _ from (G.at_cell w (k s)).2, Arith.cellRow, ← one_smul E (Option.elim ..), ← comb_ite, row]
    refine congrArg (fun u => (G.tm s.1)[s.2].2 (G.ent · (comb u w)) _) (funext₂ fun i j => if_congr ((G.cell_iff mv ζ ws en one ..).trans ?_) rfl rfl)
    exact ⟨fun e => by obtain ⟨c, a, b⟩ := Option.map_eq_some_iff.1 e; exact G.P3_inj (G.cel_ok _ _ _ a) (k s) b ▸ a, fun e => by rw [e]; rfl⟩
  · exact sum_eq_zero fun p _ => by simp [arith, *]
end Grid
theorem β_def (j : Fin 64) : lay.β j = C (duB j) * btP (j / 16) := rfl
theorem rng3 {m i d i' d'} (l : m ≤ 128) (h : d < ![64, 32, m + 1] i - 1) (h' : d' < ![64, 32, m + 1] i' - 1) :
    ![0, 63, 94] i + d < 1624 ∧ (![0, 63, 94] i' + d' = ![0, 63, 94] i + d ↔ i' = i ∧ d' = d) := by
  fin_cases i <;> fin_cases i' <;> simp at h h' ⊢ <;> omega
namespace Tables
variable {T : Tables} (x : Stmt) (po : ℕ) (k : T.Ok)
/-- The place of bit b of wide row u. -/
def ws (u : ℕ) (b : Fin 128) : Fin T.nw × Fin 64 := have := nw_ok k
  if 128 * u + b = 0 then (⟨54, by omega⟩, 48) else (⟨8 + (128 * u + b) / 48 % 46, by omega⟩, ⟨16 + (128 * u + b) % 48, by omega⟩)
theorem ws_iff {u} (h : u < 17) (b j a) : ws k u b = (j, a) ↔ wideIx (j + 8) a = some (128 * u + b) := by
  have e : (128 * u + b) / 48 % 46 = (128 * u + b) / 48 := by omega
  unfold ws wideIx; split_ifs <;> simp only [e, Prod.mk.injEq, Fin.ext_iff, Option.some.injEq, reduceCtorEq, iff_false, show ((48 : Fin 64) : ℕ) = 48 from rfl] <;> omega
theorem mv : ∀ ι, ∀ t ∈ (grid x po k).tm ι, Mv 4 t.2 := by
  rintro (⟨h, a, t, p, v⟩ | e) <;> simp only [grid, tm, tmL, tmX, List.forall_mem_append, List.forall_mem_map]
  exacts [⟨fun _ _ => .sym .., fun _ _ => .sum _ fun _ => .sum _ fun _ => .src .., fun _ _ => .sum _ fun _ => .ent ..⟩, fun _ _ => .sum _ fun _ => .src ..]
noncomputable def arith := (grid x po k).arith (mv x po k) zeB (ws k) fun n => if n < 1600 ∨ 1620 ≤ n then (grid x po k).ent n else 0
theorem card_ar (i) : #((arith x po k).D i) = ![64, 32, 4 * T.be + 1] i := (grid x po k).card_D i
def kind (j : Fin T.nw) : Kind := if j.1 < 8 then .mask else if j.1 < 54 then .wide else if j.1 = 54 then .prime else if 56 ≤ j.1 ∧ j - 56 < T.g.size then .cell else .zero
variable (sl : ∀ a < T.g.size, ∀ b < T.g.size, T.g[a]! = T.g[b]! → a = b)
include sl
theorem cel_one (q q' : Fin T.nw × Fin 64) (c) (a : T.cel q.1 q.2 = some c) (b : T.cel q'.1 q'.2 = some c) : q = q' := by
  unfold cel at a b; split_ifs at a b with u v
  simp only [← b, Option.some.injEq, Prod.mk.injEq] at a
  have := sl _ u.2 _ v.2 (by omega)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext a.1)
/-- **inner is the inner argument of arith.** -/
theorem gives (low : ∀ ι, ∀ t ∈ T.tm x ι, ∀ u v c, (∀ n, n < 1600 ∨ 1620 ≤ n → u n = v n) → t.2 u c = t.2 v c) : (arith x po k).Gives (inner x po k) := by
  refine Grid.gives _ _ _ _ _ (cel_one sl) (fun u l j a => ?_) fun ι t m v c => low ι t m _ _ c fun n h => by rw [if_pos h]
  show T.wd u j a = _
  simp only [wd, ws_iff k l]
  cases wideIx (j + 8) a with
  | none => simp
  | some n =>
    simp only [Option.elim, Option.some.injEq]; split
    · rw [Fintype.sum_eq_single (⟨n % 128, by omega⟩ : Fin 128) fun b e => if_neg fun q => e (Fin.ext (by simp only; omega)), if_pos (by simp only; omega), zeB_apply]; rfl
    · exact (sum_eq_zero fun b _ => if_neg (by omega)).symm
omit sl in
theorem slot_eq (q) : ∃ u < 17, (arith x po k).slot q = ws k u q.2 ∧ u = q.1.elim 0 (·.elim 1 fun z => 2 + 5 * z.1.1 + z.2.1) := by
  rcases q with ⟨_ | _ | ⟨a, e⟩, b⟩; exacts [⟨0, by omega, rfl, rfl⟩, ⟨1, by omega, rfl, rfl⟩, ⟨2 + 5 * a + e, by omega, rfl, rfl⟩]
/-- **The built slots**: masks 0-7, wide rows 8-53, f' 54, cells from 56; the free entries are those below 20. -/
noncomputable def plan : ClaimLayer.Plan (first k) lay (arith x po k) (Fin 16) 20 where
  e := ze16
  b j := C (ze16 ⟨j % 16, by omega⟩) * Xr B16 (j / 16)
  b_deg j := by rw [← smul_eq_C_mul]; exact (degree_smul_le ..).trans_lt ((Xp_deg _ _).trans_lt (Nat.cast_lt.2 (by omega)))
  dual j j' := by
    show rd16 (C (duB j') * btP (j' / 16) * _) = _
    rw [mul_mul_mul_comm, ← C_mul, rd16_bt _ (by omega) (by omega), show duB j' = duB (⟨j' % 16, by omega⟩ : Fin 16) from Subtype.ext (by simp [duB]), du_repr,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Fin.ext_iff]; split_ifs <;> first | omega | simp
  ph0 u := ⟨u, by omega⟩
  b_ph0 u := by simp only [show u.1 / 16 = 0 by omega, show u.1 % 16 = u by omega, xr4.1, mul_one]
  ζ := zeB
  hζ := rfl
  b₀ := 0
  kind := T.kind
  mask j := by show _ ↔ (if j.1 < 8 then none else some _) = none; unfold kind; split_ifs <;> simp
  masks l := ⟨⟨l, by have := nw_ok k; omega⟩, Prod.ext (if_pos l.2) (Fin.ext (Nat.mod_eq_of_lt l.2))⟩
  prime j := by rw [Fin.ext_iff]; show _ ↔ j.1 = 54; unfold kind; split_ifs <;> simp <;> omega
  top := by rw [show ((arith x po k).wN 0).2 = 48 from rfl, β_def, show ((48 : Fin 64) : ℕ) / 16 = 3 from rfl, bt_eq.2.2.2, mul_one, natDegree_C]
  cells p q e := by
    obtain ⟨c, a, -⟩ := Option.map_eq_some_iff.1 ((Grid.cell_iff _ _ _ _ _ (cel_one sl) ..).1 e)
    change T.cel _ _ = _ at a
    unfold cel at a; unfold kind; split_ifs at a ⊢ <;> first | omega | rfl
  own q q' e := by
    obtain ⟨u, l, a, b⟩ := slot_eq x po k q; obtain ⟨u', l', a', b'⟩ := slot_eq x po k q'
    have := Option.some.inj (((ws_iff k l ..).1 (a.symm.trans (e.trans a'))).symm.trans ((ws_iff k l' ..).1 rfl))
    rcases q with ⟨_ | _ | ⟨i, j⟩, c⟩ <;> rcases q' with ⟨_ | _ | ⟨i', j'⟩, c'⟩ <;> simp only [Option.elim] at b b' this <;> simp [Fin.ext_iff] <;> omega
  wide q n := by
    obtain ⟨u, l, a, b⟩ := slot_eq x po k q
    rw [a, ws, if_neg fun e => n (by
      rcases q with ⟨_ | _ | ⟨i, j⟩, c⟩ <;> simp only [Option.elim] at b e <;> first | omega | exact congrArg _ (Fin.ext (by show c.1 = 0; omega))), kind,
      if_neg (by simp only; omega), if_pos (by simp only; omega)]
  phase q u e := by
    obtain ⟨v, l, a, -⟩ := slot_eq x po k q
    have := congrArg Fin.val e
    rw [a, ws] at this; split at this <;> simp only [show ((48 : Fin 64) : ℕ) = 48 from rfl] at this <;> omega
  ht := by decide
  noH n v h := by
    show (if n < 1600 ∨ 1620 ≤ n then (entIx n).elim 0 (cf F) else 0) v = 0
    split; swap; · rfl
    cases e : entIx n with
    | none => rfl
    | some i => exact cf_ge h (by unfold entIx at e; split_ifs at e <;> rw [Option.some.injEq] at e <;> omega)
  bs i d := Xp (![0, 63, 94] i + d)
  bs_deg i d h := by
    rw [card_ar] at h
    rw [← degree_map _ (algebraMap F2 F2), Xp_deg, Nat.cast_lt]; exact (rng3 (by have := k.n.2.1; omega) h h).1
  bs_dual i d h i' d' h' := by
    rw [card_ar] at h h'
    exact (cf_Xp ..).trans (if_congr (rng3 (by have := k.n.2.1; omega) h h').2 rfl rfl)
end Tables
end ByteValidator
#print axioms ByteValidator.Tables.gives
#print axioms ByteValidator.Tables.plan
