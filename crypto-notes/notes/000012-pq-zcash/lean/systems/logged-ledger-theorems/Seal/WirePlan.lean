import Seal.Main
/-! A plan from wires: sums of earlier wires and of products, expanded depth by depth; regrouped rows; the invariant at its start. -/
open Finset Module
open scoped Classical
namespace Seal
open PolyMultLevels
variable {F : Type} [Field F] [Fintype F]

/-- Forms are pulled through a linear map first. -/
noncomputable def Depth.pull {U : Type} {W : U → Type} [∀ u, AddCommGroup (W u)] [∀ u, Module F (W u)] (D : Depth F W)
    (E : ∀ u, W u →ₗ[F] W u) : Depth F W :=
  { D with
    gate := fun u x => E u (D.gate u x), k := fun u φ => D.k u (φ ∘ₗ E u), lin := fun u φ => D.lin u (φ ∘ₗ E u)
    B := fun u φ => D.B u (φ ∘ₗ E u), spec := fun u φ x => D.spec u (φ ∘ₗ E u) x }

variable (F) in
/-- Wire w is its base (a view, a public word, or 0) plus a constant, earlier wires of no greater depth, and cover wires
times wires, both of lower depth. Cover entry c serves depth cd c. A depth may be raised at will. -/
structure Circ (Wi Cv : Type) where
  (dep rank : Wi → ℕ)
  k : Wi → F
  lin : Wi → Wi → F
  cov : Cv → Wi
  cd : Cv → ℕ
  b : Wi → Cv → Wi → F
  hl : ∀ w w', lin w w' ≠ 0 → dep w' ≤ dep w ∧ rank w' < rank w
  hb : ∀ w c w', b w c w' ≠ 0 → cd c = dep w ∧ dep (cov c) < dep w ∧ dep w' < dep w
namespace Circ
variable {Wi Cv : Type} [Fintype Wi] [Fintype Cv] (C : Circ F Wi Cv)
def rhs (x : Wi → F) (w : Wi) : F := C.k w + (∑ w', C.lin w w' * x w' + ∑ c, x (C.cov c) * ∑ w', C.b w c w' * x w')
def Sat (base x : Wi → F) : Prop := ∀ w, x w = base w + C.rhs x w
/-- w reads w'. -/
def Reads (w w' : Wi) : Prop := C.lin w w' ≠ 0 ∨ ∃ c z, C.b w c z ≠ 0 ∧ (w' = C.cov c ∨ w' = z)
theorem rhs_congr {x y : Wi → F} {w} (h : ∀ w', C.Reads w w' → x w' = y w') : C.rhs x w = C.rhs y w := by
  refine congrArg _ (congrArg₂ _ (sum_congr rfl fun w' _ => ?_) (sum_congr rfl fun c _ => ?_))
  · by_cases z : C.lin w w' = 0
    exacts [by simp [z], by rw [h w' (.inl z)]]
  · simp only [mul_sum]
    refine sum_congr rfl fun w' _ => ?_
    by_cases z : C.b w c w' = 0
    exacts [by simp [z], by rw [h _ (.inr ⟨_, _, z, .inl rfl⟩), h _ (.inr ⟨_, _, z, .inr rfl⟩)]]
theorem Reads.lt {w w'} : C.Reads w w' → C.dep w' < C.dep w ∨ C.dep w' = C.dep w ∧ C.rank w' < C.rank w
  | .inl z => (C.hl _ _ z).1.lt_or_eq.imp_right (⟨·, (C.hl _ _ z).2⟩)
  | .inr ⟨_, _, z, .inl e⟩ => .inl (e ▸ (C.hb _ _ _ z).2.1)
  | .inr ⟨_, _, z, .inr e⟩ => .inl (e ▸ (C.hb _ _ _ z).2.2)
/-- On a closed set of wires where two circuits and bases agree, the values agree; so wires are fixed by their bases. -/
theorem Sat.agree {Cv' : Type} [Fintype Cv'] {C' : Circ F Wi Cv'} {base base' x y} (h : C.Sat base x) (h' : C'.Sat base' y)
    {S : Wi → Prop} (cl : ∀ w w', S w → C.Reads w w' → S w') (e : ∀ w, S w → base w = base' w ∧ C.rhs y w = C'.rhs y w) (w)
    (hw : S w) : x w = y w := by
  induction hd : C.dep w using Nat.strong_induction_on generalizing w with
  | _ d ih =>
  induction hr : C.rank w using Nat.strong_induction_on generalizing w with
  | _ r ir =>
  subst hd hr
  rw [h w, h' w, (e w hw).1, ← (e w hw).2, C.rhs_congr fun w' z => z.lt.elim (fun l => ih _ l _ (cl _ _ hw z) rfl)
    fun l => ir _ l.2 _ (cl _ _ hw z) l.1 rfl]
/-- References among the sums of depth d. -/
noncomputable def same (d : ℕ) : (Wi → F) →ₗ[F] Wi → F :=
  LinearMap.pi fun w => ∑ w', (if C.dep w = d ∧ C.dep w' = d then C.lin w w' else 0) • LinearMap.proj w'
theorem same_inj (d) : Function.Injective (LinearMap.id - C.same d : (Wi → F) →ₗ[F] Wi → F) :=
  (injective_iff_map_eq_zero _).2 fun x h => by
    suffices ∀ r w, C.rank w = r → x w = 0 from funext fun w => this _ w rfl
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ir =>
    rintro w rfl
    refine (sub_eq_zero.1 (congrFun h w)).trans ((LinearMap.sum_apply _ _ _).trans (sum_eq_zero fun w' _ => ?_))
    by_cases z : C.lin w w' = 0
    exacts [by simp [z], by rw [LinearMap.smul_apply, LinearMap.proj_apply, ir _ (C.hl _ _ z).2 _ rfl, smul_zero]]
/-- Expanding them: φ ∘ ex is the one solution of ψ = φ + ψ ∘ same, which "last first" computes. -/
noncomputable def ex (d : ℕ) : (Wi → F) ≃ₗ[F] Wi → F := (LinearEquiv.ofInjectiveEndo _ (C.same_inj d)).symm
theorem ex_eq (d z) : C.ex d z = z + C.same d (C.ex d z) := sub_eq_iff_eq_add.1 ((C.ex d).symm_apply_apply z)
noncomputable def low (d : ℕ) (w : Wi) : Dual F (Wi → F) :=
  .proj w + ∑ w', (if C.dep w = d ∧ C.dep w' ≠ d then C.lin w w' else 0) • LinearMap.proj w'
def Inv (d : ℕ) (base x : Wi → F) : Prop := ∀ w, x w = base w + if C.dep w < d then C.rhs x w else 0
theorem Inv.step {d base x} (h : C.Inv d base x) : C.Inv (d + 1) base (C.ex d fun w => (if C.dep w = d then C.k w else 0) +
    (C.low d w x + ∑ c : {c // C.cd c = d}, x (C.cov c) * (∑ w', C.b w c w' • LinearMap.proj w' : Dual F (Wi → F)) x)) := by
  generalize hy : C.ex d _ = y
  have e := congrFun (hy.symm.trans ((C.ex_eq d _).trans (congrArg (_ + C.same d ·) hy)))
  clear hy
  simp only [same, low, Pi.add_apply, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul] at e
  have z : ∀ w c w', C.cd c ≠ C.dep w → C.b w c w' = 0 := fun w c w' n => by_contra fun q => n (C.hb _ _ _ q).1
  have o : ∀ w, C.dep w ≠ d → y w = x w := fun w n => by
    simp [e w, n, fun (c : {c // C.cd c = d}) w' => z w c w' (c.2.trans_ne n.symm)]
  intro w
  rcases lt_trichotomy (C.dep w) d with l | rfl | l
  · rw [o w l.ne, h w, if_pos l, if_pos (by omega), C.rhs_congr fun w' q => o w' (by have := q.lt; omega)]
  · have p : ∑ c, y (C.cov c) * ∑ w', C.b w c w' * y w' = ∑ c : {c // C.cd c = C.dep w}, x (C.cov c) * ∑ w', C.b w c w' * x w' := by
      rw [← sum_subtype (s := {c | C.cd c = C.dep w}) (by simp) fun c => x (C.cov c) * ∑ w', C.b w c w' * x w', sum_filter]
      refine sum_congr rfl fun c _ => ?_
      split_ifs with q
      · simp only [mul_sum]
        refine sum_congr rfl fun w' _ => ?_
        by_cases u : C.b w c w' = 0
        exacts [by simp [u], by rw [o _ (C.hb _ _ _ u).2.1.ne, o _ (C.hb _ _ _ u).2.2.ne]]
      · simp [z w c _ q]
    have s : ∑ w', C.lin w w' * y w' = ∑ w', (if C.dep w' ≠ C.dep w then C.lin w w' else 0) * x w' +
        ∑ w', (if C.dep w' = C.dep w then C.lin w w' else 0) * y w' := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w' _ => ?_
      by_cases q : C.dep w' = C.dep w
      exacts [by simp [q], by simp [q, o _ q]]
    rw [e w, h w, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), rhs, p, s]
    simp only [true_and, if_true]
    ring
  · rw [o w l.ne', h w, if_neg (by omega), if_neg (by omega)]
theorem exists_sat (base) : ∃ x, C.Sat base x :=
  have : ∀ d, ∃ x, C.Inv d base x := Nat.rec ⟨base, fun _ => (add_zero _).symm⟩ fun _ h => h.elim fun _ i => ⟨_, i.step⟩
  (this (univ.sup C.dep + 1)).imp fun _ h w => (h w).trans (by rw [if_pos (Nat.lt_succ_of_le (le_sup (mem_univ w)))])
/-- The values of the wires. -/
noncomputable def val (base : Wi → F) : Wi → F := (C.exists_sat base).choose
theorem Sat.eq {base x} (h : C.Sat base x) : x = C.val base :=
  funext fun w => h.agree C (C.exists_sat base).choose_spec (S := fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => ⟨rfl, rfl⟩) w trivial
end Circ

section
variable {U : Type} [Fintype U] {Wi Cv : U → Type} [∀ u, Fintype (Wi u)] [∀ u, Fintype (Cv u)] (C : ∀ u, Circ F (Wi u) (Cv u))
  (len kc : ℕ → ℕ) (pos : ∀ d, (Σ u, {c // (C u).cd c = d}) ↪ Fin (len d))
noncomputable def depth (d : ℕ) : Depth F fun u => Wi u → F :=
  (Depth.ofWires (fun u w => if (C u).dep w = d then (C u).k w else 0) (fun u => (C u).low d) (fun u c => (C u).cov c.1)
    (fun u w c => ∑ w', (C u).b w c.1 w' • LinearMap.proj w') (len d) (kc d) (pos d)).pull fun u => (C u).ex d
/-- Depths d - 1, …, 0; depth 0 has no product, so no round. -/
noncomputable def down : ℕ → List (Depth F fun u => Wi u → F)
  | 0 => []
  | d + 1 => depth C len kc pos d :: down d
variable {n : U → ℕ} (live : ∀ u, Cube (n u) → Prop) (x : Tb (fun u => Wi u → F) n)
theorem wires_inv {u i} (h : live u i) : ∀ d, (C u).Inv d (x u i) (wires (W := fun u => Wi u → F) live (down C len kc pos d) x u i)
  | 0 => fun _ => (add_zero _).symm
  | d + 1 => (congrArg ((C u).Inv _ _) (if_pos h : (depth C len kc pos d).up live _ u i = _)).mpr (wires_inv h d).step
theorem wires_sat {d} (hd : ∀ u w, (C u).dep w < d) {u i} (h : live u i) :
    (C u).Sat (x u i) (wires (W := fun u => Wi u → F) live (down C len kc pos d) x u i) := fun w =>
  (wires_inv C len kc pos live x h d w).trans (by rw [if_pos (hd u w)])
end

/-- The weights et^a th^j: the product of the coins at the set bits of a code. -/
noncomputable def bitMon {σ : Type} [Fintype σ] (v : σ → Bool) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (v s).toNat
theorem bitMon_spec {σ : Type} [Fintype σ] : Function.Injective (bitMon (σ := σ)) ∧ ∀ v : σ → Bool,
    (bitMon v).sum (fun _ k => k) = #{s | v s} ∧ ∀ c : σ → F, (bitMon v).prod (fun s k => c s ^ k) = ∏ s with v s, c s :=
  ⟨fun a b e => funext fun s => by
    have : (a s).toNat = (b s).toNat := DFunLike.congr_fun e s
    revert this; cases a s <;> cases b s <;> simp, fun v =>
    ⟨by rw [Finsupp.sum_fintype _ _ fun _ => rfl, card_filter]; exact sum_congr rfl fun s _ => by cases h : v s <;> simp [bitMon, h],
    fun c => by
      rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, prod_filter]
      exact prod_congr rfl fun s _ => by cases h : v s <;> simp [bitMon, h]⟩⟩

variable (F) in
/-- A list: batched groups Gb (one unit), thin groups Gt (one unit a record). Circuits, public words and the first forms φ
may read the mixing coins; on each live record φ gives the weighed rows. -/
structure Wired (N : Type) (l : ℕ) where
  (Gb Gt σ : Type)
  [fb : Fintype Gb] [ft : Fintype Gt] [fσ : Fintype σ]
  (L D dm : ℕ)
  n : Gb ⊕ Gt → ℕ
  R : Gb ⊕ Gt → Type
  [fR : ∀ a, Fintype (R a)]
  mon : (Σ a, R a) → σ →₀ ℕ
  inj : Function.Injective mon
  le : ∀ a, n a ≤ L
  deg : ∀ e, (mon e).sum (fun _ k => k) + n e.1 ≤ D
  live : ∀ a, Cube (n a) → Prop
  row : (Cube l → N → F) → ∀ a, R a → Cube (n a) → F
  (Wi Cv : Gb ⊕ (Σ a, Cube (n (.inr a))) → Type)
  [fW : ∀ u, Fintype (Wi u)] [fC : ∀ u, Fintype (Cv u)]
  us : List (Gb ⊕ Σ a, Cube (n (.inr a)))
  all : us.Nodup ∧ ∀ u, u ∈ us
  C : (σ ⊕ Fin L → F) → ∀ u, Circ F (Wi u) (Cv u)
  top : ∀ c u w, (C c u).dep w ≤ dm
  (len kc : ℕ → ℕ)
  pos : ∀ c d, (Σ u, {z // (C c u).cd z = d}) ↪ Fin (len d)
  view : ∀ u, Cube (Sum.elim (n ∘ .inl) 0 u) → (Cube l → N → F) →ₗ[F] Wi u → F
  pub : (σ ⊕ Fin L → F) → ∀ u, Cube (Sum.elim (n ∘ .inl) 0 u) → Wi u → F
  φ : (σ ⊕ Fin L → F) → ∀ u, Dual F (Wi u → F)
  hb : ∀ c io a i x, live (.inl a) i → (C c (.inl a)).Sat (view (.inl a) i io + pub c (.inl a) i) x →
    φ c _ x = ∑ j, ((mon ⟨_, j⟩).prod fun s k => c (.inl s) ^ k) * row io (.inl a) j i
  ht : ∀ c io a i x, live (.inr a) i → (C c (.inr ⟨a, i⟩)).Sat (view (.inr ⟨a, i⟩) Fin.elim0 io + pub c (.inr ⟨a, i⟩) Fin.elim0) x →
    φ c _ x = ∑ j, ((mon ⟨_, j⟩).prod fun s k => c (.inl s) ^ k) * row io (.inr a) j i
attribute [instance] Wired.fb Wired.ft Wired.fσ Wired.fR Wired.fW Wired.fC
namespace Wired
variable [Algebra F2 F] {N : Type} [Fintype N] {l : ℕ} (Z : Wired F N l)
def pt (c : Z.σ ⊕ Fin Z.L → F) (a) (b : Fin (Z.n a)) : F := c (.inr (b.castLE (Z.le a)))
/-- Rows of records that are not live are 0. -/
noncomputable def rows (io : Cube l → N → F2) (e : Σ a, Z.R a) (i : Cube (Z.n e.1)) : F :=
  if Z.live e.1 i then Z.row (fun c => up F (io c)) e.1 e.2 i else 0
end Wired
end Seal
