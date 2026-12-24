import Reproof.FormalDegree
/-! Straight-line programs of products, and the functions they compute. -/
open Finset Classical
noncomputable section
namespace Reproofs
variable (F : Type) [Field F] {U Y Y' : Type} [AddCommGroup U] [Module F U]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y']

/-- k product gates on inputs in U.  Each multiplies two affine forms in the inputs and the
outputs of the earlier gates. -/
inductive Gates (U : Type) [AddCommGroup U] [Module F U] : ℕ → Type
  | nil : Gates U 0
  | snoc {k : ℕ} (gs : Gates U k) (a b : U × (Fin k → F) →ᵃ[F] F) : Gates U (k + 1)

/-- a program: gates, and outputs that are affine forms in the inputs and gate outputs -/
structure Prog (U Y : Type) [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y] where
  k : ℕ
  gates : Gates F U k
  out : U × (Fin k → F) →ᵃ[F] Y

variable {F}
/-- the computed gate outputs, last gate first -/
def Gates.run : {k : ℕ} → Gates F U k → U → Fin k → F
  | _, nil, _ => Fin.elim0
  | _, snoc gs a b, u => Fin.cons (a (u, gs.run u) * b (u, gs.run u)) (gs.run u)

/-- the two factors of gate i, on any values of the wires -/
def Gates.fac : {k : ℕ} → Gates F U k → Fin 2 → Fin k → U × (Fin k → F) → F
  | _, nil, _, i, _ => i.elim0
  | _, snoc gs a b, s, i, v =>
    Fin.cases (![a, b] s (v.1, Fin.tail v.2)) (fun i => gs.fac s i (v.1, Fin.tail v.2)) i

/-- the rows of the gates -/
def Gates.Rows {k : ℕ} (gs : Gates F U k) (v : U × (Fin k → F)) : Prop :=
  ∀ i, v.2 i = gs.fac 0 i v * gs.fac 1 i v

def Prog.eval (p : Prog F U Y) (u : U) : Y := p.out (u, p.gates.run u)

/-- products are total gates -/
theorem Gates.rows_iff : ∀ {k : ℕ} (gs : Gates F U k) (v), gs.Rows v ↔ v.2 = gs.run v.1
  | _, nil, v => ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  | _, snoc gs a b, (u, w) => by
    have := gs.rows_iff (u, Fin.tail w)
    simp only [Rows] at this
    simp only [Rows, Fin.forall_fin_succ, fac, run, Fin.cases_zero, Fin.cases_succ]
    constructor
    · rintro ⟨h0, h⟩
      have e := this.mp h
      rw [← Fin.cons_self_tail w, h0, e]; rfl
    · intro e
      have e' : Fin.tail w = gs.run u := by rw [e, Fin.tail_cons]
      refine ⟨?_, this.mpr e'⟩
      rw [e']; rw [e]; rfl

variable (F) in
/-- f is an affine map -/
@[fun_prop] def Aff (f : U → Y) : Prop := ∃ a : U →ᵃ[F] Y, ⇑a = f
variable (F) in
/-- f is computed by a program with at most s products -/
def Comp (s : ℕ) (f : U → Y) : Prop := ∃ p : Prog F U Y, p.k ≤ s ∧ p.eval = f

namespace Aff
@[fun_prop] theorem id' : Aff F fun u : U => u := ⟨AffineMap.id F U, rfl⟩
@[fun_prop] theorem const (y : Y) : Aff F fun _ : U => y := ⟨AffineMap.const F U y, rfl⟩
@[fun_prop] theorem comp {g : Y → Y'} {f : U → Y} (hg : Aff F g) (hf : Aff F f) :
    Aff F fun u => g (f u) := by
  obtain ⟨a, rfl⟩ := hg; obtain ⟨b, rfl⟩ := hf; exact ⟨a.comp b, rfl⟩
@[fun_prop] theorem pi {ι : Type} {f : U → ι → Y} (h : ∀ i, Aff F fun u => f u i) :
    Aff F fun u i => f u i := by
  choose a ha using h
  exact ⟨AffineMap.pi a, funext fun u => funext fun i => congrFun (ha i) u⟩
@[fun_prop] theorem apply {ι : Type} (i : ι) : Aff F fun u : ι → Y => u i :=
  ⟨(LinearMap.proj (R := F) (φ := fun _ : ι => Y) i).toAffineMap, rfl⟩
@[fun_prop] theorem fst {f : U → Y × Y'} (h : Aff F f) : Aff F fun u => (f u).1 :=
  comp ⟨(LinearMap.fst F Y Y').toAffineMap, rfl⟩ h
@[fun_prop] theorem snd {f : U → Y × Y'} (h : Aff F f) : Aff F fun u => (f u).2 :=
  comp ⟨(LinearMap.snd F Y Y').toAffineMap, rfl⟩ h
@[fun_prop] theorem mk {f : U → Y} {g : U → Y'} (hf : Aff F f) (hg : Aff F g) :
    Aff F fun u => (f u, g u) := by
  obtain ⟨a, rfl⟩ := hf; obtain ⟨b, rfl⟩ := hg; exact ⟨a.prod b, rfl⟩
@[fun_prop] theorem affine (a : Y →ᵃ[F] Y') {f : U → Y} (h : Aff F f) : Aff F fun u => a (f u) :=
  comp ⟨a, rfl⟩ h
@[fun_prop] theorem linear (a : Y →ₗ[F] Y') {f : U → Y} (h : Aff F f) : Aff F fun u => a (f u) :=
  comp ⟨a.toAffineMap, rfl⟩ h
@[fun_prop] theorem equiv (a : Y ≃ₗ[F] Y') {f : U → Y} (h : Aff F f) : Aff F fun u => a (f u) :=
  linear a.toLinearMap h
@[fun_prop] theorem add {f g : U → Y} (hf : Aff F f) (hg : Aff F g) : Aff F fun u => f u + g u :=
  linear (LinearMap.fst F Y Y + LinearMap.snd F Y Y) (mk hf hg)
@[fun_prop] theorem sub {f g : U → Y} (hf : Aff F f) (hg : Aff F g) : Aff F fun u => f u - g u :=
  linear (LinearMap.fst F Y Y - LinearMap.snd F Y Y) (mk hf hg)
@[fun_prop] theorem const_mul (c : F) {f : U → F} (hf : Aff F f) : Aff F fun u => c * f u :=
  linear (c • LinearMap.id (R := F)) hf
@[fun_prop] theorem mul_const (c : F) {f : U → F} (hf : Aff F f) : Aff F fun u => f u * c := by
  simpa only [mul_comm c] using const_mul c hf
@[fun_prop] theorem sum {ι : Type} (s : Finset ι) {f : U → ι → Y} (h : ∀ i, Aff F fun u => f u i) :
    Aff F fun u => ∑ i ∈ s, f u i := by
  simpa using linear (∑ i ∈ s, LinearMap.proj (R := F) (φ := fun _ : ι => Y) i) (pi h)
@[fun_prop] theorem ite (c : Prop) [Decidable c] {f g : U → Y} (hf : Aff F f) (hg : Aff F g) :
    Aff F fun u => if c then f u else g u := by split_ifs <;> assumption
@[fun_prop] theorem tail {k : ℕ} {f : U → Fin (k + 1) → Y} (h : Aff F f) :
    Aff F fun u => Fin.tail (f u) := pi fun i => comp (apply i.succ) h
@[fun_prop] theorem cons {k : ℕ} {a : U → Y} {f : U → Fin k → Y} (ha : Aff F a) (h : Aff F f) :
    Aff F fun u => (Fin.cons (a u) (f u) : Fin (k + 1) → Y) :=
  pi fun i => Fin.cases ha (fun i => by simpa using comp (apply i) h) i
@[fun_prop] theorem append {k l : ℕ} {a : U → Fin k → Y} {f : U → Fin l → Y} (ha : Aff F a)
    (h : Aff F f) : Aff F fun u => Fin.append (a u) (f u) :=
  pi fun i => Fin.addCases (fun i => by simpa using comp (apply i) ha)
    (fun i => by simpa using comp (apply i) h) i
theorem map_sub {f : U → Y} (h : Aff F f) : IsLinearMap F fun u => f u - f 0 := by
  obtain ⟨a, rfl⟩ := h
  have : (fun u => a u - a 0) = a.linear := funext fun u => by
    simpa using (a.linearMap_vsub u 0).symm
  rw [this]; exact a.linear.isLinear
end Aff

theorem Gates.fac_aff : ∀ {k : ℕ} (gs : Gates F U k) (s i), Aff F (gs.fac s i)
  | _, snoc gs a b, s, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show Aff F fun v : U × (Fin _ → F) => ![a, b] s (v.1, Fin.tail v.2)
      fun_prop
    · exact (gs.fac_aff s i).comp (f := fun v : U × (Fin _ → F) => (v.1, Fin.tail v.2)) (by fun_prop)

theorem Gates.append {k : ℕ} (g : Gates F U k) {σ : U × (Fin k → F) → Y} (hσ : Aff F σ) :
    ∀ {l : ℕ} (g' : Gates F Y l), ∃ (gs : Gates F U (k + l))
      (r : (Fin (k + l) → F) → (Fin k → F) × (Fin l → F)), Aff F r ∧
      ∀ u, r (gs.run u) = (g.run u, g'.run (σ (u, g.run u)))
  | _, nil => ⟨g, fun w => (w, 0), by fun_prop, fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  | l + 1, snoc g' a b => by
    obtain ⟨gs, r, hr, h⟩ := g.append hσ g'
    obtain ⟨τ, hτ⟩ : Aff F fun v : U × (Fin (k + l) → F) => (σ (v.1, (r v.2).1), (r v.2).2) := by
      fun_prop
    refine ⟨gs.snoc (a.comp τ) (b.comp τ),
      fun w => ((r (Fin.tail w)).1, Fin.cons (w 0) (r (Fin.tail w)).2), by fun_prop, fun u => ?_⟩
    simp [run, h, hτ]

namespace Comp
variable {s s' : ℕ}
theorem mono {f : U → Y} (h : Comp F s f) (hs : s ≤ s') : Comp F s' f :=
  let ⟨p, a, b⟩ := h; ⟨p, a.trans hs, b⟩
theorem aff {f : U → Y} (h : Aff F f) : Comp F 0 f := by
  obtain ⟨a, ha⟩ : Aff F fun v : U × (Fin 0 → F) => f v.1 := by fun_prop
  exact ⟨⟨0, .nil, a⟩, le_rfl, funext fun u => congrFun ha _⟩
theorem prog (p : Prog F U Y) : Comp F p.k p.eval := ⟨p, le_rfl, rfl⟩
theorem post {f : U → Y} {g : U × Y → Y'} (h : Comp F s f) (hg : Aff F g) :
    Comp F s fun u => g (u, f u) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨a, ha⟩ : Aff F fun v : U × (Fin p.k → F) => g (v.1, p.out v) := by fun_prop
  exact ⟨⟨p.k, p.gates, a⟩, hp, funext fun u => congrFun ha _⟩
theorem comp {g : Y → Y'} {f : U → Y} (hg : Comp F s g) (hf : Comp F s' f) :
    Comp F (s' + s) fun u => g (f u) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  obtain ⟨gs, r, hr, h⟩ := p.gates.append ⟨p.out, rfl⟩ q.gates
  obtain ⟨a, ha⟩ : Aff F fun v : U × (Fin (p.k + q.k) → F) =>
    q.out (p.out (v.1, (r v.2).1), (r v.2).2) := by fun_prop
  exact ⟨⟨_, gs, a⟩, add_le_add hp hq, funext fun u => by simp [Prog.eval, ha, h]⟩
/-- a program applied to affine forms -/
theorem on {g : Y → Y'} (hg : Comp F s g) {f : U → Y} (hf : Aff F f) : Comp F s fun u => g (f u) :=
  (hg.comp (aff hf)).mono (by simp)
/-- compute f, then g with the value of f as a further input -/
theorem bind {f : U → Y} (hf : Comp F s f) {g : U × Y → Y'} (hg : Comp F s' g) :
    Comp F (s + s') fun u => g (u, f u) :=
  hg.comp (hf.post (g := fun v => v) (by fun_prop))
theorem pair {f : U → Y} {g : U → Y'} (hf : Comp F s f) (hg : Comp F s' g) :
    Comp F (s + s') fun u => (f u, g u) :=
  hf.bind (g := fun v => (v.2, g v.1))
    ((hg.on (f := fun v : U × Y => v.1) (by fun_prop)).post (g := fun v => (v.1.2, v.2)) (by fun_prop))
theorem mul₀ {f g : U → F} (hf : Aff F f) (hg : Aff F g) : Comp F 1 fun u => f u * g u := by
  obtain ⟨a, ha⟩ : Aff F fun v : U × (Fin 0 → F) => f v.1 := by fun_prop
  obtain ⟨b, hb⟩ : Aff F fun v : U × (Fin 0 → F) => g v.1 := by fun_prop
  obtain ⟨c, hc⟩ : Aff F fun v : U × (Fin 1 → F) => v.2 0 := by fun_prop
  exact ⟨⟨1, .snoc .nil a b, c⟩, le_rfl, funext fun u => by simp [Prog.eval, Gates.run, ha, hb, hc]⟩
theorem mul {f g : U → F} (hf : Comp F s f) (hg : Comp F s' g) :
    Comp F (s + s' + 1) fun u => f u * g u :=
  (mul₀ (f := fun v : F × F => v.1) (g := fun v => v.2) (by fun_prop) (by fun_prop)).comp (hf.pair hg)
theorem add {f g : U → Y} (hf : Comp F s f) (hg : Comp F s' g) :
    Comp F (s + s') fun u => f u + g u :=
  (hf.pair hg).post (g := fun v => v.2.1 + v.2.2) (by fun_prop)
theorem sub {f g : U → Y} (hf : Comp F s f) (hg : Comp F s' g) :
    Comp F (s + s') fun u => f u - g u :=
  (hf.pair hg).post (g := fun v => v.2.1 - v.2.2) (by fun_prop)
theorem piFin : ∀ {k : ℕ} {s : Fin k → ℕ} {f : U → Fin k → Y},
    (∀ i, Comp F (s i) fun u => f u i) → Comp F (∑ i, s i) f
  | 0, _, f, _ => by
    have : f = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    rw [this]; exact (aff (by fun_prop)).mono (by simp)
  | k + 1, s, f, h => by
    have := ((h 0).pair (piFin (f := fun u => Fin.tail (f u)) fun i => h i.succ)).post
      (g := fun v => (Fin.cons v.2.1 v.2.2 : Fin (k + 1) → Y)) (by fun_prop)
    simpa only [Fin.cons_self_tail, Fin.sum_univ_succ] using this
theorem pi' {ι : Type} [Fintype ι] {s : ι → ℕ} {f : U → ι → Y}
    (h : ∀ i, Comp F (s i) fun u => f u i) : Comp F (∑ i, s i) f := by
  let e := Fintype.equivFin ι
  have := (piFin (f := fun u i => f u (e.symm i)) fun i => h _).post
    (g := fun (v : U × (Fin _ → Y)) i => v.2 (e i)) (by fun_prop)
  simpa only [e.symm_apply_apply, e.symm.sum_comp s] using this
theorem pi {ι : Type} [Fintype ι] {f : U → ι → Y} (h : ∀ i, Comp F s fun u => f u i) :
    Comp F (Fintype.card ι * s) f := by simpa using pi' h
theorem sum {ι : Type} [Fintype ι] {f : U → ι → Y} (h : ∀ i, Comp F s fun u => f u i) :
    Comp F (Fintype.card ι * s) fun u => ∑ i, f u i :=
  (pi h).post (g := fun v : U × (ι → Y) => ∑ i, v.2 i) (by fun_prop)
end Comp
end Reproofs
