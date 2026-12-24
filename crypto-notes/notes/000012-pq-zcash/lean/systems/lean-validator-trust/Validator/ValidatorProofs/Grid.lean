import LayoutProtocol.InnerArithmetisation
/-! An inner argument from lists of terms on a grid of indices. -/
open Polynomial Finset ClaimLayer ClaimLayer.LayerProofs
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
namespace ByteValidator
variable {F E W J I V : Type} [Field F] [Field E] [Algebra F E] [Fintype W] [Fintype J] [Fintype I] {dl : ℕ}
/-- The Lagrange weight of point i among pt 0 .. pt (n - 1). -/
noncomputable def Lg (pt : ℕ → E) (n i : ℕ) (z : E) : E := (Lagrange.basis (range n) pt i).eval z
/-- f has degree at most d in the entries and constants together. -/
def Dg (d : ℕ) (f : (ℕ → E) → (ℕ → E) → E) : Prop := ∀ M (x c : E → ℕ → E), (∀ n, PD M (x · n)) → (∀ n, PD M (c · n)) →
  PD (d * M) fun z => f (x z) (c z)
abbrev Cel := ℕ × ℕ × ℕ
structure Grid (E W J I V : Type) [Field E] (dl : ℕ) where
  pt : ℕ → E
  m : ℕ
  m2 : 2 ≤ m
  inj : Set.InjOn pt {i | i < 64 + m}
  ent : ℕ → E[X] →ₗ[E] E
  ent0 : ℕ → E[X] →ₗ[E] E
  rc : ℕ → ℕ → E
  tm : I → List (Cel × ((ℕ → E) → (ℕ → E) → E))
  ok : ∀ ι, ∀ t ∈ tm ι, (t.1.1 < 64 ∧ t.1.2.1 < 32 ∧ t.1.2.2 < m) ∧ Dg 4 t.2
  cel : W → J → Option Cel
  cel_ok : ∀ i j, ∀ c ∈ cel i j, c.1 < 64 ∧ c.2.1 < 32 ∧ c.2.2 < m
  wd : ℕ → W → J → E
  y : I → E
  lam : I → V →₀ ℕ
  monos : Monos lam dl
namespace Grid
variable (G : Grid E W J I V dl)
def n : Fin 3 → ℕ := ![64, 32, G.m + 1]
noncomputable def L3 (c : Cel) (r : E × E × E) : E := Lg G.pt 64 c.1 r.1 * (Lg G.pt 32 c.2.1 r.2.1 * Lg G.pt (G.m + 1) c.2.2 r.2.2)
noncomputable def γ (r : E × E × E) (i : W) (j : J) : E := (G.cel i j).elim 0 (G.L3 · r) + Lg G.pt (G.m + 1) G.m r.2.2 * G.wd 0 i j
noncomputable def γ0 (r : E × E × E) (i : W) (j : J) : E := G.wd 1 i j + ∑ a : Fin 3, ∑ e : Fin 5, co r a ^ (e.1 + 1) * G.wd (2 + 5 * a + e) i j
noncomputable def cZ (r : E × E × E) (n : ℕ) : E := ∑ k ∈ range G.m, Lg G.pt (G.m + 1) k r.2.2 * G.rc k n
noncomputable def Ψ (r : E × E × E) (v : E[X]) : E :=
  Lg G.pt 32 0 r.2.1 * Lg G.pt (G.m + 1) 0 r.2.2 * ∑ d ∈ range 63, r.1 ^ (5 * d) * G.ent0 d v +
  (Lg G.pt (G.m + 1) 0 r.2.2 * Lg G.pt 64 0 r.1 * ∑ d ∈ range 31, r.2.1 ^ (5 * d) * G.ent0 (63 + d) v +
  Lg G.pt 64 0 r.1 * Lg G.pt 32 0 r.2.1 * ∑ d ∈ range G.m, r.2.2 ^ (5 * d) * G.ent0 (94 + d) v)
noncomputable def fin (l : V → E) (r : E × E × E) (v v₀ : E[X]) : E :=
  ∑ ι, monv (G.lam ι) l * ((G.tm ι).map fun t => G.L3 t.1 r * t.2 (G.ent · v) (G.cZ r)).sum + G.Ψ r v₀
/-- The row of a cell. -/
noncomputable def row (w : W → J → F[X]) (c : Cel) : E[X] := comb (fun i j => if G.cel i j = some c then 1 else 0) w
noncomputable def lhs (ι : I) (w : W → J → F[X]) : E := ((G.tm ι).map fun t => t.2 (G.ent · (G.row w t.1)) (G.rc t.1.2.2)).sum

theorem Lg_eq {n i j} (hn : n ≤ 64 + G.m) (hi : i < n) (hj : j < n) : Lg G.pt n i (G.pt j) = if i = j then 1 else 0 := by
  have k : Set.InjOn G.pt (range n) := G.inj.mono fun x h => (mem_range.1 h).trans_le hn
  split_ifs with e
  · subst e; exact Lagrange.eval_basis_self k (mem_range.2 hi)
  · exact Lagrange.eval_basis_of_ne e (mem_range.2 hj)
theorem Lg_deg {n i M} {ρ : E → E} (hn : n ≤ 64 + G.m) (hi : i < n) (h : PD M ρ) : PD ((n - 1) * M) fun z => Lg G.pt n i (ρ z) :=
  (h.comp _).mono (by
    rw [Lagrange.natDegree_basis (G.inj.mono fun x h => (mem_range.1 h).trans_le hn) (mem_range.2 hi), card_range])
theorem pd_list {α : Type} {M} (l : List α) {f : α → E → E} (h : ∀ t ∈ l, PD M (f t)) : PD M fun z => (l.map (f · z)).sum := by
  induction l with
  | nil => exact PD.const _ _
  | cons a l ih => exact (h a (.head _)).add (ih fun t m => h t (.tail _ m))
theorem pd_comb {M} {g : E → W → J → E} (h : ∀ i j, PD M (g · i j)) (φ : E[X] →ₗ[E] E) (w : W → J → F[X]) : PD M fun z => φ (comb (g z) w) := by
  simp only [comb, map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  exact PD.sum _ fun i _ => PD.sum _ fun j _ => (h i j).mulc _
theorem deg (w : W → J → F[X]) (l : V → E) (ρ : E → E × E × E) (a b c : ℕ) (h1 : PD a fun z => (ρ z).1) (h2 : PD b fun z => (ρ z).2.1)
    (h3 : PD c fun z => (ρ z).2.2) (s : a + b + c = 1) :
    PD (5 * (63 * a + 31 * b + G.m * c)) fun z => G.fin l (ρ z) (comb (G.γ (ρ z)) w) (comb (G.γ0 (ρ z)) w) := by
  have m2 := G.m2
  have L1 : ∀ i < 64, PD (63 * a) fun z => Lg G.pt 64 i (ρ z).1 := fun i h => G.Lg_deg (by omega) h h1
  have L2 : ∀ i < 32, PD (31 * b) fun z => Lg G.pt 32 i (ρ z).2.1 := fun i h => G.Lg_deg (by omega) h h2
  have L3 : ∀ i < G.m + 1, PD (G.m * c) fun z => Lg G.pt (G.m + 1) i (ρ z).2.2 := fun i h => G.Lg_deg (by omega) h h3
  have hc : 2 * c ≤ G.m * c := Nat.mul_le_mul_right _ m2
  have hd : ∀ d < G.m, 5 * d * c + 5 * c ≤ 5 * (G.m * c) := fun d h => by nlinarith
  generalize G.m * c = mc at *
  have L : ∀ x : Cel, x.1 < 64 ∧ x.2.1 < 32 ∧ x.2.2 < G.m → PD (63 * a + 31 * b + mc) fun z => G.L3 x (ρ z) := fun x h =>
    ((L1 _ h.1).mul ((L2 _ h.2.1).mul (L3 _ (by omega)))).mono (by omega)
  have h0 : ∀ φ : E[X] →ₗ[E] E, PD 5 fun z => φ (comb (G.γ0 (ρ z)) w) := fun φ => pd_comb (fun i j => (PD.const _ _).add
    (PD.sum _ fun x _ => PD.sum _ fun e _ => (((show PD 1 fun z => co (ρ z) x by
      fin_cases x; exacts [h1.mono (by omega), h2.mono (by omega), h3.mono (by omega)]).pow _).mulc _).mono (by omega))) φ w
  refine (PD.sum _ fun ι _ => ((PD.const 0 _).mul (pd_list (M := 5 * (63 * a + 31 * b + mc)) _ fun t m => ?_)).mono (by omega)).add
    (.add ?_ (.add ?_ ?_))
  · refine ((L _ (G.ok ι t m).1).mul ((G.ok ι t m).2 (63 * a + 31 * b + mc) _ _ (fun n => pd_comb (fun i j => .add ?_ ?_) _ w) fun n =>
      PD.sum _ fun k hk => ((L3 _ (by have := mem_range.1 hk; omega)).mulc _).mono (by omega))).mono (by omega)
    · cases e : G.cel i j with
      | none => exact PD.const _ _
      | some x => exact L _ (G.cel_ok i j x e)
    · exact ((L3 _ (by omega)).mulc _).mono (by omega)
  · exact (((L2 0 (by omega)).mul (L3 0 (by omega))).mul (PD.sum (n := 310 * a + 5) _ fun d h =>
      ((h1.pow _).mul (h0 _)).mono (by have := mem_range.1 h; nlinarith))).mono (by omega)
  · exact (((L3 0 (by omega)).mul (L1 0 (by omega))).mul (PD.sum (n := 150 * b + 5) _ fun d h =>
      ((h2.pow _).mul (h0 _)).mono (by have := mem_range.1 h; nlinarith))).mono (by omega)
  · exact (((L1 0 (by omega)).mul (L2 0 (by omega))).mul (PD.sum (n := 5 * mc - 5 * c + 5) _ fun d h =>
      ((h3.pow _).mul (h0 _)).mono (by have := hd d (mem_range.1 h); omega))).mono (by omega)
noncomputable def D (i : Fin 3) : Finset E := (range (G.n i)).image G.pt
theorem sum_D (i) (f : E → E) : ∑ a ∈ G.D i, f a = ∑ a ∈ range (G.n i), f (G.pt a) :=
  sum_image (G.inj.mono fun x h => (mem_range.1 h).trans_le (by fin_cases i <;> simp [n] <;> omega))
theorem L3_eq {x : Cel} (h : x.1 < 64 ∧ x.2.1 < 32 ∧ x.2.2 < G.m) {a b c} (ha : a < 64) (hb : b < 32) (hc : c < G.m + 1) :
    G.L3 x (G.pt a, G.pt b, G.pt c) = if x = (a, b, c) then 1 else 0 := by
  rw [L3, G.Lg_eq (by omega) h.1 ha, G.Lg_eq (by omega) h.2.1 hb, G.Lg_eq (by omega) (by omega) hc]
  obtain ⟨x, y, z⟩ := x
  by_cases x = a <;> by_cases y = b <;> by_cases z = c <;> simp [*]
theorem sum_list {α β : Type} (s : Finset α) (l : List β) (f : α → β → E) : ∑ a ∈ s, (l.map (f a)).sum = (l.map fun t => ∑ a ∈ s, f a t).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp [sum_add_distrib, ih]
theorem sum3 {A B C : ℕ} {x : Cel} (h : x.1 < A ∧ x.2.1 < B ∧ x.2.2 < C) {g f : ℕ → ℕ → ℕ → E}
    (e : ∀ a < A, ∀ b < B, ∀ c < C, g a b c = if x = (a, b, c) then 1 else 0) :
    ∑ a ∈ range A, ∑ b ∈ range B, ∑ c ∈ range C, g a b c * f a b c = f x.1 x.2.1 x.2.2 := by
  obtain ⟨x, y, z⟩ := x
  rw [sum_eq_single_of_mem x (mem_range.2 h.1) fun a ha n => sum_eq_zero fun b hb => sum_eq_zero fun c hc => by
      rw [e _ (mem_range.1 ha) _ (mem_range.1 hb) _ (mem_range.1 hc), if_neg (by simp [n.symm]), zero_mul],
    sum_eq_single_of_mem y (mem_range.2 h.2.1) fun b hb n => sum_eq_zero fun c hc => by
      rw [e _ h.1 _ (mem_range.1 hb) _ (mem_range.1 hc), if_neg (by simp [n.symm]), zero_mul],
    sum_eq_single_of_mem z (mem_range.2 h.2.2) fun c hc n => by
      rw [e _ h.1 _ h.2.1 _ (mem_range.1 hc), if_neg (by simp [n.symm]), zero_mul], e _ h.1 _ h.2.1 _ h.2.2, if_pos rfl, one_mul]
theorem at_cell (w : W → J → F[X]) {x y z} (h : x < 64 ∧ y < 32 ∧ z < G.m) :
    comb (G.γ (G.pt x, G.pt y, G.pt z)) w = G.row w (x, y, z) ∧ G.cZ (G.pt x, G.pt y, G.pt z) = G.rc z := by
  have hz : z < G.m + 1 := by omega
  refine ⟨congrArg (comb · w) (funext₂ fun i j => ?_), funext fun n => ?_⟩
  · rw [γ, G.Lg_eq (by omega) G.m.lt_succ_self hz, if_neg h.2.2.ne', zero_mul, add_zero]
    cases e : G.cel i j with
    | none => rfl
    | some c => simpa using G.L3_eq (G.cel_ok i j c e) h.1 h.2.1 hz
  · rw [cZ, sum_eq_single_of_mem z (mem_range.2 h.2.2) fun c hc n => by
      rw [G.Lg_eq (by omega) ((mem_range.1 hc).trans G.m.lt_succ_self) hz, if_neg n, zero_mul], G.Lg_eq (by omega) hz hz, if_pos rfl, one_mul]
theorem grid (w : W → J → F[X]) (ι) : ∑ a ∈ G.D 0, ∑ b ∈ G.D 1, ∑ c ∈ G.D 2,
    ((G.tm ι).map fun t => G.L3 t.1 (a, b, c) * t.2 (G.ent · (comb (G.γ (a, b, c)) w)) (G.cZ (a, b, c))).sum = G.lhs ι w := by
  simp only [G.sum_D, sum_list]
  refine congrArg List.sum (List.map_congr_left fun t m => ?_)
  obtain ⟨h, -⟩ := G.ok ι t m
  rw [sum3 (A := G.n 0) (B := G.n 1) (C := G.n 2) (x := t.1) (g := fun a b c => G.L3 t.1 (G.pt a, G.pt b, G.pt c)) ⟨h.1, h.2.1, h.2.2.trans G.m.lt_succ_self⟩
    fun a ha b hb c hc => G.L3_eq h ha hb hc, (G.at_cell w h).1, (G.at_cell w h).2]
noncomputable def inner (F : Type) [Field F] [Algebra F E] : Inner F E W J I V dl where
  D := G.D
  dg := ![315, 155, 5 * G.m]
  lam := G.lam
  monos := G.monos
  lhs := G.lhs
  y := G.y
  c0 w := ∑ a ∈ G.D 0, ∑ b ∈ G.D 1, ∑ c ∈ G.D 2, G.Ψ (a, b, c) (comb (G.γ0 (a, b, c)) w)
  Φ w l a b c := G.fin l (a, b, c) (comb (G.γ (a, b, c)) w) (comb (G.γ0 (a, b, c)) w)
  γ := G.γ
  γ0 := G.γ0
  fin := G.fin
  deg0 w l b c := (G.deg w l (fun z => (z, b, c)) 1 0 0 PD.id' (PD.const _ b) (PD.const _ c) rfl).mono (by simp)
  deg1 w l a c := (G.deg w l (fun z => (a, z, c)) 0 1 0 (PD.const _ a) PD.id' (PD.const _ c) rfl).mono (by simp)
  deg2 w l a b := (G.deg w l (fun z => (a, b, z)) 0 0 1 (PD.const _ a) (PD.const _ b) PD.id' rfl).mono (by simp)
  grid w l := by
    simp only [fin, sum_add_distrib, ← G.grid w, mul_sum]
    rw [add_comm, sum_comm (s := univ)]
    simp only [sum_comm (s := (univ : Finset I))]
  last _ _ _ := rfl
end Grid
end ByteValidator
