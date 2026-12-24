import StatelessSigner.IdealAgreement
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)

theorem ins_pre {α : Type} (l : List α) (x : α) : l <+: ins l x := by
  unfold ins; split_ifs
  · exact List.prefix_rfl
  · exact List.prefix_append _ _
theorem mem_ins {α : Type} (l : List α) (x y : α) : y ∈ ins l x ↔ y ∈ l ∨ y = x := by
  unfold ins; split_ifs with h
  · exact ⟨Or.inl, fun k => k.elim id (fun e => e ▸ h)⟩
  · simp
theorem ins_nodup {α : Type} {l : List α} (x : α) (h : l.Nodup) : (ins l x).Nodup := by
  unfold ins; split_ifs with k
  · exact h
  · exact List.Nodup.append h (List.nodup_singleton _) (by simpa using k)
theorem pre_get {α : Type} {l l' : List α} (h : l <+: l') {i : ℕ} {x : α} (k : l[i]? = some x) :
    l'[i]? = some x := by
  obtain ⟨r, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 k).1, k]
theorem get_inj {α : Type} {l : List α} (h : l.Nodup) {i j : ℕ} {x : α} (a : l[i]? = some x)
    (b : l[j]? = some x) : i = j :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 h).1 (a.trans b.symm)

variable (ω : Om t Q)
theorem h8_at (g : Injective ω.p) {η : Hist t} (hn : ∀ u, (lst η u).Nodup) {i x} (h : listedAt A ω η i x) :
    h8 A ω η x = ω.L i.1 i.2 :=
  ovr_at h fun i' h' => by
    have e : i'.1 = i.1 := g (h'.2.1.trans h.2.1.symm)
    refine Prod.ext e (Fin.ext (get_inj (hn _) h'.1 (e ▸ h.1)))

variable {ω} (g : Good A ω) (η : Hist t)
include g
theorem w11 (u) : (psi A mk η ω).B11 (ω.seed u) = (ω.k1 u, ω.k2 u, ω.p u) :=
  ovr_at (Rel := fun u s => ω.seed u = s) (val := fun u => (ω.k1 u, ω.k2 u, ω.p u)) (bg := ω.B11) (i := u) rfl fun _ h => g.1 h
theorem wP (u) : (psi A mk η ω).world.P u = ω.p u := congrArg (·.2.2) (w11 A mk g η u)
theorem wS (u) : (psi A mk η ω).world.S u = ω.S u := by
  show (psi A mk η ω).B9 ((psi A mk η ω).B11 (ω.seed u)).1 = _
  rw [w11 A mk g]
  exact ovr_at (Rel := fun u s => ω.k1 u = s) rfl fun _ h => g.2.1 h
theorem wR (u) : (psi A mk η ω).world.R u = ω.R u := by
  show (psi A mk η ω).B12 ((psi A mk η ω).B11 (ω.seed u)).2.1 = _
  rw [w11 A mk g]
  exact ovr_at (Rel := fun u s => ω.k2 u = s) rfl fun _ h => g.2.2.1 h
theorem wH (i) : (psi A mk η ω).world.H (ptH A mk ω i) = ω.V i.1 i.2 :=
  ovr_at (Rel := fun i x => ptH A mk ω i = x) (val := fun i => ω.V i.1 i.2) (bg := ω.H) (i := i) rfl fun i' h => by
    simp only [ptH, Prod.mk.injEq] at h
    exact Prod.ext (g.2.2.2.1 h.1) h.2.1
theorem wV (u) : tabW A mk (psi A mk η ω).world u = ω.V u := by
  unfold tabW
  rw [wS A mk g, wP A mk g]
  exact A.tab_unique fun T => (wH A mk g η (u, T)).symm


end HashSigs.RandomFunctionGame
