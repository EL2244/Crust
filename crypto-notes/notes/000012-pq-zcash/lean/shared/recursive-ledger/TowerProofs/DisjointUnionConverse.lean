import TowerProofs.ProgramEmbedding
/-! The converse: if U is the disjoint union of A and B, two leaves that pass give lanes on which U passes with the same calls. -/
namespace TowerProofs.KeccakPrograms
open SlotProgramsModel
/-- P reads only lanes with p and its own wires -/
def Prog.only (P : Prog) (p : ℕ → Bool) : Bool := (P.w.all fun | .view _ a b => (a ++ b).all p | .sum _ l q => l.all (·.2 < P.w.size) && q.all (fun x => x.1 < P.w.size ∧ x.2 < P.w.size) | _ => true) &&
  P.az.all (· < P.w.size) && (P.fx.all fun x => (x.1 ++ x.2.1).all p) && (List.range (50 * P.ncall)).all p
namespace Emb
variable (a b : Emb) (U A B : Prog) (inv : ℕ → ℕ ⊕ ℕ)
/-- inv = the source of a lane of U -/
def disj : Bool := a.ok U A 0 && b.ok U B 1 && A.only (fun l => inv (a.lam A l) = .inl l) && B.only (fun l => inv (b.lam B l) = .inr l) &&
  decide ([a.w0, a.c0, a.a0, a.f0, b.w0, b.c0, b.a0, b.f0, U.w.size, U.ncall, U.az.length, U.fx.length] = [0, 0, 0, 0, A.w.size, A.ncall, A.az.length, A.fx.length, A.w.size + B.w.size, A.ncall + B.ncall, A.az.length + B.az.length, A.fx.length + B.fx.length])
/-- for the union of two programs, h0 = hints of A -/
def pmI (h0 L : ℕ) : ℕ ⊕ ℕ := let h := (L / 50 - U.ncall) * 12 + L % 50 / 4; let g := fun (P : Prog) h => 50 * (P.ncall + h / 12) + h % 12 * 4 + L % 50 % 4
  if L < 50 * A.ncall then .inl L else if L < 50 * U.ncall then .inr (L - 50 * A.ncall) else if h < h0 then .inl (g A h) else .inr (g B (h - h0))
variable {a b U A B inv}
theorem xs_congr {f g : ℕ → K} : ∀ l, (∀ x ∈ l, f x = g x) → xs f l = xs g l
  | [], _ => rfl
  | _ :: l, h => congrArg₂ (· ^^^ ·) (h _ (.head _)) (xs_congr l fun x m => h x (.tail _ m))
theorem back {r p ln ln' pub pub' val val'} (h : a.ok U A r = true) (o : A.only p = true) (s : A.Sat ln' pub' val') (l : ∀ x, p x → ln (a.lam A x) = ln' x) (v : ∀ i < A.w.size, val (a.w0 + i) = val' i) (q : ∀ k < 4, pub (4 * r + k) = pub' k) :
    (∀ i < A.w.size, ∀ y, U.w[a.w0 + i]? = some y → val (a.w0 + i) = wv U ln pub val y) ∧ (∀ i ∈ (U.az.drop a.a0).take A.az.length, val i = 0) ∧ (∀ x ∈ (U.fx.drop a.f0).take A.fx.length, SlotProgramsModel.q2 (xs ln x.1) (xs ln x.2.1) = x.2.2) ∧
    ∀ c < A.ncall, gate ln (a.c0 + c) = gate ln' c := by
  simp only [ok, Prog.only, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.prefix_iff_eq_take, List.length_map, Array.all_eq_true_iff_forall_mem, List.forall_mem_append] at h o
  obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := h; obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := o
  have x := fun y (m : ∀ x ∈ y, p x = true) => (xs_map ln (a.lam A) y).trans (xs_congr y fun x n => l x (m x n))
  have g : ∀ c < A.ncall, ∀ i < 50, ln (50 * (a.c0 + c) + i) = ln' (50 * c + i) := fun c u i w => by rw [← l _ (o4 _ (by omega)), lam, if_pos (by omega)]; congr 1; omega
  refine ⟨fun i u y e => ?_, h3 ▸ List.forall_mem_map.2 fun i m => (v i (o2 i m)).trans (s.2.1 i m), h4 ▸ List.forall_mem_map.2 fun y m => by rw [x _ (o3 y m).1, x _ (o3 y m).2]; exact s.2.2 y m,
    fun c u => Prod.ext (funext fun i => g c u _ (by omega)) (funext fun i => g c u (2 * i + 1) (by omega))⟩
  have := h1 (A.w[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [u])); have z := o1 _ (Array.getElem_mem u)
  rw [v i u, s.1 i _ (Array.getElem?_eq_getElem u)]; rw [e] at this; dsimp only at this
  generalize A.w[i] = w at this z
  cases w <;> cases y <;> simp only [w1, decide_eq_true_eq, Bool.false_eq_true] at this <;> try simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall_mem_append] at z
  · obtain ⟨l, rfl, rfl, rfl⟩ := this; simp only [wv, ap, x _ z.1, x _ z.2, h2 _ l]
  · obtain ⟨rfl, rfl, rfl⟩ := this; simp only [wv, List.map_map]
    exact congrArg₂ _ (congrArg _ (List.map_congr_left fun t m => Prod.ext rfl (v _ (z.1 t m)).symm)) (List.map_congr_left fun t m => Prod.ext (v _ (z.2 t m).1).symm (v _ (z.2 t m).2).symm)
  · obtain ⟨l, rfl⟩ := this; simp only [wv, q _ l]
theorem union (h : disj a b U A B inv = true) {l0 l1 p0 p1 v0 v1} (s0 : A.Sat l0 p0 v0) (s1 : B.Sat l1 p1 v1) : ∃ ln val, U.Sat ln (fun k => if k < 4 then p0 k else p1 (k - 4)) val ∧
    ∀ c < U.ncall, gate ln c = if c < A.ncall then gate l0 c else gate l1 (c - A.ncall) := by
  simp only [disj, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, o0⟩, o1⟩, e1, e2, e3, e4, e5, e6, e7, e8, n1, n2, n3, n4⟩ := h
  have x := back (ln := fun L => (inv L).elim l0 l1) (val := fun i => if i < A.w.size then v0 i else v1 (i - A.w.size)) (pub := fun k => if k < 4 then p0 k else p1 (k - 4)) h0 o0 s0 (fun x m => by rw [of_decide_eq_true m]; rfl) (fun i u => by simp [e1, u]) fun k u => by simp [u]
  have y := back (ln := fun L => (inv L).elim l0 l1) (val := fun i => if i < A.w.size then v0 i else v1 (i - A.w.size)) (pub := fun k => if k < 4 then p0 k else p1 (k - 4)) h1 o1 s1 (fun x m => by rw [of_decide_eq_true m]; rfl) (fun i u => by simp [e5]) fun k u => by simp
  simp only [e1, e2, e3, e4, zero_add, List.drop_zero] at x; rw [e5, e6, e7, e8, List.take_of_length_le (by simp [n3]), List.take_of_length_le (by simp [n4])] at y
  refine ⟨_, _, ⟨fun i z e => ?_, List.take_append_drop _ U.az ▸ List.forall_mem_append.2 ⟨x.2.1, y.2.1⟩, List.take_append_drop _ U.fx ▸ List.forall_mem_append.2 ⟨x.2.2.1, y.2.2.1⟩⟩, fun c u => ?_⟩
  · have := (Array.getElem?_eq_some_iff.1 e).1
    by_cases u : i < A.w.size; exact x.1 i u z e
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp u); exact y.1 j (by omega) z e
  · split; exact x.2.2.2 c ‹_›
    rw [← y.2.2.2 _ (by omega)]; congr 1; omega
#print axioms union
end Emb
end TowerProofs.KeccakPrograms
