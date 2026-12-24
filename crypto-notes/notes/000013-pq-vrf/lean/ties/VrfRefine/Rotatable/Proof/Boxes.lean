import VrfRefine.Rotatable.Proof.F320
/-! # Lists of ring values, and the S-boxes on them -/
noncomputable section
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Aeneas.Std.WP Result rotatable_vrf Vrf.Transparency Vrf.Transparency.Bytes Vrf.Vole Vrf.Math
open Rust (bytes nats index_loop)
open Common (Bytes)
open Vrf.Ascon (State Lane layer column)
variable {R : Type} {I : vole.ring.Ring R} {v : R → K} {deg : R → ℕ}

variable (v deg) in
/-- The list l holds f i at place i < n, with degree up to D i. -/
def Graph (n : ℕ) (l : List R) (f : ℕ → K) (D : ℕ → ℕ) : Prop :=
  l.length = n ∧ ∀ i (h : i < l.length), v l[i] = f i ∧ deg l[i] ≤ D i
section
variable {n d : ℕ} {l : List R} {f f' : ℕ → K} {D D' : ℕ → ℕ}
theorem Graph.mono (h : Graph v deg n l f D) (e : ∀ i < n, f i = f' i ∧ D i ≤ D' i) : Graph v deg n l f' D' :=
  ⟨h.1, fun i hi => have := e i (h.1 ▸ hi); ⟨this.1 ▸ (h.2 i hi).1, (h.2 i hi).2.trans this.2⟩⟩
theorem Graph.nil : Graph v deg 0 [] f D := ⟨rfl, nofun⟩
theorem Graph.push (h : Graph v deg n l f D) {a : R} (e : v a = f n) (e' : deg a ≤ D n) : Graph v deg (n + 1) (l ++ [a]) f D := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · obtain rfl : i = l.length := by simp at hi; omega
    simp [e, e']
theorem Graph.set (h : Graph v deg n l f D) (i : ℕ) {a : R} {y e} (ha : v a = y) (hd : deg a ≤ e) :
    Graph v deg n (l.set i a) (Function.update f i y) (Function.update D i e) := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  by_cases c : k = i
  · subst c; simp [ha, hd]
  · rw [List.getElem_set_ne (Ne.symm c), Function.update_of_ne c, Function.update_of_ne c]; exact h.2 _ _
theorem Graph.vals (h : Graph v deg n l f fun _ => d) : Vals v deg d n l f :=
  ⟨List.ext_getElem (by simpa using h.1) fun i h1 _ => by simpa using (h.2 i (by simpa using h1)).1, fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact (h.2 i hi).2⟩
theorem Vals.tab (h : Vals v deg d n l f) : Graph v deg n l f fun _ => d := by
  have e : l.length = n := by simpa using congrArg List.length h.1
  refine ⟨e, fun i hi => ⟨?_, h.2 _ (List.getElem_mem _)⟩⟩
  have := List.getElem_of_eq h.1 (i := i) (by simpa)
  simpa using this
theorem nth_eq {i : ℕ} (h : i < l.length) : nth v l i = v l[i] := by simp [nth, h]
theorem nth_of_le {i : ℕ} (h : l.length ≤ i) : nth v l i = 0 := by simp [nth, h]
theorem Graph.self (h : ∀ a ∈ l, deg a ≤ d) : Graph v deg l.length l (nth v l) fun _ => d :=
  ⟨rfl, fun _ hi => ⟨(nth_eq hi).symm, h _ (List.getElem_mem _)⟩⟩
theorem Graph.append {m l'} (h : Graph v deg n l f fun _ => d) (h' : Graph v deg m l' (fun i => f (n + i)) fun _ => d) :
    Graph v deg (n + m) (l ++ l') f fun _ => d := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨by simp [h'.1], fun i hi => ?_⟩
  by_cases c : i < l.length
  · rw [List.getElem_append_left c]; exact h i c
  · rw [List.getElem_append_right (by omega)]
    simpa [show l.length + (i - l.length) = i by omega] using h'.2 (i - l.length) (by simp at hi; omega)
theorem Appends.trans {m l' l''} (h : Appends v deg n l l' f) (h' : Appends v deg m l' l'' fun i => f (n + i)) :
    Appends v deg (n + m) l l'' f := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  exact ⟨a ++ b, List.append_assoc .., (ha.tab.append hb.tab).vals⟩
theorem Appends.congr {l'} (h : Appends v deg n l l' f) (e : ∀ i < n, f i = f' i) : Appends v deg n l l' f' :=
  h.elim fun a ha => ⟨a, ha.1, (ha.2.tab.mono fun i hi => ⟨e i hi, le_rfl⟩).vals⟩
theorem Appends.length {l'} (h : Appends v deg n l l' f) : l'.length = l.length + n :=
  h.elim fun a ha => by rw [ha.1, List.length_append, ha.2.tab.1]
theorem Appends.zero : Appends v deg 0 l l f := ⟨[], by simp, Graph.nil.vals⟩
theorem Appends.snoc {l'} (h : Appends v deg n l l' f) {a : R} (e : v a = f n) (e' : deg a ≤ 9) :
    Appends v deg (n + 1) l (l' ++ [a]) f := h.elim fun m hm => ⟨m ++ [a], by simp [hm.1], (hm.2.tab.push e e').vals⟩
theorem index_tab (s : Slice R) (i : Usize) (h : Graph v deg n s.val f D) (hi : i.val < n) :
    Slice.index_usize s i ⦃ a => v a = f i.val ∧ deg a ≤ D i.val ⦄ := by
  have := h.1
  step as ⟨a, ha⟩
  exact ha ▸ h.2 _ _
end

variable (v deg) in
/-- a has the value x, and degree at most i times d. -/
def Lv (d i : ℕ) (a : R) (x : K) : Prop := v a = x ∧ deg a ≤ i * d
section
variable {d k i j : ℕ} {a b : R} {x y : K} (hI : Graded I v deg) (hd : k * d ≤ 9)
include hI hd
theorem plus_lv (ha : Lv v deg d i a x) (hb : Lv v deg d j b y) (h : max i j ≤ k) :
    I.plus a b ⦃ r => Lv v deg d (max i j) r (x + y) ⦄ := by
  have h1 := ha.2.trans (Nat.mul_le_mul_right d (le_max_left i j))
  have h2 := hb.2.trans (Nat.mul_le_mul_right d (le_max_right i j))
  have h3 := Nat.mul_le_mul_right d h
  exact spec_mono (hI.plus a b (by omega) (by omega)) fun r hr => ⟨by rw [hr.1, ha.1, hb.1], by omega⟩
theorem times_lv (ha : Lv v deg d i a x) (hb : Lv v deg d j b y) (h : i + j ≤ k) :
    I.times a b ⦃ r => Lv v deg d (i + j) r (x * y) ⦄ := by
  have h1 := ha.2
  have h2 := hb.2
  have h3 := Nat.mul_le_mul_right d h
  rw [add_mul] at h3
  exact spec_mono (hI.times a b (by omega)) fun r hr => ⟨by rw [hr.1, ha.1, hb.1], by rw [add_mul]; omega⟩
omit hd in
theorem constant_lv (_ : k * d ≤ 9) {c : U128} (hc : fe c = x) : I.constant c ⦃ r => Lv v deg d 0 r x ⦄ :=
  spec_mono (hI.constant c) fun r hr => ⟨hr.1.trans hc, by omega⟩
end
theorem Lv.le {d i k a x y} (h : Lv v deg d i a x) (l : i ≤ k) (e : x = y) : Lv v deg d k a y :=
  ⟨h.1.trans e, h.2.trans (Nat.mul_le_mul_right d l)⟩
variable {d : ℕ} {a b c e f : R} {x : Fin 5 → K} (hI : Graded I v deg)
  (h0 : Lv v deg d 1 a (x 0)) (h1 : Lv v deg d 1 b (x 1)) (h2 : Lv v deg d 1 c (x 2)) (h3 : Lv v deg d 1 e (x 3))
  (h4 : Lv v deg d 1 f (x 4))
include hI h0 h1 h2 h3 h4
theorem sbox_spec (hd : 2 * d ≤ 9) : ascon.constraints.sbox I (Array.make 5#usize [a, b, c, e, f])
    ⦃ r => ∀ i : Fin 5, Lv v deg d 2 (r.val[i.val]'(by simp)) (Vrf.Ascon.sbox x i) ⦄ := by
  simp only [ascon.constraints.sbox, Primitives.idx, bind_tc_ok]
  repeat first
    | refine spec_bind (plus_lv hI hd (by assumption) (by assumption) (by decide)) fun _ _ => ?_
    | refine spec_bind (times_lv hI hd (by assumption) (by assumption) (by decide)) fun _ _ => ?_
    | refine spec_bind one_spec fun _ _ => ?_
    | refine spec_bind (constant_lv hI hd (by assumption)) fun _ _ => ?_
  refine (spec_ok _).2 ?_
  intro i
  fin_cases i <;> refine Lv.le (by assumption) (by decide) ?_ <;> simp [Vrf.Ascon.sbox] <;> ring
theorem unbox_spec (hd : 3 * d ≤ 9) : ascon.constraints.inverse_sbox I (Array.make 5#usize [a, b, c, e, f])
    ⦃ r => ∀ i : Fin 5, Lv v deg d 3 (r.val[i.val]'(by simp)) (Vrf.Ascon.unbox x i) ⦄ := by
  simp only [ascon.constraints.inverse_sbox, Primitives.idx, bind_tc_ok]
  repeat first
    | refine spec_bind (plus_lv hI hd (by assumption) (by assumption) (by decide)) fun _ _ => ?_
    | refine spec_bind (times_lv hI hd (by assumption) (by assumption) (by decide)) fun _ _ => ?_
    | refine spec_bind one_spec fun _ _ => ?_
    | refine spec_bind (constant_lv hI hd (by assumption)) fun _ _ => ?_
  refine (spec_ok _).2 ?_
  intro i
  fin_cases i <;> refine Lv.le (by assumption) (by decide) ?_ <;> simp [Vrf.Ascon.unbox] <;> ring
end VrfRefine.Rotatable
