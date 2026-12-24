import Foundations.Circuit.ClassW
import Foundations.Circuit.Threshold
import Foundations.Math.Sizes
import Foundations.Program.Fold

/-! Simulation of threshold circuits by the class W, by branching programs and by Boolean circuits. -/

noncomputable section

namespace Pke

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {m d s : ℕ}

/-- Induction for threshold circuits: a property that is true of projections and is preserved by one layer
of threshold gates is true of threshold circuits. The property is stated for finite families of wires. -/
theorem HasThr.induction {C : ℕ → ∀ (κ : Type) [Finite κ], (α → κ → F2) → Prop}
    (start : ∀ {κ : Type} [Finite κ] {a : α → κ → F2}, IsProj a → C 0 κ a)
    (layer : ∀ (r : ℕ) (κ : Type) [Finite κ] (κ' : Type) [Finite κ'] (a : α → κ → F2) (w : Fin s → Fin s → κ)
      (neg : Fin s → Fin s → F2) (θ : Fin s → ℕ) (π : (κ → F2) × (Fin s → F2) → κ' → F2), C r κ a → IsProj π →
      C (r + 1) κ' fun x => π (a x, fun i => threshold (neg i) (θ i) fun l => a x (w i l)))
    {f : α → β} (h : HasThr f d s) : C d (Idx β) fun x => bits (f x) := by
  obtain ⟨S, hS, hf⟩ := h
  suffices ∀ (κ : Type) [Finite κ] (v : κ → α → F2), (∀ k, v k ∈ S) → C d κ fun x k => v k x from this _ _ hf
  clear hf
  induction hS with
  | start => exact fun κ _ v hv => start fun p => hv p.1
  | @layer r S g hS hg ih =>
    intro κ _ v hv
    choose w neg θ hw e using hg
    -- each required wire is either an earlier wire `u k` or a gate `o k` of the new layer
    have split (k : κ) : ∃ u ∈ S, ∃ o : Option (Fin s), v k = o.elim u g := by
      rcases hv k with hk | ⟨i, hi⟩
      exacts [⟨_, hk, none, rfl⟩, ⟨_, hS.subset (const_mem_inputs 0), some i, hi.symm⟩]
    choose u hu o ho using split
    have old := ih (κ ⊕ Fin s × Fin s) (Sum.elim u fun p => w p.1 p.2) (by rintro (k | p); exacts [hu k, hw _ _])
    have hπ : IsProj fun (p : (κ ⊕ Fin s × Fin s → F2) × (Fin s → F2)) k => (o k).elim (p.1 (.inl k)) p.2 :=
      IsProj.pi fun k => by cases o k <;> simp only [Option.elim] <;> fun_prop
    convert layer r _ κ _ (fun i l => .inr (i, l)) neg θ _ old hπ using 3 with x k
    rw [ho k]
    cases o k
    exacts [rfl, e _ x]

/-- An arbitrary function of a sum in a finite monoid, computed by a tree whose gates each add `k` elements. -/
theorem inW_sum_tree {G : Type} [AddCommMonoid G] [Bits G] [Faithful G] {k : ℕ} (hk : 1 ≤ k) (hm : k * len G ≤ m)
    (e : ℕ) (φ : G → γ) (hγ : len γ ≤ len G) :
    InW (fun y : (Fin (e + 1) → Fin k) → G => φ (∑ i, y i)) (e + 1) (k ^ (e + 1) * len G) m := by
  have step {e : ℕ} {γ : Type} [Bits γ] (φ : G → γ) (hγ : len γ ≤ len G)
      (ih : InW (fun y : (Fin e → Fin k) → G => ∑ i, y i) e (k ^ e * len G) m) :
      InW (fun y : (Fin (e + 1) → Fin k) → G => φ (∑ i, y i)) (e + 1) (k ^ (e + 1) * len G) m := by
    have inner := InW.pi (f := fun (y : (Fin (e + 1) → Fin k) → G) (a : Fin k) => ∑ i, y (Fin.cons a i))
      fun a => ih.comp_affine (f := fun (y : (Fin (e + 1) → Fin k) → G) i => y (Fin.cons a i)) (by fun_prop)
    rw [Fintype.card_fin, ← mul_assoc, ← pow_succ'] at inner
    refine (inner.gate (fun z => φ (∑ a, z a)) (by simpa using hm)
      (hγ.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hk)))).congr fun y => ?_
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin k).sum_comp]
    rfl
  refine step φ hγ ?_
  induction e with
  | zero => exact (IsAffine.inW (f := fun y : (Fin 0 → Fin k) → G => y default) (by fun_prop)).congr (by simp)
  | succ e ih => exact step id le_rfl ih

/-- A threshold gate belongs to the class W, by counting modulo `k ^ e + 1`. -/
theorem inW_threshold {ι : Type} [Fintype ι] {k e : ℕ} (hk : Fintype.card ι ≤ k ^ e) (hι : 0 < k ^ e)
    (hm : k * (Nat.log 2 (k ^ e) + 1) ≤ m) (he : 1 ≤ e) (neg : ι → F2) (θ : ℕ) :
    InW (threshold neg θ) e (k ^ e * (Nat.log 2 (k ^ e) + 1)) m := by
  classical
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 he)
  set N := k ^ (e + 1) with hN
  obtain ⟨code, hcode⟩ := exists_code (ZMod (N + 1)) (k := Nat.log 2 N + 1)
    (Nat.card_zmod _ ▸ Nat.lt_pow_succ_log_self one_lt_two N)
  let _ : Bits (ZMod (N + 1)) := .comap code
  have _ : Faithful (ZMod (N + 1)) := ⟨(Faithful.inj (α := Fin _ → F2)).comp hcode⟩
  have hlen : len (ZMod (N + 1)) = Nat.log 2 N + 1 := by simp
  obtain ⟨u⟩ : Nonempty (ι ↪ (Fin (e + 1) → Fin k)) := Function.Embedding.nonempty_of_card_le (by simpa using hk)
  let summand (y : ι → F2) : (Fin (e + 1) → Fin k) → ZMod (N + 1) :=
    Function.extend u (fun i => if y i + neg i = 1 then 1 else 0) 0
  have pad : IsAffine summand := IsAffine.pi fun p => by
    by_cases hp : ∃ i, u i = p
    · obtain ⟨i, rfl⟩ := hp
      simp only [u.injective.extend_apply]
      exact (IsAffine.of_F2 fun b => if b + neg i = 1 then (1 : ZMod (N + 1)) else 0).comp (IsAffine.apply i)
    · simp only [Function.extend_apply' _ _ _ hp]
      exact IsAffine.const _
  have tree := inW_sum_tree (Nat.pos_of_mul_pos_left hι) (hlen ▸ hm) e
    (fun z : ZMod (N + 1) => if θ ≤ z.val then (1 : F2) else 0) (by simp)
  refine (hlen ▸ tree.comp_affine pad).congr fun y => ?_
  have total : ∑ p, summand y p = ((Finset.univ.filter fun i => y i + neg i = 1).card : ZMod (N + 1)) := by
    rw [Finset.natCast_card_filter]
    refine (Finset.sum_of_injOn u u.injective.injOn (by simp) (fun p _ hp => ?_) fun i _ => ?_).symm
    · exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hp ⟨i, by simp, hi⟩
    · simp only [summand, u.injective.extend_apply]
  rw [total, ZMod.val_natCast_of_lt (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans hk)), threshold]

/-- TC0 is contained in W: a gate adds `k` binary numbers, and this is repeated `e` times. -/
theorem HasThr.inW {f : α → β} (h : HasThr f d s) {k e : ℕ} (hk : s ≤ k ^ e) (hm : k * (Nat.log 2 (k ^ e) + 1) ≤ m)
    (he : 1 ≤ e) : InW f (d * e) (s * (k ^ e * (Nat.log 2 (k ^ e) + 1))) m := by
  have key := h.induction (C := fun r _ _ f => InW f (r * e) (s * (k ^ e * (Nat.log 2 (k ^ e) + 1))) m)
    (fun hf => hf.isAffine.inW) fun r κ _ κ' _ a w neg θ π ha hπ => by
      have gates := InW.pi (f := fun (y : κ → F2) i => threshold (neg i) (θ i) fun l => y (w i l)) fun i =>
        (inW_threshold ((Fintype.card_fin s).trans_le hk) ((Fin.pos i).trans_le hk) hm he (neg i) (θ i)).comp_affine
          (f := fun (y : κ → F2) l => y (w i l)) (by fun_prop)
      have both := (IsAffine.id.inW (n := 0)).prodMk gates
      rw [zero_add, Fintype.card_fin] at both
      rw [Nat.succ_mul, Nat.add_comm]
      exact hπ.isAffine.comp_inW (both.comp ha)
  obtain ⟨S, hS, hf⟩ := key
  exact ⟨S, hS, fun j => hf ⟨j, ()⟩⟩

theorem HasThr.hasProgs {f : α → β} (h : HasThr f d s) : HasProgs f ((s + 2) ^ (3 * d + 1)) := by
  have key := h.induction (C := fun r _ _ f => HasProgs f ((s + 2) ^ (3 * r + 1)))
    (fun hf => hf.isAffine.hasProgs.mono (Nat.one_le_pow _ _ (by omega))) fun r κ _ κ' _ a w neg θ π ha hπ => by
      set P := (s + 2) ^ (3 * r + 1) with hP
      have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
      have hsize : (s + 2) ^ (3 * (r + 1) + 1) = P * (s + 2) ^ 3 := by rw [hP]; ring
      have gate (i : Fin s) : HasProg (fun x => threshold (neg i) (θ i) fun l => a x (w i l))
          (s * (s + 1) * (P + 1 + 1 + 1) + 1) := by
        simpa [threshold] using HasProg.count Finset.univ (b := fun l x => a x (w i l) + neg i l)
          (fun l _ => HasProg.add (ha ⟨w i l, ()⟩) (IsAffine.const _).hasProg) fun c => if θ i ≤ c then 1 else 0
      rw [hsize]
      exact hπ.comp_progs (HasProgs.prodMk (ha.mono (Nat.le_mul_of_pos_right _ (by positivity)))
        (HasProgs.pi fun i => hasProgs_F2.2 ((gate i).mono (count_size_le s hP1 le_rfl))))
        (Nat.mul_pos hP1 (by positivity))
  exact fun j => key ⟨j, ()⟩

/-- A unary counter: it holds the comparisons of the number of ones with 0, ..., `θ` and updates them one bit
at a time. It handles any threshold with no arithmetic; the binary counter `hasCirc_bin_card` has
smaller size. -/
theorem HasCirc.le_count {ι : Type} (T : Finset ι) {b : ι → α → F2} (h : ∀ i ∈ T, HasCirc (b i) s) (θ : ℕ) :
    HasCirc (fun x (k : Fin (θ + 1)) => if k ≤ (T.filter fun i => b i x = 1).card then (1 : F2) else 0)
      (T.card * (s + 3 * (θ + 1))) := by
  induction T using Finset.cons_induction with
  | empty => exact (IsProj.const fun k : Fin (θ + 1) => if k ≤ 0 then (1 : F2) else 0).hasCirc.congr (by simp)
  | cons a T ha ih =>
    have step := HasCirc.ite (s := 0) (t := 0)
      ((h a (Finset.mem_cons_self _ _)).comp_proj (f := fun p : α × (Fin (θ + 1) → F2) => p.1) (by fun_prop))
      (f := fun p (k : Fin (θ + 1)) => p.2 ⟨k - 1, k.1.pred_le.trans_lt k.2⟩) (g := fun p => p.2)
      (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop))
    refine (((ih fun i hi => h i (Finset.mem_cons_of_mem hi)).share step).congr fun x => ?_).mono
      (by simp [Nat.succ_mul])
    by_cases hx : b a x = 1 <;> simp [Finset.filter_cons, hx, -Finset.cons_eq_insert]

theorem hasCirc_threshold {ι : Type} [Fintype ι] (neg : ι → F2) (θ : ℕ) :
    HasCirc (threshold neg θ) (8 * (Fintype.card ι + 1) ^ 2) := by
  have literal (i : ι) : HasCirc (fun y : ι → F2 => y i + neg i) 1 := by
    simpa using ((IsProj.apply (δ := fun _ => F2) i).hasCirc (s := 0)).add ((IsProj.const (neg i)).hasCirc (s := 0))
  have all := HasCirc.le_count Finset.univ (fun i _ => literal i) (min θ (Fintype.card ι + 1))
  refine (((IsProj.apply (Fin.last _)).comp_circ all).congr fun y => ?_).mono ?_
  · have := Finset.card_le_univ (Finset.univ.filter fun i => y i + neg i = 1)
    exact if_congr (by rw [Fin.val_last]; omega) rfl rfl
  · rw [Finset.card_univ]
    calc _ ≤ (Fintype.card ι + 1) * (8 * (Fintype.card ι + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring

theorem HasThr.hasCirc {f : α → β} (h : HasThr f d s) : HasCirc f (d * s * (8 * (s + 1) ^ 2)) := by
  have key := h.induction (C := fun r _ _ f => HasCirc f (r * s * (8 * (s + 1) ^ 2))) IsProj.hasCirc
    fun r κ _ κ' _ a w neg θ π ha hπ => by
      have gates := HasCirc.pi_const (f := fun (y : κ → F2) i => threshold (neg i) (θ i) fun l => y (w i l)) fun i =>
        (hasCirc_threshold (neg i) (θ i)).comp_proj (f := fun (y : κ → F2) l => y (w i l)) (by fun_prop)
      refine (hπ.comp_circ (((IsProj.id.hasCirc (s := 0)).prodMk gates).comp ha)).mono (le_of_eq ?_)
      rw [Fintype.card_fin]
      ring
  obtain ⟨n, hn, S, hS, hf⟩ := key
  exact ⟨n, hn, S, hS, fun j => hf ⟨j, ()⟩⟩

end Pke
