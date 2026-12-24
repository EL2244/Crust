import PrivacyLifting.Statements
open Finset Classical
noncomputable section
namespace SearchSampler
variable {W S Y : Type}

theorem nz_pad [Zero W] (c : List W) (n : ℕ) :
    Multiset.filter (· ≠ 0) ((c ++ List.replicate n (0:W) : List W) : Multiset W) = Multiset.filter (· ≠ 0) (c : Multiset W) := by
  rw [← Multiset.coe_add, Multiset.filter_add]
  have : Multiset.filter (· ≠ 0) ((List.replicate n (0:W) : List W) : Multiset W) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    have := List.eq_of_mem_replicate (Multiset.mem_coe.mp ha)
    simp [this]
  rw [this, add_zero]

theorem opensL [Zero W] (H : Hs W) (c : List W) (hc : c.length ≤ 16) :
    Opens H (L H c) (Multiset.filter (· ≠ 0) (c : Multiset W)) := by
  refine ⟨0, hch H c, by omega, ?_, rfl⟩
  rw [← nz_pad c (16 - c.length)]
  exact Tree.chunk _ (by simp; omega)

theorem gather_cons [Zero W] (H : Hs W) (w : W) (c : List W) (hc : c.length + 1 ≤ 16) :
    Gather H (L H [w]) (L H c) (L H (w :: c)) := by
  refine ⟨_, _, _, L H [], _, opensL H [w] (by simp), opensL H c (by omega), opensL H (w :: c) (by simpa using hc),
    opensL H [] (by simp), ?_⟩
  rw [← Multiset.filter_add, ← Multiset.filter_add, Multiset.coe_add, Multiset.coe_add]
  simp

theorem reopen : Reopen := by
  intro W _ H P x y z hx hy hz
  refine ⟨Stamp.two (Stamp.close hx) (Stamp.two (Stamp.close hy) (Stamp.close hz) (gather_cons H y [z] (by simp)))
    (gather_cons H x [y, z] (by simp)), ?_⟩
  intro w u v hm
  have e : L H [x, y, z] = L H [w, u, v] := by unfold L; rw [hm]
  rw [e]
  refine ⟨_, _, _, L H [u, v], _, opensL H [w, u, v] (by simp), opensL H [] (by simp), opensL H [w] (by simp),
    opensL H [u, v] (by simp), ?_⟩
  rw [← Multiset.filter_add, ← Multiset.filter_add, Multiset.coe_add, Multiset.coe_add]
  simp

/-- The witness of that Gather step, named: the met name is opened as w, u, v, and the list u, v is dropped. -/
theorem reopen_named [Zero W] (H : Hs W) (x y z w u v : W) (h : hch H [x, y, z] = hch H [w, u, v]) :
    let nz := fun c : List W => Multiset.filter (· ≠ 0) (c : Multiset W)
    Opens H (L H [x, y, z]) (nz [w, u, v]) ∧ Opens H (L H []) (nz []) ∧ Opens H (L H [w]) (nz [w]) ∧ Opens H (L H [u, v]) (nz [u, v]) ∧
      nz [w] + nz [u, v] = nz [w, u, v] + nz [] := by
  intro nz
  refine ⟨?_, opensL H _ (by simp), opensL H _ (by simp), opensL H _ (by simp), ?_⟩
  · rw [L, h]; exact opensL H _ (by simp)
  · simp only [nz, ← Multiset.filter_add]; rfl

theorem wanted : Wanted := by
  intro W _ H P n m ⟨x0, hx0⟩ ⟨d, r, hd, ht, hn⟩ hm
  have eps : Stamp H P (L H []) := Stamp.one (Stamp.close hx0)
    ⟨_, _, _, L H [x0], _, opensL H [x0] (by simp), opensL H [] (by simp), opensL H [] (by simp),
      opensL H [x0] (by simp), add_comm _ _⟩
  have zero : Stamp H P (L H [0]) := eps
  have lst : ∀ c : List W, c.length ≤ 16 → (∀ w ∈ c, Stamp H P (L H [w])) → Stamp H P (L H c) := by
    intro c
    induction c with
    | nil => intro _ _; exact eps
    | cons w c ih =>
      intro hl hw
      have hl' : c.length + 1 ≤ 16 := by simpa using hl
      exact Stamp.two (hw w (by simp)) (ih (by omega) (fun w' h' => hw w' (by simp [h']))) (gather_cons H w c hl')
  have hm' : ∀ w ∈ m, Stamp H P (L H [w]) := by
    intro w hw
    obtain ⟨x, y, z, u, v, hx, hy, hz, e⟩ := hm w hw
    obtain ⟨h1, h2⟩ := reopen W H P x y z hx hy hz
    exact Stamp.one h1 (h2 w u v e)
  subst hn
  clear hm
  induction ht with
  | chunk c hc =>
    have := lst c (by omega) (by
      intro w hw
      by_cases h0 : w = 0
      · subst h0; exact zero
      · exact hm' w (by simp [hw, h0]))
    simpa [L, hch, hc] using this
  | @node d r m r' m' h1 h2 ih1 ih2 =>
    refine Stamp.two (ih1 (by omega) (fun w hw => hm' w (by simp [hw]))) (ih2 (by omega) (fun w hw => hm' w (by simp [hw])))
      ⟨m, m', m + m', L H [], _, ⟨d, r, by omega, h1, rfl⟩, ⟨d, r', by omega, h2, rfl⟩,
        ⟨d + 1, _, hd, Tree.node h1 h2, rfl⟩, opensL H [] (by simp), by simp⟩

theorem tv_bound [Fintype Y] (p q f : Y → ℝ) (hp : IsLaw p) (hq : IsLaw q) (h0 : ∀ y, 0 ≤ f y) (h1 : ∀ y, f y ≤ 1) :
    |∑ y, p y * f y - ∑ y, q y * f y| ≤ (∑ y, |p y - q y|) / 2 := by
  have e : ∑ y, p y * f y - ∑ y, q y * f y = ∑ y, (p y - q y) * (f y - 1 / 2) := by
    have : ∀ y, (p y - q y) * (f y - 1 / 2) = p y * f y - q y * f y - (p y - q y) * (1 / 2) := fun y => by ring
    simp only [this, sum_sub_distrib, ← sum_mul, hp.2, hq.2]; ring
  rw [e, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  have : |f y - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [h0 y], by linarith [h1 y]⟩
  calc _ ≤ |p y - q y| * (1 / 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := by ring

theorem run_mem [Fintype Y] (next : S → Y → S) (stop out : S → Prop) (K : S → Y → ℝ) (hK : ∀ s, IsLaw (K s)) (n : ℕ) :
    ∀ s, 0 ≤ run next stop out K n s ∧ run next stop out K n s ≤ 1 := by
  induction n with
  | zero => intro s; unfold run; split_ifs <;> norm_num
  | succ n ih =>
    intro s; unfold run
    split_ifs
    · norm_num
    · refine ⟨sum_nonneg fun y _ => mul_nonneg ((hK s).1 y) (ih _).1, ?_⟩
      calc _ ≤ ∑ y, K s y := sum_le_sum fun y _ => mul_le_of_le_one_right ((hK s).1 y) (ih _).2
        _ = 1 := (hK s).2

theorem swap [Fintype Y] (next : S → Y → S) (out bad : S → Prop) (K D : S → Y → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hK : ∀ s, IsLaw (K s)) (hD : ∀ s, IsLaw (D s)) (hc : ∀ s, ¬ bad s → (∑ y, |K s y - D s y|) / 2 ≤ η) (n : ℕ) :
    ∀ s, |run next ⊥ out K n s - run next ⊥ out D n s| ≤ n * η + run next bad ⊥ K n s := by
  induction n with
  | zero => intro s; simp [run]
  | succ n ih =>
    intro s
    by_cases hb : bad s
    · have a := run_mem next ⊥ out K hK (n + 1) s
      have b := run_mem next ⊥ out D hD (n + 1) s
      have c : run next bad ⊥ K (n + 1) s = 1 := by simp [run, hb]
      have d : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) * η := by positivity
      rw [c]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have t := (tv_bound (K s) (D s) (fun y => run next ⊥ out D n (next s y)) (hK s) (hD s)
        (fun y => (run_mem next ⊥ out D hD n _).1) (fun y => (run_mem next ⊥ out D hD n _).2)).trans (hc s hb)
      have u : |∑ y, K s y * run next ⊥ out K n (next s y) - ∑ y, K s y * run next ⊥ out D n (next s y)|
          ≤ n * η + ∑ y, K s y * run next bad ⊥ K n (next s y) := by
        rw [← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ y, (K s y * (n * η) + K s y * run next bad ⊥ K n (next s y)) := sum_le_sum fun y _ => by
              rw [← mul_sub, abs_mul, abs_of_nonneg ((hK s).1 y), ← mul_add]
              exact mul_le_mul_of_nonneg_left (ih _) ((hK s).1 y)
          _ = _ := by rw [sum_add_distrib, ← sum_mul, (hK s).2, one_mul]
      have e1 : run next ⊥ out K (n + 1) s = ∑ y, K s y * run next ⊥ out K n (next s y) := by simp [run]
      have e2 : run next ⊥ out D (n + 1) s = ∑ y, D s y * run next ⊥ out D n (next s y) := by simp [run]
      have e3 : run next bad ⊥ K (n + 1) s = ∑ y, K s y * run next bad ⊥ K n (next s y) := by simp [run, hb]
      rw [e1, e2, e3]
      have t' := abs_le.mp t
      have u' := abs_le.mp u
      push_cast
      exact abs_le.mpr ⟨by linarith [t'.1, u'.1], by linarith [t'.2, u'.2]⟩

end SearchSampler
